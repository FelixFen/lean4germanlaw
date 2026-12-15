import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ProdHaftG.ManufacturerStatus

open BGB (Branch Package PackageCase)

abbrev makerSource := "prodhaftg.4.1.end-basic-or-part-maker"
abbrev brandSource := "prodhaftg.4.1.brand-holder-deemed-manufacturer"
abbrev importerSource := "prodhaftg.4.2.importer-into-eea-deemed-manufacturer"
abbrev supplierSource := "prodhaftg.4.3.supplier-deemed-if-maker-unknown"
abbrev importedSupplierSource := "prodhaftg.4.3.imported-product-importer-unknown"
abbrev jointSource := "prodhaftg.5.1.several-manufacturers-joint-debtors"
abbrev internalSource := "prodhaftg.5.1.s2-internal-allocation-by-causation"
abbrev bgbInternalSource := "prodhaftg.5.1.s2-bgb-421-to-426"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Facts where
  person : String := "Person M"
  madeEndProduct : Evidence := .unknown
  madeBasicMaterial : Evidence := .unknown
  madePartProduct : Evidence := .unknown
  brandHolder : Evidence := .unknown
  importCommercialPurpose : Evidence := .unknown
  importInBusinessActivity : Evidence := .unknown
  importIntoEEA : Evidence := .unknown
  supplierRole : Evidence := .unknown
  manufacturerIdentifiable : Evidence := .unknown
  timelyNamedMakerOrSupplier : Evidence := .unknown
  importedProduct : Evidence := .unknown
  importerIdentifiable : Evidence := .unknown
  severalManufacturersSameDamage : Evidence := .unknown
  predominantCausationAllocation : Evidence := .unknown
  differentInternalProvision : Evidence := .unknown
  deriving Repr

def makerRule (f : Facts) : Branch String :=
  ⟨"maker", [makerSource], f.person,
    "Hersteller nach § 4 Abs. 1 Satz 1 ProdHaftG (Endprodukt, Grundstoff oder Teilprodukt)",
    .any [fact makerSource "Die Person hat das Endprodukt hergestellt" f.madeEndProduct,
      fact makerSource "Die Person hat einen Grundstoff hergestellt" f.madeBasicMaterial,
      fact makerSource "Die Person hat ein Teilprodukt hergestellt" f.madePartProduct], none⟩

def brandRule (f : Facts) : Branch String :=
  ⟨"brand-holder", [brandSource], f.person,
    "Hersteller kraft Marke oder Kennzeichen (§ 4 Abs. 1 Satz 2 ProdHaftG)",
    fact brandSource "Die Person gibt sich durch Namen, Marke oder Kennzeichen als Hersteller aus" f.brandHolder, none⟩

def importerRule (f : Facts) : Branch String :=
  ⟨"importer", [importerSource], f.person,
    "Hersteller als Einführer in den EWR (§ 4 Abs. 2 ProdHaftG)",
    .all [fact importerSource "Das Einführen dient Verkauf, Vermietung, Mietkauf oder anderem Vertrieb mit wirtschaftlichem Zweck" f.importCommercialPurpose,
      fact importerSource "Das Einführen geschieht im Rahmen geschäftlicher Tätigkeit" f.importInBusinessActivity,
      fact importerSource "Das Produkt wird in den Geltungsbereich des EWR-Abkommens eingeführt oder verbracht" f.importIntoEEA], none⟩

def supplierRule (f : Facts) : Branch String :=
  ⟨"supplier-fallback", [supplierSource], f.person,
    "Lieferant gilt als Hersteller, weil der Hersteller nicht feststellbar ist und keine fristgerechte Benennung erfolgte (§ 4 Abs. 3 Satz 1 ProdHaftG)",
    .all [fact supplierSource "Die Person ist Lieferant des Produkts" f.supplierRole,
      .deny (fact supplierSource "Der Hersteller des Produkts kann festgestellt werden" f.manufacturerIdentifiable),
      .deny (fact supplierSource "Innerhalb eines Monats nach Aufforderung wurde Hersteller oder Vorlieferant benannt" f.timelyNamedMakerOrSupplier)], none⟩

def supplierImportedRule (f : Facts) : Branch String :=
  ⟨"supplier-imported", [importedSupplierSource, supplierSource], f.person,
    "Lieferant eines eingeführten Produkts gilt als Hersteller, weil die Person nach § 4 Abs. 2 nicht feststellbar ist (§ 4 Abs. 3 Satz 2 ProdHaftG)",
    .all [fact importedSupplierSource "Es handelt sich um ein eingeführtes Produkt" f.importedProduct,
      .deny (fact importedSupplierSource "Die Person nach § 4 Abs. 2 kann festgestellt werden" f.importerIdentifiable),
      fact supplierSource "Die Person ist Lieferant des Produkts" f.supplierRole], none⟩

def jointRule (f : Facts) : Branch String :=
  ⟨"joint-debtors", [jointSource], f.person,
    "Mehrere Hersteller haften als Gesamtschuldner (§ 5 Satz 1 ProdHaftG)",
    fact jointSource "Für denselben Schaden sind mehrere Hersteller nebeneinander ersatzpflichtig" f.severalManufacturersSameDamage, none⟩

def internalRule (f : Facts) : Branch String :=
  ⟨"internal-allocation", [internalSource, jointSource], f.person,
    "Innenverhältnis nach dem vorwiegenden Verursachungsanteil (§ 5 Satz 2 ProdHaftG)",
    .all [fact jointSource "Für denselben Schaden sind mehrere Hersteller nebeneinander ersatzpflichtig" f.severalManufacturersSameDamage,
      fact internalSource "Der Schaden wurde vorwiegend von einem Teil verursacht; Umfang bestimmt sich danach" f.predominantCausationAllocation,
      .deny (fact internalSource "Im Innenverhältnis ist etwas anderes bestimmt" f.differentInternalProvision)], none⟩

def branches (f : Facts) : List (Branch String) :=
  [makerRule f, brandRule f, importerRule f, supplierRule f, supplierImportedRule f, jointRule f, internalRule f]

namespace Examples

def base : Facts := {
  madeEndProduct := .no, madeBasicMaterial := .no, madePartProduct := .no, brandHolder := .no,
  importCommercialPurpose := .no, importInBusinessActivity := .no, importIntoEEA := .no,
  supplierRole := .no, manufacturerIdentifiable := .yes, timelyNamedMakerOrSupplier := .no,
  importedProduct := .no, importerIdentifiable := .yes, severalManufacturersSameDamage := .no,
  predominantCausationAllocation := .no, differentInternalProvision := .no }

theorem maker_and_brand_holder :
    (makerRule { base with madeEndProduct := .yes }).supported ∧
    (makerRule { base with madeBasicMaterial := .yes }).supported ∧
    (brandRule { base with brandHolder := .yes }).supported ∧
    (makerRule base).supported = false := by decide

theorem importer_into_eea :
    (importerRule { base with importCommercialPurpose := .yes, importInBusinessActivity := .yes, importIntoEEA := .yes }).supported ∧
    (importerRule { base with importCommercialPurpose := .yes, importInBusinessActivity := .yes, importIntoEEA := .no }).supported = false := by decide

theorem supplier_fallback_requires_unknown_maker_and_no_timely_naming :
    (supplierRule { base with supplierRole := .yes, manufacturerIdentifiable := .no, timelyNamedMakerOrSupplier := .no }).supported ∧
    (supplierRule { base with supplierRole := .yes, manufacturerIdentifiable := .no, timelyNamedMakerOrSupplier := .yes }).supported = false ∧
    (supplierRule { base with supplierRole := .yes, manufacturerIdentifiable := .yes }).supported = false := by decide

theorem imported_product_supplier_even_if_maker_known :
    (supplierImportedRule { base with importedProduct := .yes, importerIdentifiable := .no, supplierRole := .yes, manufacturerIdentifiable := .yes }).supported ∧
    (supplierRule { base with importedProduct := .yes, importerIdentifiable := .no, supplierRole := .yes, manufacturerIdentifiable := .yes }).supported = false := by decide

theorem joint_and_internal_allocation :
    (jointRule { base with severalManufacturersSameDamage := .yes }).supported ∧
    (internalRule { base with severalManufacturersSameDamage := .yes, predominantCausationAllocation := .yes, differentInternalProvision := .no }).supported ∧
    (internalRule { base with severalManufacturersSameDamage := .yes, predominantCausationAllocation := .yes, differentInternalProvision := .yes }).supported = false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"prodhaftg-" ++ id, description, branches f, none, [], []⟩

def cases : List PackageCase := [
  demo "4-maker-end" "Die Person hat das Endprodukt hergestellt." { base with madeEndProduct := .yes },
  demo "4-maker-part" "Die Person hat ein Teilprodukt hergestellt." { base with madePartProduct := .yes },
  demo "4-brand-holder" "Die Person bringt Marke und Namen an und gibt sich als Hersteller aus." { base with brandHolder := .yes },
  demo "4-importer-eea" "Geschäftliches Einführen zum Verkauf in den EWR." { base with importCommercialPurpose := .yes, importInBusinessActivity := .yes, importIntoEEA := .yes },
  demo "4-supplier-unknown-maker" "Hersteller nicht feststellbar; der Lieferant benennt innerhalb eines Monats niemanden." { base with supplierRole := .yes, manufacturerIdentifiable := .no, timelyNamedMakerOrSupplier := .no },
  demo "4-supplier-timely-naming" "Der Lieferant benennt fristgerecht den Vorlieferanten; die Lieferantenhaftung entfällt." { base with supplierRole := .yes, manufacturerIdentifiable := .no, timelyNamedMakerOrSupplier := .yes },
  demo "4-imported-importer-unknown" "Eingeführtes Produkt, Einführer nicht feststellbar, auch wenn der Herstellername bekannt ist." { base with importedProduct := .yes, importerIdentifiable := .no, supplierRole := .yes, manufacturerIdentifiable := .yes },
  demo "5-joint-debtors" "Zwei Hersteller sind für denselben Schaden ersatzpflichtig; ein Teil verursachte vorwiegend." { base with severalManufacturersSameDamage := .yes, predominantCausationAllocation := .yes, differentInternalProvision := .no },
  demo "4-status-open" "Ob die Person Hersteller ist, ist offen." { base with madeEndProduct := .unknown }
]

end Examples

def package : Package :=
  ⟨"manufacturer-status", "Herstellerbegriff, Lieferantenhaftung und Gesamtschuld nach §§ 4, 5 ProdHaftG", Examples.cases⟩

end GermanLegalLean.ProdHaftG.ManufacturerStatus
