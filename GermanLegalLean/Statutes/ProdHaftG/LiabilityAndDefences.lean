import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.ProdHaftG.LiabilityAndDefences

open BGB (Branch Package PackageCase)

abbrev mainSource := "prodhaftg.1.1.manufacturer-must-compensate-death-injury-property"
abbrev propertySource := "prodhaftg.1.1.property-damage-other-private-use-object"
abbrev nr1Source := "prodhaftg.1.2.nr1-not-marketed"
abbrev nr2Source := "prodhaftg.1.2.nr2-defect-arose-after-marketing"
abbrev nr3Source := "prodhaftg.1.2.nr3-not-commercially-produced"
abbrev nr4Source := "prodhaftg.1.2.nr4-mandatory-law-compliance"
abbrev nr5Source := "prodhaftg.1.2.nr5-state-of-art-undiscoverable"
abbrev componentSource := "prodhaftg.1.3.component-manufacturer-excluded-by-integration"
abbrev rawSource := "prodhaftg.1.3.raw-material-manufacturer-correspondingly"
abbrev victimBurdenSource := "prodhaftg.1.4.victim-burden-defect-damage-causation"
abbrev manufacturerBurdenSource := "prodhaftg.1.4.manufacturer-burden-exclusion-dispute"
abbrev productSource := "prodhaftg.2.1.product-movable-thing-or-electricity"
abbrev defectSource := "prodhaftg.3.1.defect-safety-expectation"
abbrev presentationSource := "prodhaftg.3.1.a-presentation-considered"
abbrev useSource := "prodhaftg.3.1.b-expected-use-considered"
abbrev marketTimeSource := "prodhaftg.3.1.c-marketing-time-considered"
abbrev laterImprovedSource := "prodhaftg.3.2.later-improved-product-not-alone-defect"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

inductive ProductKind where
  | movable | partOfMovable | partOfImmovable | electricity | other
  deriving Repr, DecidableEq

def isProductKind : ProductKind → Bool
  | .movable => true
  | .partOfMovable => true
  | .partOfImmovable => true
  | .electricity => true
  | .other => false

structure Facts where
  victim : String := "Geschädigte Person"
  product : String := "Produkt P"
  kind : ProductKind := .movable
  defect : Evidence := .unknown
  presentationConsidered : Evidence := .unknown
  expectedUseConsidered : Evidence := .unknown
  marketTimeConsidered : Evidence := .unknown
  damageOccurred : Evidence := .unknown
  causation : Evidence := .unknown
  killedOrInjured : Evidence := .unknown
  otherThingDamaged : Evidence := .unknown
  privateOrdinaryUse : Evidence := .unknown
  mainlyUsedByVictim : Evidence := .unknown
  manufacturerProducer : Evidence := .unknown
  notMarketed : Evidence := .unknown
  defectNotAtMarketing : Evidence := .unknown
  nonCommercialProduction : Evidence := .unknown
  mandatoryLawCompliance : Evidence := .unknown
  undiscoverable : Evidence := .unknown
  componentCause : Evidence := .unknown
  rawMaterialManufacturer : Evidence := .unknown
  exclusionDisputed : Evidence := .unknown
  laterImprovedMarketed : Evidence := .unknown
  deriving Repr

def defectGuard (f : Facts) : Guard := .all [
  fact defectSource "Das Produkt bietet nicht die berechtigterweise erwartete Sicherheit" f.defect,
  fact presentationSource "Die Darbietung des Produkts ist berücksichtigt" f.presentationConsidered,
  fact useSource "Der Gebrauch, mit dem billigerweise gerechnet werden kann, ist berücksichtigt" f.expectedUseConsidered,
  fact marketTimeSource "Der Zeitpunkt des Inverkehrbringens ist berücksichtigt" f.marketTimeConsidered]

def baseSources : List String :=
  [mainSource, victimBurdenSource, defectSource, presentationSource, useSource, marketTimeSource]

def baseGuard (f : Facts) : Guard := .all [
  .check "Geschädigte Person ist bezeichnet" !f.victim.isEmpty,
  defectGuard f,
  fact mainSource "Ein Schaden ist eingetreten" f.damageOccurred,
  fact victimBurdenSource "Ursächlicher Zusammenhang zwischen Fehler und Schaden" f.causation,
  fact mainSource "Die beklagte Person ist Hersteller des Produkts" f.manufacturerProducer]

def productRule (f : Facts) : Branch String :=
  ⟨"product-definition", [productSource], f.product,
    "Produkt im Sinne des § 2 ProdHaftG (bewegliche Sache oder Elektrizität)",
    .all [.check "Produkt ist bezeichnet" !f.product.isEmpty,
      .check "Die Produktart ist bewegliche Sache, Teil einer Sache oder Elektrizität" (isProductKind f.kind)], none⟩

def defectRule (f : Facts) : Branch String :=
  ⟨"defect", [defectSource, presentationSource, useSource, marketTimeSource, productSource], f.product,
    "Das Produkt hat einen Fehler (§ 3 Abs. 1 ProdHaftG)",
    .all [.check "Die Produktart fällt unter § 2" (isProductKind f.kind), defectGuard f], none⟩

def laterImprovedRule (f : Facts) : Branch String :=
  ⟨"later-improved-not-alone", [laterImprovedSource, defectSource, productSource], f.product,
    "Kein Fehler allein wegen eines später verbesserten Produkts (§ 3 Abs. 2 ProdHaftG)",
    .all [.check "Die Produktart fällt unter § 2" (isProductKind f.kind),
      fact laterImprovedSource "Später wurde ein verbessertes Produkt in Verkehr gebracht" f.laterImprovedMarketed,
      .deny (fact defectSource "Das Produkt bietet nicht die berechtigterweise erwartete Sicherheit" f.defect)], none⟩

def liableRule (f : Facts) : Branch String :=
  ⟨"liable", baseSources ++ [propertySource, productSource, nr1Source, nr2Source, nr3Source, nr4Source,
      nr5Source, componentSource], f.victim,
    "Der Hersteller ersetzt den Schaden (§ 1 Abs. 1 ProdHaftG)",
    .all [baseGuard f,
      .check "Die Produktart fällt unter § 2" (isProductKind f.kind),
      .any [fact mainSource "Jemand wurde getötet oder an Körper oder Gesundheit verletzt" f.killedOrInjured,
        .all [fact propertySource "Eine andere Sache als das fehlerhafte Produkt wurde beschädigt" f.otherThingDamaged,
          fact propertySource "Die andere Sache ist ihrer Art nach gewöhnlich für privaten Ge- oder Verbrauch bestimmt" f.privateOrdinaryUse,
          fact propertySource "Die andere Sache wurde von dem Geschädigten hauptsächlich verwendet" f.mainlyUsedByVictim]],
      .deny (fact nr1Source "Der Hersteller hat das Produkt nicht in den Verkehr gebracht" f.notMarketed),
      .deny (fact nr2Source "Das Produkt hatte den Fehler bei Inverkehrbringen noch nicht" f.defectNotAtMarketing),
      .deny (fact nr3Source "Das Produkt wurde nicht mit wirtschaftlichem Zweck oder beruflich hergestellt/vertrieben" f.nonCommercialProduction),
      .deny (fact nr4Source "Der Fehler beruht auf zwingenden Rechtsvorschriften" f.mandatoryLawCompliance),
      .deny (fact nr5Source "Der Fehler war nach Stand von Wissenschaft und Technik nicht erkennbar" f.undiscoverable),
      .deny (fact componentSource "Der Fehler wurde durch Konstruktion oder Anleitung des Endprodukts verursacht" f.componentCause)], none⟩

def propertyNotCoveredRule (f : Facts) : Branch String :=
  ⟨"property-not-covered", [propertySource, mainSource], f.victim,
    "Kein Sachschadenersatz nach § 1 Abs. 1 Satz 2, weil private Bestimmung oder hauptsächlich Verwendung fehlt",
    .all [fact propertySource "Eine andere Sache als das fehlerhafte Produkt wurde beschädigt" f.otherThingDamaged,
      fact mainSource "Ein Schaden ist eingetreten" f.damageOccurred,
      .deny (fact mainSource "Jemand wurde getötet oder an Körper oder Gesundheit verletzt" f.killedOrInjured),
      .deny (.all [fact propertySource "Die andere Sache ist ihrer Art nach gewöhnlich für privaten Ge- oder Verbrauch bestimmt" f.privateOrdinaryUse,
        fact propertySource "Die andere Sache wurde von dem Geschädigten hauptsächlich verwendet" f.mainlyUsedByVictim])], none⟩

def mkExclusion (f : Facts) (bid source label outcome : String) (evidence : Evidence) : Branch String :=
  ⟨bid, baseSources ++ [source], f.victim, outcome,
    .all [baseGuard f, fact source label evidence], none⟩

def exclusionNr1Rule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-nr1" nr1Source "Der Hersteller hat das Produkt nicht in den Verkehr gebracht"
    "Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 1 ProdHaftG)" f.notMarketed

def exclusionNr2Rule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-nr2" nr2Source "Das Produkt hatte den Fehler bei Inverkehrbringen noch nicht"
    "Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 2 ProdHaftG)" f.defectNotAtMarketing

def exclusionNr3Rule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-nr3" nr3Source "Das Produkt wurde nicht mit wirtschaftlichem Zweck oder beruflich hergestellt/vertrieben"
    "Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 3 ProdHaftG)" f.nonCommercialProduction

def exclusionNr4Rule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-nr4" nr4Source "Der Fehler beruht auf zwingenden Rechtsvorschriften"
    "Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 4 ProdHaftG)" f.mandatoryLawCompliance

def exclusionNr5Rule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-nr5" nr5Source "Der Fehler war nach Stand von Wissenschaft und Technik nicht erkennbar"
    "Ersatzpflicht ausgeschlossen (§ 1 Abs. 2 Nr. 5 ProdHaftG)" f.undiscoverable

def componentExclusionRule (f : Facts) : Branch String :=
  mkExclusion f "exclusion-component" componentSource
    "Der Fehler wurde durch Konstruktion oder Anleitung des Endprodukts verursacht"
    "Ersatzpflicht des Teilproduktherstellers ausgeschlossen (§ 1 Abs. 3 Satz 1 ProdHaftG)" f.componentCause

def rawMaterialRule (f : Facts) : Branch String :=
  ⟨"exclusion-raw-material", baseSources ++ [componentSource, rawSource], f.victim,
    "Teilproduktausschluss gilt entsprechend für den Grundstoffhersteller (§ 1 Abs. 3 Satz 2 ProdHaftG)",
    .all [baseGuard f,
      fact componentSource "Der Fehler wurde durch Konstruktion oder Anleitung des Endprodukts verursacht" f.componentCause,
      fact rawSource "Die verpflichtete Person ist Hersteller eines Grundstoffs" f.rawMaterialManufacturer], none⟩

def burdenVictimRule (f : Facts) : Branch String :=
  ⟨"victim-burden", [victimBurdenSource, defectSource, mainSource], f.victim,
    "Der Geschädigte trägt die Beweislast für Fehler, Schaden und Kausalität (§ 1 Abs. 4 Satz 1 ProdHaftG)",
    .all [.check "Geschädigte Person ist bezeichnet" !f.victim.isEmpty,
      fact defectSource "Das Produkt bietet nicht die berechtigterweise erwartete Sicherheit" f.defect,
      fact victimBurdenSource "Ein Schaden ist eingetreten" f.damageOccurred,
      fact victimBurdenSource "Ursächlicher Zusammenhang zwischen Fehler und Schaden" f.causation], none⟩

def burdenManufacturerRule (f : Facts) : Branch String :=
  ⟨"manufacturer-burden", [manufacturerBurdenSource, mainSource], f.victim,
    "Der Hersteller trägt die Beweislast für den Ausschluss nach § 1 Abs. 2 oder 3 (§ 1 Abs. 4 Satz 2 ProdHaftG)",
    .all [.check "Geschädigte Person ist bezeichnet" !f.victim.isEmpty,
      fact manufacturerBurdenSource "Ob die Ersatzpflicht ausgeschlossen ist, ist streitig" f.exclusionDisputed], none⟩

def branches (f : Facts) : List (Branch String) :=
  [productRule f, defectRule f, laterImprovedRule f, liableRule f, propertyNotCoveredRule f,
    exclusionNr1Rule f, exclusionNr2Rule f, exclusionNr3Rule f, exclusionNr4Rule f, exclusionNr5Rule f,
    componentExclusionRule f, rawMaterialRule f, burdenVictimRule f, burdenManufacturerRule f]

namespace Examples

def liablePerson : Facts := {
  defect := .yes, presentationConsidered := .yes, expectedUseConsidered := .yes, marketTimeConsidered := .yes,
  damageOccurred := .yes, causation := .yes, killedOrInjured := .yes,
  otherThingDamaged := .no, privateOrdinaryUse := .no, mainlyUsedByVictim := .no,
  manufacturerProducer := .yes, notMarketed := .no, defectNotAtMarketing := .no,
  nonCommercialProduction := .no, mandatoryLawCompliance := .no, undiscoverable := .no,
  componentCause := .no, rawMaterialManufacturer := .no, exclusionDisputed := .no, laterImprovedMarketed := .no }

def liableProperty : Facts :=
  { liablePerson with killedOrInjured := .no, otherThingDamaged := .yes, privateOrdinaryUse := .yes, mainlyUsedByVictim := .yes }

def propertyNotPrivate : Facts := { liableProperty with privateOrdinaryUse := .no }

theorem person_liability_and_defect :
    (productRule liablePerson).supported ∧ (defectRule liablePerson).supported ∧
    (liableRule liablePerson).supported ∧ (burdenVictimRule liablePerson).supported := by decide

theorem property_liability_requires_other_private_main_use :
    (liableRule liableProperty).supported ∧ (liableRule propertyNotPrivate).supported = false ∧
    (propertyNotCoveredRule propertyNotPrivate).supported := by decide

theorem exclusions_block_liability :
    (exclusionNr1Rule { liablePerson with notMarketed := .yes }).supported ∧
    (liableRule { liablePerson with notMarketed := .yes }).supported = false ∧
    (exclusionNr2Rule { liablePerson with defectNotAtMarketing := .yes }).supported ∧
    (exclusionNr3Rule { liablePerson with nonCommercialProduction := .yes }).supported ∧
    (exclusionNr4Rule { liablePerson with mandatoryLawCompliance := .yes }).supported ∧
    (exclusionNr5Rule { liablePerson with undiscoverable := .yes }).supported ∧
    (liableRule { liablePerson with undiscoverable := .yes }).supported = false := by decide

theorem component_and_raw_material_exclusions :
    (componentExclusionRule { liablePerson with componentCause := .yes }).supported ∧
    (rawMaterialRule { liablePerson with componentCause := .yes, rawMaterialManufacturer := .yes }).supported ∧
    (liableRule { liablePerson with componentCause := .yes }).supported = false := by decide

theorem later_improved_alone_is_no_defect :
    (laterImprovedRule { liablePerson with defect := .no, laterImprovedMarketed := .yes }).supported ∧
    (defectRule { liablePerson with defect := .no, laterImprovedMarketed := .yes }).supported = false ∧
    (defectRule { liablePerson with laterImprovedMarketed := .yes }).supported := by decide

theorem burdens :
    (burdenVictimRule liablePerson).supported = false ∨
    (burdenManufacturerRule { liablePerson with exclusionDisputed := .yes }).supported ∧
    (productRule { liablePerson with kind := .other }).supported = false ∧
    (productRule { liablePerson with kind := .electricity }).supported := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"prodhaftg-" ++ id, description, branches f, none, [], []⟩

def cases : List PackageCase := [
  demo "1-person-liable" "Tötung oder Körperverletzung durch fehlerhaftes Produkt, kein Ausschluss festgestellt." liablePerson,
  demo "1-property-liable" "Eine andere, privat bestimmte und hauptsächlich verwendete Sache ist beschädigt." liableProperty,
  demo "1-property-not-private" "Die andere Sache ist beschädigt, aber nicht ihrer Art nach privat bestimmt." propertyNotPrivate,
  demo "1-2-nr1" "Der Hersteller hat das Produkt nicht in Verkehr gebracht." { liablePerson with notMarketed := .yes },
  demo "1-2-nr2" "Der Fehler entstand erst nach dem Inverkehrbringen." { liablePerson with defectNotAtMarketing := .yes },
  demo "1-2-nr3" "Keine Herstellung oder Vertreibung mit wirtschaftlichem Zweck oder beruflich." { liablePerson with nonCommercialProduction := .yes },
  demo "1-2-nr4" "Der Fehler beruht auf zwingenden Rechtsvorschriften bei Inverkehrbringen." { liablePerson with mandatoryLawCompliance := .yes },
  demo "1-2-nr5" "Der Fehler war nach Stand von Wissenschaft und Technik nicht erkennbar." { liablePerson with undiscoverable := .yes },
  demo "1-3-component" "Der Fehler wurde durch Konstruktion oder Anleitung des Endprodukts verursacht." { liablePerson with componentCause := .yes },
  demo "1-3-raw-material" "Wie beim Teilprodukt, aber der Hersteller eines Grundstoffs ist verpflichtet." { liablePerson with componentCause := .yes, rawMaterialManufacturer := .yes },
  demo "3-later-improved-only" "Nur ein später verbessertes Produkt kam heraus; ein Fehler ist verneint." { liablePerson with defect := .no, laterImprovedMarketed := .yes },
  demo "1-4-manufacturer-burden" "Streitig ist, ob ein Ausschluss nach Abs. 2 oder 3 eingreift." { liablePerson with exclusionDisputed := .yes },
  demo "1-open-defect" "Ob ein Fehler vorliegt, ist offen; die übrigen Grundlagen sind festgestellt." { liablePerson with defect := .unknown }
]

end Examples

def package : Package :=
  ⟨"liability-and-defences", "Haftung, Produkt und Fehler nach §§ 1–3 ProdHaftG", Examples.cases⟩

end GermanLegalLean.ProdHaftG.LiabilityAndDefences
