import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.UStG

open BGB

private abbrev turnoverSource := "USTG-1-1-1-S1"
private abbrev orderSource := "USTG-1-1-1-S2-ANORDNUNG"
private abbrev deemedSource := "USTG-1-1-1-S2-FIKTION"
private abbrev traderSource := "USTG-2-1-S1"
private abbrev activitySource := "USTG-2-1-S3"
private abbrev goodsSource := "USTG-3-1"
private abbrev serviceSource := "USTG-3-9-S1"

/-- Feststellungen zur Person, ihrer für den Unternehmerstatus maßgeblichen
    Gesamttätigkeit und einem einzelnen Umsatz.
    Der Ausschnitt betrifft den gewöhnlichen Leistungsaustausch außerhalb von
    Sondertatbeständen (insbesondere keine Geschäftsveräußerung oder unentgeltliche
    Wertabgabe). Selbstständigkeit, Leistungsort, Gegenleistungsbezug und Zuordnung
    zum Unternehmen sind rechtlich gewürdigte Fallprämissen. -/
structure Facts where
  independent : Evidence
  sustained : Evidence
  forRevenue : Evidence
  performed : Evidence
  deemedPerformed : Evidence
  ordered : Evidence
  disposition : Evidence
  domestic : Evidence
  forConsideration : Evidence
  inEnterprise : Evidence
  deriving Repr

def commercialActivity (f : Facts) : Guard := .conj
  (.fact "Die Tätigkeit ist nachhaltig." f.sustained [activitySource])
  (.fact "Die Tätigkeit dient der Erzielung von Einnahmen." f.forRevenue [activitySource])

def entrepreneur (f : Facts) : Guard := .conj
  (.fact "Der Leistende übt die Tätigkeit selbstständig aus." f.independent [traderSource])
  (commercialActivity f)

def execution (f : Facts) : Guard := .disj
  (.fact "Die bezeichnete Leistung wurde tatsächlich ausgeführt." f.performed [turnoverSource])
  (.fact "Die bezeichnete Leistung gilt nach gesetzlicher Vorschrift als ausgeführt."
    f.deemedPerformed [deemedSource])

private def powerOfDisposition (f : Facts) : Guard :=
  .fact "Der Leistende oder sein Beauftragter befähigt den Abnehmer oder dessen Beauftragten, im eigenen Namen über einen Gegenstand zu verfügen."
    f.disposition [goodsSource]

/-- Für diesen Zweig gelten keine besonderen gesetzlichen Lieferungsfiktionen. -/
def goods (f : Facts) : Guard := .all [entrepreneur f, execution f, powerOfDisposition f]

/-- Bei den hier betrachteten Leistungen bestimmt die Verschaffung der
    Verfügungsmacht die Abgrenzung. Ein fehlender Beleg genügt nicht für die
    positive Einordnung als sonstige Leistung. -/
def service (f : Facts) : Guard := .all [entrepreneur f, execution f, .neg (powerOfDisposition f)]

/-- § 1 Abs. 1 Nr. 1 erfasst beide Leistungsarten. Bei feststehender Leistung
    kann daher die genaue Abgrenzung offenbleiben. -/
def taxable (f : Facts) : Guard := .all [
  entrepreneur f, execution f,
  .fact "Der steuerrechtliche Leistungsort liegt im Inland." f.domestic [turnoverSource],
  .fact "Die Leistung wird gegen Entgelt ausgeführt." f.forConsideration [turnoverSource],
  .fact "Die Leistung erfolgt im Rahmen des Unternehmens des Leistenden." f.inEnterprise [turnoverSource]]

theorem commercialActivity_iff (f : Facts) :
    (commercialActivity f).established = true ↔ f.sustained = .yes ∧ f.forRevenue = .yes := by
  simp [commercialActivity, Guard.established, Guard.fact]

theorem entrepreneur_iff (f : Facts) : (entrepreneur f).established = true ↔
    f.independent = .yes ∧ f.sustained = .yes ∧ f.forRevenue = .yes := by
  simp [entrepreneur, Guard.established, Guard.fact, commercialActivity_iff]

theorem execution_iff (f : Facts) : (execution f).established = true ↔
    f.performed = .yes ∨ f.deemedPerformed = .yes := by
  simp [execution, Guard.established, Guard.fact]

theorem goods_iff (f : Facts) : (goods f).established = true ↔
    (entrepreneur f).established = true ∧ (execution f).established = true ∧
      f.disposition = .yes := by
  simp [goods, Guard.all, Guard.established, powerOfDisposition, Guard.fact]

theorem service_iff (f : Facts) : (service f).established = true ↔
    (entrepreneur f).established = true ∧ (execution f).established = true ∧
      f.disposition = .no := by
  simp [service, Guard.all, Guard.established, powerOfDisposition, Guard.fact]

theorem taxable_iff (f : Facts) : (taxable f).established = true ↔
    (f.independent = .yes ∧ f.sustained = .yes ∧ f.forRevenue = .yes) ∧
    (f.performed = .yes ∨ f.deemedPerformed = .yes) ∧
    f.domestic = .yes ∧ f.forConsideration = .yes ∧ f.inEnterprise = .yes := by
  simp [taxable, Guard.all, Guard.established, Guard.fact, entrepreneur_iff, execution_iff]

theorem taxable_independent_of_order (f : Facts) (order : Evidence) :
    taxable {f with ordered := order} = taxable f := rfl

def findings (f : Facts) : List (Branch String) := [
  ⟨"ustg.activity", [activitySource], "Tätigkeit", "Die Tätigkeit ist gewerblich oder beruflich.", commercialActivity f, none⟩,
  ⟨"ustg.entrepreneur", [traderSource, activitySource], "Leistender", "Der Leistende ist Unternehmer.", entrepreneur f, none⟩,
  ⟨"ustg.goods", [goodsSource, traderSource, activitySource, turnoverSource, deemedSource], "Umsatz",
    "Es liegt eine Lieferung des Unternehmers nach § 3 Abs. 1 vor.", goods f, none⟩,
  ⟨"ustg.service", [serviceSource, goodsSource, traderSource, activitySource, turnoverSource, deemedSource], "Umsatz",
    "Es liegt eine sonstige Leistung des Unternehmers nach § 3 Abs. 9 Satz 1 vor.", service f, none⟩,
  ⟨"ustg.taxable", [turnoverSource, orderSource, deemedSource, traderSource, activitySource], "Umsatz",
    "Der Umsatz ist nach § 1 Abs. 1 Nr. 1 im geprüften Grundfall steuerbar.", taxable f, none⟩]

private def mkCase (id description : String) (f : Facts) : PackageCase := {
  id := id, description := description, findings := findings f,
  premises := [⟨"Der Umsatz beruht auf gesetzlicher oder behördlicher Anordnung.", f.ordered,
    .casePremise, [orderSource]⟩] }

def shopSale : Facts := {
  independent := .yes, sustained := .yes, forRevenue := .yes,
  performed := .yes, deemedPerformed := .no, ordered := .no, disposition := .yes,
  domestic := .yes, forConsideration := .yes, inEnterprise := .yes }

def package : BGB.Package := {
  id := "ustg", title := "UStG · Steuerbare Leistungen, Unternehmer und Leistungsarten",
  cases := [
    mkCase "ustg-verkauf" "Ein Händler verkauft und übergibt eine Ware im Inland gegen Entgelt." shopSale,
    mkCase "ustg-beratung" "Eine selbstständige Beraterin berät nachhaltig gegen Honorar zum Selbstkostenpreis."
      {shopSale with disposition := .no},
    mkCase "ustg-privatverkauf" "Eine Einzelhändlerin verkauft ihr privates Fahrrad außerhalb ihres Unternehmens."
      {shopSale with inEnterprise := .no},
    mkCase "ustg-weisungsgebunden" "Ein weisungsgebundener Arbeitnehmer erbringt eine Arbeitsleistung."
      {shopSale with independent := .no, disposition := .no, inEnterprise := .no},
    mkCase "ustg-leistungsort-offen" "Bei einer Beratung ist der steuerrechtliche Leistungsort ungeklärt."
      {shopSale with disposition := .no, domestic := .unknown},
    mkCase "ustg-einordnung-offen" "Eine Leistung steht fest. Ob Verfügungsmacht verschafft wurde, ist streitig."
      {shopSale with disposition := .disputed},
    mkCase "ustg-anordnung" "Der Händler überträgt die Ware gegen Entgelt aufgrund behördlicher Anordnung."
      {shopSale with ordered := .yes},
    mkCase "ustg-ausfuehrungsfiktion" "Die Ausführung gilt im Sachverhalt kraft besonderer gesetzlicher Vorschrift als erfolgt."
      {shopSale with performed := .no, deemedPerformed := .yes}
  ] }

end GermanLegalLean.UStG
