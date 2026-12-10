import Lean.Data.Json

namespace GermanLegalLean.EStG

open Lean

/-- § 2 Abs. 3 EStG. Alle Werte werden in Cent übergeben.
    Die abzugsfähigen Beträge sind zuvor nach ihrer jeweiligen Norm zu bestimmen. -/
def totalIncome (sumIncome : Int) (age singleParent farming : Nat) : Int :=
  sumIncome - age - singleParent - farming

/-- § 2 Abs. 4 und 5 EStG. Zwischenergebnisse dürfen negativ werden. -/
def incomeAfterDeductions (base : Int) (special exceptional : Nat) : Int :=
  base - special - exceptional

def taxableIncome (income : Int) (childAllowance otherDeductions : Nat) : Int :=
  income - childAllowance - otherDeductions

/-- Die Eingangsgröße enthält die separat zu besteuernden Kapitalerträge noch
    nicht (§ 2 Abs. 5b). Für außersteuerliche Normen sind die Anpassungen nach
    Abs. 5a vorzunehmen. Der Kinderbetreuungsabzug gilt nur für die drei
    Bezugsgrößen der Absätze 1 bis 3. -/
def nonTaxBase (base : Int) (capital separateExempt nondeductible childcare : Nat)
    (beforeIncome : Bool) : Int :=
  base + capital + separateExempt - nondeductible - (if beforeIncome then childcare else 0)

structure BenefitMonth where
  anspruchCent : Nat
  wegen70NichtAusgezahlt : Bool
  deriving FromJson

def benefitAddBack (months : List BenefitMonth) : Nat :=
  (months.map fun month => if month.wegen70NichtAusgezahlt then 0 else month.anspruchCent).sum

structure AssessmentFigures where
  tarifsteuerCent : Nat
  unterschied32cCent : Nat
  auslandssteuerAnrechnungCent : Nat
  ermaessigungenCent : Nat
  steuer32dCent : Nat
  steuer34cCent : Nat
  forstschaedenZuschlagCent : Nat
  riesterAbzugAngewandt : Bool
  zulagenanspruchOhneErhoehung84Cent : Nat
  kinderfreibetragAngewandt : Bool
  kindergeldMonate : List BenefitMonth
  deriving FromJson

/-- § 2 Abs. 6 Sätze 1–3. Die Riester-Zulage ist ohne die Erhöhung nach
    § 84 Satz 2 anzugeben. Das Kindergeld wird je Anspruch und Kalendermonat
    erfasst, damit die Ausnahme des § 70 Abs. 1 Satz 2 monatsgenau wirkt. -/
def assessedTax (f : AssessmentFigures) : Int :=
  (f.tarifsteuerCent : Int) - f.unterschied32cCent - f.auslandssteuerAnrechnungCent -
    f.ermaessigungenCent + f.steuer32dCent + f.steuer34cCent + f.forstschaedenZuschlagCent +
    (if f.riesterAbzugAngewandt then f.zulagenanspruchOhneErhoehung84Cent else 0) +
    (if f.kinderfreibetragAngewandt then benefitAddBack f.kindergeldMonate else 0)

private def stepFields : List (String × List String) := [
  ("gesamtbetrag", ["summeEinkuenfteCent", "altersentlastungCent", "alleinerziehendeCent", "abzug13Cent"]),
  ("einkommen", ["gesamtbetragCent", "sonderausgabenCent", "aussergewoehnlicheBelastungenCent"]),
  ("zve", ["einkommenCent", "kinderfreibetraegeCent", "weitereAbzuegeCent"]),
  ("aussersteuerlich", ["bezugsart", "bezugsbetragCent", "gesondertBesteuerteKapitalertraegeCent",
    "steuerfreieBetraege3Nr40Cent", "nichtAbziehbareBetraege3cCent", "kinderbetreuungCent"]),
  ("festsetzung", ["tarifsteuerCent", "unterschied32cCent", "auslandssteuerAnrechnungCent",
    "ermaessigungenCent", "steuer32dCent", "steuer34cCent", "forstschaedenZuschlagCent",
    "riesterAbzugAngewandt", "zulagenanspruchOhneErhoehung84Cent", "kinderfreibetragAngewandt",
    "kindergeldMonate"])]

private def benefitFields := ["anspruchCent", "wegen70NichtAusgezahlt"]
private def nonTaxKinds := ["einkuenfte", "summe", "gesamtbetrag", "einkommen", "zve"]

/-- Alle Felder des gewählten Schritts sind erforderlich. Geldbeträge sind
    ganze Cent, Abzugs- und Hinzurechnungsbeträge sind nichtnegativ. Zum
    steuerlichen zvE ist der tatsächlich gewährte Kinderfreibetrag einzusetzen.
    Für ein anderes an das zvE anknüpfendes Gesetz ist gemäß § 2 Abs. 5 Satz 2
    der Freibetrag in allen Fällen des § 32 einzusetzen. -/
def assessmentSchema : Json := Json.mkObj [
  ("schritte", Json.mkObj (stepFields.map fun (name, keys) => (name, toJson keys))),
  ("bezugsarten", toJson nonTaxKinds), ("felderJeKindergeldmonat", toJson benefitFields)]

private def checkFields (obj : Json) (fields : List String) : Except String Unit := do
  for key in (← obj.getObj?).fold (fun keys key _ => key :: keys) [] do
    unless fields.contains key do throw s!"Unbekanntes Eingabefeld: {key}"
  for key in fields do
    let _ ← obj.getObjVal? key

/-- Wertet einen der in `assessmentSchema` benannten Schritte aus.
    Die Antwort enthält `schritt` und das vorzeichenbehaftete `ergebnisCent`. -/
def assessmentBaseJson (step : String) (facts : Json) : Except String Json := do
  let some (_, fields) := stepFields.find? (fun row => row.1 == step)
    | throw s!"Unbekannter Berechnungsschritt: {step}"
  checkFields facts fields
  let readInt := fun (k : String) => facts.getObjValAs? Int k
  let readNat := fun (k : String) => facts.getObjValAs? Nat k
  let result ← match step with
    | "gesamtbetrag" => do
      pure <| totalIncome (← readInt "summeEinkuenfteCent")
        (← readNat "altersentlastungCent") (← readNat "alleinerziehendeCent") (← readNat "abzug13Cent")
    | "einkommen" => do
      pure <| incomeAfterDeductions (← readInt "gesamtbetragCent")
        (← readNat "sonderausgabenCent") (← readNat "aussergewoehnlicheBelastungenCent")
    | "zve" => do
      pure <| taxableIncome (← readInt "einkommenCent")
        (← readNat "kinderfreibetraegeCent") (← readNat "weitereAbzuegeCent")
    | "aussersteuerlich" => do
      let kind ← facts.getObjValAs? String "bezugsart"
      unless nonTaxKinds.contains kind do throw s!"Unbekannte außersteuerliche Bezugsart: {kind}"
      pure <| nonTaxBase (← readInt "bezugsbetragCent") (← readNat "gesondertBesteuerteKapitalertraegeCent")
        (← readNat "steuerfreieBetraege3Nr40Cent") (← readNat "nichtAbziehbareBetraege3cCent")
        (← readNat "kinderbetreuungCent") (["einkuenfte", "summe", "gesamtbetrag"].contains kind)
    | "festsetzung" => do
      for month in ← (← facts.getObjVal? "kindergeldMonate").getArr? do checkFields month benefitFields
      pure <| assessedTax (← fromJson? facts)
    | _ => throw s!"Unbekannter Berechnungsschritt: {step}"
  return Json.mkObj [("schritt", toJson step), ("ergebnisCent", toJson result)]

theorem totalIncome_deductions (s : Int) (a e f : Nat) :
    totalIncome s a e f + ↑a + ↑e + ↑f = s := by unfold totalIncome; omega

theorem childcare_adjustment (s : Int) (c e n k : Nat) :
    nonTaxBase s c e n k false - nonTaxBase s c e n k true = (k : Int) := by
  unfold nonTaxBase
  simp
  omega

theorem unpaid_month_excluded (n : Nat) (later : List BenefitMonth) :
    benefitAddBack (⟨n, true⟩ :: later) = benefitAddBack later := by simp [benefitAddBack]

#guard totalIncome 500 600 200 300 = -600
#guard incomeAfterDeductions 2000 550 400 = 1050
#guard taxableIncome 3000 1000 500 = 1500
#guard nonTaxBase 1000 700 150 100 50 true = 1700
#guard nonTaxBase 1000 700 150 100 50 false = 1750
#guard assessedTax ⟨10000, 50, 80, 90, 40, 20, 10, true, 250, true,
    [⟨100, false⟩, ⟨100, true⟩]⟩ = 10200
#guard assessedTax ⟨10000, 50, 80, 90, 40, 20, 10, false, 250, false,
    [⟨100, false⟩, ⟨100, true⟩]⟩ = 9850

#print axioms GermanLegalLean.EStG.totalIncome_deductions
#print axioms GermanLegalLean.EStG.childcare_adjustment
#print axioms GermanLegalLean.EStG.unpaid_month_excluded

end GermanLegalLean.EStG
