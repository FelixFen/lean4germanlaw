import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.StGB.Fine

open BGB (Branch Package PackageCase)

abbrev rateAmountSource := "stgb.40.2.4.daily-rate-one-to-thirty-thousand-euros"
abbrev decisionSource := "stgb.40.4.number-and-amount-stated"
abbrev reliefSource := "stgb.42.1.payment-relief-if-immediate-payment-unreasonable"
abbrev substituteSource := "stgb.43.1.substitute-imprisonment-for-uncollectable-fine"
abbrev twoRatesSource := "stgb.43.2.two-rates-one-day"
abbrev oneDaySource := "stgb.43.3.at-least-one-day"
abbrev creditSource := "stgb.51.1.1.custody-credited-against-fine"
abbrev withheldSource := "stgb.51.1.2.court-may-withhold-credit"
abbrev dayRateSource := "stgb.51.4.1.one-day-custody-one-rate"

structure Fine where
  person : String
  rates : Nat
  rateEuros : Nat
  custodyDays : Nat := 0
  creditWithheld : Bool := false
  paidEuros : Nat := 0
  uncollectable : Evidence := .unknown
  immediatePaymentUnreasonable : Evidence := .unknown
  deriving Repr

def Fine.valid (f : Fine) : Bool :=
  5 ≤ f.rates && f.rates ≤ 360 && 1 ≤ f.rateEuros && f.rateEuros ≤ 30000

def Fine.total (f : Fine) : Nat := f.rates * f.rateEuros

/-- Angerechnete Tagessätze: ein Tag Freiheitsentziehung je Tagessatz, höchstens bis zur Zahl der Tagessätze. -/
def Fine.credited (f : Fine) : Nat := if f.creditWithheld then 0 else min f.custodyDays f.rates

/-- Offene Tagessätze nach Anrechnung und Zahlung; nur voll bezahlte Tagessätze zählen. -/
def Fine.open (f : Fine) : Nat := f.rates - f.credited - f.paidEuros / f.rateEuros

/-- Ersatzfreiheitsstrafe in Tagen: zwei Tagessätze je Tag, mindestens ein Tag.
    shortcut: ein halber Tag bei ungerader Zahl wird abgerundet; die Vollstreckungspraxis ist hier nicht abgebildet. -/
def substituteDays (openRates : Nat) : Nat := if openRates == 0 then 0 else max 1 (openRates / 2)

def daysText (n : Nat) : String := if n == 1 then "1 Tag" else s!"{n} Tagen"

def Fine.imposed (f : Fine) : Guard := .all [
  .check "Der Verurteilte ist bezeichnet" !f.person.isEmpty,
  .check "Zahl (5 bis 360) und Höhe (1 bis 30.000 Euro) der Tagessätze liegen im gesetzlichen Rahmen" f.valid]

def Fine.creditApplies (f : Fine) : Guard := .all [
  f.imposed,
  .check "Freiheitsentziehung aus Anlass der Tat ist erlitten" (f.custodyDays > 0),
  .check "Das Gericht hat die Anrechnung nicht ausgeschlossen" !f.creditWithheld]

def Fine.substitute (f : Fine) : Guard := .all [
  f.imposed,
  .fact "Die Geldstrafe ist uneinbringlich" f.uncollectable [substituteSource],
  .check "Tagessätze sind noch offen" (f.open > 0)]

def Fine.relief (f : Fine) : Guard := .all [
  f.imposed,
  .fact "Die sofortige Zahlung ist nach den Verhältnissen nicht zuzumuten" f.immediatePaymentUnreasonable [reliefSource]]

def Fine.findings (f : Fine) : List (Branch String) :=
  [⟨"stgb-40-fine", [rateAmountSource, decisionSource], f.person,
     s!"Geldstrafe von {f.rates} Tagessätzen zu je {f.rateEuros} Euro, insgesamt {f.total} Euro", f.imposed, none⟩,
   ⟨"stgb-51-credit", [creditSource, withheldSource, dayRateSource], f.person,
     s!"Auf die Geldstrafe werden {f.credited} Tagessätze angerechnet", f.creditApplies, none⟩,
   ⟨"stgb-43-substitute", [substituteSource, twoRatesSource, oneDaySource, dayRateSource], f.person,
     s!"Ersatzfreiheitsstrafe von {daysText (substituteDays f.open)} für {if f.open == 1 then "1 offenen Tagessatz" else s!"{f.open} offene Tagessätze"}", f.substitute, none⟩,
   ⟨"stgb-42-relief", [reliefSource], f.person,
     "Das Gericht bewilligt eine Zahlungsfrist oder Teilzahlungen", f.relief, none⟩]

namespace Examples

def driver : Fine := ⟨"Gina Wahl", 60, 40, 0, false, 0, .unknown, .unknown⟩

theorem total_is_number_times_amount_and_limits_hold :
    driver.total = 2400 ∧ driver.imposed.established ∧
    ({ driver with rateEuros := 0 } : Fine).imposed.established false ∧
    ({ driver with rateEuros := 30001 } : Fine).imposed.established false ∧
    ({ driver with rates := 4 } : Fine).imposed.established false := by decide

theorem custody_counts_one_rate_per_day_unless_withheld :
    ({ driver with custodyDays := 10 } : Fine).credited = 10 ∧
    ({ driver with custodyDays := 90 } : Fine).credited = 60 ∧
    ({ driver with custodyDays := 10, creditWithheld := true } : Fine).credited = 0 := by decide

theorem two_rates_make_one_day_with_a_minimum_of_one :
    substituteDays 60 = 30 ∧ substituteDays 1 = 1 ∧ substituteDays 0 = 0 ∧ substituteDays 7 = 3 := by decide

theorem uncollectable_rest_after_credit_and_payment :
    let f : Fine := { driver with custodyDays := 10, paidEuros := 1000, uncollectable := .yes }
    f.open = 25 ∧ substituteDays f.open = 12 ∧ f.substitute.established := by decide

theorem fully_paid_fine_leaves_no_substitute :
    ({ driver with paidEuros := 2400, uncollectable := .yes } : Fine).substitute.established false := by decide

theorem substitute_days_never_exceed_open_rates (n : Nat) : substituteDays n ≤ n := by
  unfold substituteDays
  split
  · omega
  · have : n ≠ 0 := by simp_all
    simp only [Nat.max_def]; split <;> omega

private def demo (id description : String) (f : Fine) : PackageCase :=
  ⟨"stgb-" ++ id, description, f.findings, none, [],
    ["Zahl und Höhe der Tagessätze sind rechtskräftig festgesetzt; Haftdauer und Zahlungen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "40-fine" "60 Tagessätze zu 40 Euro." driver,
  demo "40-rate-too-high" "Ein Tagessatz von 30.001 Euro überschreitet § 40 Abs. 2 Satz 4." { driver with rateEuros := 30001 },
  demo "51-credit" "Zehn Tage Untersuchungshaft werden angerechnet." { driver with custodyDays := 10 },
  demo "51-withheld" "Das Gericht schließt die Anrechnung aus." { driver with custodyDays := 10, creditWithheld := true },
  demo "43-substitute" "Nach Anrechnung von zehn Tagen und Zahlung von 1.000 Euro ist der Rest uneinbringlich."
    { driver with custodyDays := 10, paidEuros := 1000, uncollectable := .yes },
  demo "43-paid" "Die Geldstrafe ist vollständig bezahlt." { driver with paidEuros := 2400, uncollectable := .yes },
  demo "43-one-day" "Ein einziger Tagessatz ist offen und uneinbringlich." { driver with paidEuros := 2360, uncollectable := .yes },
  demo "42-relief" "Sofortige Zahlung ist nicht zuzumuten." { driver with immediatePaymentUnreasonable := .yes }
]

end Examples

def package : Package := ⟨"fine","Geldstrafe, Zahlungserleichterungen, Ersatzfreiheitsstrafe und Anrechnung nach §§ 40, 42, 43, 51 StGB",Examples.cases⟩

end GermanLegalLean.StGB.Fine
