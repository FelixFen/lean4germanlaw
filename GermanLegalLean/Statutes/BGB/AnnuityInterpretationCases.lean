import GermanLegalLean.Statutes.BGB.AnnuityInterpretation
import GermanLegalLean.Statutes.BGB.AnnuityPromiseFormCases

namespace GermanLegalLean.BGB.AnnuityInterpretationCases

open AnnuityInterpretation
open AnnuityPromiseFormCases (paperCase qesCase maintenance)
open AnnuityPromiseFormCases.Fixtures
open Obligations (Datum)

def reviewKey : ReviewKey :=
  ⟨entitlement,paperCase.promise.key.contract,paperCase.promise.concluded,paperCase.promise.asOf⟩

def wording (label : String) : ClauseReview := ⟨entitlement,reviewKey.entitlementBasis,label,reviewKey.asOf,.yes⟩

def statutoryDefaults : Review :=
  ⟨reviewKey,.fromPromise paperCase .yes,wording "Dauerklausel 4",
    .doubtAfterInterpretation .yes,
    ⟨wording "Betragsklausel 7",⟨120000,"EUR-Cent"⟩,.yes,.doubtAfterInterpretation .yes⟩⟩

def anotherLife : Review :=
  {statutoryDefaults with duration := .specifiedLife "Liv Ott" .yes }

def explicitMonthly : Review :=
  {statutoryDefaults with amount.reading := .expresslyDetermined .monthly .yes}

def noEffectiveDuty : Review :=
  {statutoryDefaults with basis := .fromPromise maintenance .yes}

def fullPeriod : PeriodReview :=
  ⟨⟨entitlement,"Rechtlich geprüfter Dreimonatsabschnitt Frühjahr",70,140,.money "EUR-Cent" .yes,.unknown⟩,
    .establishedDeath creditor (event "Tod von Nila während des ersten Abschnitts" 98) .unknown,
    .creditorEvidence,
    some ⟨entitlement,"Rechtlich geprüfter Dreimonatsabschnitt Frühjahr",70,140,.yes⟩,.unknown⟩

def fractionalQuarter : Review :=
  {statutoryDefaults with amount.stated.units := 120001}

def differentLifeAtStart : PeriodReview :=
  {fullPeriod with measuringLife := .assessed "Liv Ott" fullPeriod.period.interval fullPeriod.period.startingAt .yes}

def successorAsYetUnknown : PeriodReview :=
  {fullPeriod with creditorLife := .establishedDeath creditor (event "Tod vor dem beurteilten Zahlungsbeginn" 61) .unknown}

def secondPeriod : PeriodReview :=
  let id := "Späterer Anlass nach dem Tod"
  {fullPeriod with
    period := ⟨entitlement,id,140,200,.money "EUR-Cent" .yes,.unknown⟩
    allocation := some ⟨entitlement,id,140,200,.yes⟩}

def inKind : PeriodReview :=
  {fullPeriod with
    period := ⟨entitlement,"Saisonabschnitt",70,140,.other "Ermittelte Vorratsleistung für die Liefersaison" .yes,.unknown⟩
    allocation := none}

private def amountEquals (d : Datum Nat) (n : Nat) : Bool :=
  match d with | .found value => value == n | _ => false

private def amountOpen : Datum Nat → Bool
  | .unknown => true | _ => false

private def amountDisputed : Datum Nat → Bool
  | .disputed => true | _ => false

theorem the_presumptions_require_a_proved_obligation_and_actual_doubt_after_interpretation :
    statutoryDefaults.owed.established = true ∧
      statutoryDefaults.defaultCreditorLife.established = true ∧
      statutoryDefaults.defaultAnnualAmount.established = true ∧
      (statutoryDefaults.annualAmount == some ⟨120000,"EUR-Cent"⟩) = true ∧
      noEffectiveDuty.defaultCreditorLife.established false = true ∧
      noEffectiveDuty.defaultAnnualAmount.established false = true ∧
      isOpen ({statutoryDefaults with duration := .unknown}.defaultCreditorLife) = true ∧
      isOpen ({statutoryDefaults with duration := .specifiedLife "Andere Person" .no}.defaultCreditorLife) = true ∧
      isOpen ({statutoryDefaults with amount.reading := .expresslyDetermined .monthly .no}.defaultAnnualAmount) = true := by decide +kernel

theorem a_specified_third_person_changes_only_the_measuring_life :
    anotherLife.defaultCreditorLife.established false = true ∧
      (anotherLife.withMeasuringLife fun person => .check "Dieselbe Maßstabsperson" (person == "Liv Ott")).established = true ∧
      isOpen (fullPeriod.fullAmount anotherLife) = true ∧
      (differentLifeAtStart.fullAmount anotherLife).established = true ∧
      (explicitMonthly.annualAmount == none) = true := by decide +kernel

theorem a_quarter_of_the_proved_uniform_yearly_sum_passes_through_the_existing_payment_rules :
    amountEquals (fullPeriod.moneyDue statutoryDefaults) 30000 = true ∧
      (fullPeriod.fullAmount statutoryDefaults).established = true ∧
      (successorAsYetUnknown.fullAmount statutoryDefaults).established false = true ∧
      (secondPeriod.fullAmount statutoryDefaults).established false = true ∧
      amountOpen (fullPeriod.moneyDue explicitMonthly) = true ∧
      amountDisputed ({fullPeriod with period.totalMoneyForThePeriod := .found 30001}.moneyDue statutoryDefaults) = true ∧
      amountDisputed ({fullPeriod with period.kind := .money "CHF-Rappen" .yes}.moneyDue statutoryDefaults) = true ∧
      (inKind.fullAmount statutoryDefaults).established = true := by decide +kernel

theorem an_unresolved_fractional_quarter_keeps_rounding_open_and_rejects_a_contradictory_amount :
    amountOpen (fullPeriod.moneyDue fractionalQuarter) = true ∧
      amountOpen ({fullPeriod with period.totalMoneyForThePeriod := .found 30001}.moneyDue fractionalQuarter) = true ∧
      amountDisputed ({fullPeriod with period.totalMoneyForThePeriod := .found 900000}.moneyDue fractionalQuarter) = true ∧
      amountEquals ({fullPeriod with allocation := none, period.totalMoneyForThePeriod := .found 30001}.moneyDue fractionalQuarter)
        30001 = true := by
  decide +kernel

private def rentRow (id description : String) (r : Review) (b : PeriodReview) : PackageCase :=
  row "annuity-interpretation" id description r.key.asOf (r.findings ++ [b.finding r])

def cases : List PackageCase := [
  rentRow "actual-doubt-and-full-quarter" "Für die wirksame Leibrente sind nach Auslegung Lebensdauer und Zeitbezug des geschuldeten Betrags zweifelhaft. Die feststehende gleichmäßige Jahresleistung von 1.200 Euro ergibt 300 Euro je geprüftem Dreimonatsabschnitt. Nila lebt bei dessen Beginn." statutoryDefaults fullPeriod,
  rentRow "different-identified-measuring-life" "Die konkrete Vereinbarung stellt auf das Leben der dritten Person Liv ab. Ein eigener Lebensbeleg betrifft Liv am Beginn genau dieses Abschnitts." anotherLife differentLifeAtStart,
  rentRow "wrong-subject-survival" "Die Laufzeit hängt von einem dritten Menschen ab. Für den Beginn des konkret geprüften Abschnitts ist allein das Leben der Gläubigerin nachgewiesen." anotherLife fullPeriod,
  rentRow "explicit-monthly-amount" "Der Prüfstoff weist den Betrag ausdrücklich einem Monat zu. Ein ggf. daraus abgeleiteter Dreimonatsbetrag wird in diesem Rechenweg nicht ermittelt." explicitMonthly fullPeriod,
  rentRow "unresolved-interpretation" "Ein konkretes Auslegungsergebnis oder ein rechtlich verbleibender Zweifel über die Lebensdauer ist noch nicht festgestellt."
    {statutoryDefaults with duration := .unknown} fullPeriod,
  rentRow "unestablished-annuity-obligation" "Der als Grundlage bezeichneten familienrechtlichen Rentenerklärung fehlt nach vollständiger Prüfung die gesetzlich erforderliche Form."
    noEffectiveDuty fullPeriod,
  rentRow "died-before-start" "Die nach der Zweifelsregel maßgebliche Gläubigerin starb bereits vor Beginn des betrachteten ersten Abschnitts."
    statutoryDefaults successorAsYetUnknown,
  rentRow "next-section-after-death" "Die Gläubigerin hatte den vorigen Abschnitt begonnen. Der jetzt geprüfte spätere Abschnitt setzt erst nach ihrem feststehenden Tod ein."
    statutoryDefaults secondPeriod,
  rentRow "conflicting-period-value" "Gleichmäßige Verteilung des feststehenden Jahresbetrags ergibt 300 Euro. Dieselbe Akte erfasst zusätzlich 300,01 Euro für exakt denselben Zeitabschnitt."
    statutoryDefaults {fullPeriod with period.totalMoneyForThePeriod := .found 30001},
  rentRow "fractional-quarter-without-rounding-assessment"
    "Der gleichmäßig zu verteilende Jahresbetrag ist nicht als vier gleich hohe Centbeträge darstellbar. Eine rechtliche Zuordnung der Reste fehlt."
    fractionalQuarter fullPeriod,
  rentRow "fractional-quarter-conflicting-amount"
    "Die behaupteten 9.000 Euro für ein Viertel widersprechen schon der bestätigten gleichmäßigen Jahresverteilung von 1.200,01 Euro; die Rundungsfrage bleibt separat."
    fractionalQuarter {fullPeriod with period.totalMoneyForThePeriod := .found 900000},
  rentRow "in-kind-period" "Für die konkret geschuldete saisonbezogene Sachrente ist der Vorausleistungsabschnitt nach Zweck und Beschaffenheit bestimmt."
    {statutoryDefaults with amount.qualifiesAsTheSpecifiedRentAmount := .unknown} inKind]

def package : Package := ⟨"annuity-interpretation","Auslegung von Dauer und Betrag einer bestehenden Leibrente und Anschluss an § 760",cases⟩

end GermanLegalLean.BGB.AnnuityInterpretationCases
