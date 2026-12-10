import GermanLegalLean.Statutes.BGB.AnnuityPeriods
import GermanLegalLean.Statutes.BGB.TortFoundationsCases

namespace GermanLegalLean.BGB.AnnuityPeriodCases

open AnnuityPeriods
open TortFoundationsCases (event asOf)

private def entitlement : AnnuityKey := ⟨"Leibrente aus dem geprüften Grund", "Sven", "Nila"⟩
private def duty (evidence : Evidence) : Guard :=
  .fact "Die Leibrente ist aus einem eigenständig geprüften Rechtsgrund geschuldet" evidence [advanceSource]
private def quarter : Period := ⟨entitlement,"Abschnitt A",75,155,.money "EUR" .yes,.found 13200⟩
private def shortQuarter : Period := {quarter with kind := .money "EUR" .no}
private def firewood : Period := ⟨entitlement,"Liefersaison",75,130,.other "Brennholz" .yes,.unknown⟩
private def afterStart : LifeEvidence := .establishedDeath entitlement.creditor (event "Tod Nila" 102) .unknown
private def beforeStart : LifeEvidence := .establishedDeath entitlement.creditor (event "Tod Nila vor Beginn" 72) .unknown
private def sameMark : LifeEvidence := .establishedDeath entitlement.creditor (event "Tod Nila am Abschnittsbeginn" 75) .unknown
private def isOpen (guard : Guard) : Bool := !guard.established && !guard.established false

theorem cash_and_in_kind_annuities_have_two_independent_advance_period_standards :
    quarter.advanceBy entitlement (duty .yes) = some 75 ∧
    (shortQuarter.determined entitlement (duty .yes)).established false ∧
    firewood.advanceBy entitlement (duty .yes) = some 75 ∧
    ({firewood with kind := .other "Brennholz" .no}.determined entitlement (duty .yes)).established false ∧
    (quarter.advance entitlement (duty .no)).established false := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩ <;> decide

theorem the_creditor_can_die_later_without_losing_the_amount_for_the_full_period :
    quarter.moneyForWholePeriod entitlement (duty .yes) afterStart asOf = .found 13200 ∧
    (quarter.fullAmount entitlement (duty .yes) beforeStart asOf).established false ∧
    isOpen (quarter.fullAmount entitlement (duty .yes) sameMark asOf) := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

private def row (id text : String) (period : Period) (valid : Evidence) (life : LifeEvidence) : PackageCase :=
  let typeSource := match period.kind with
    | .money .. => monetarySource
    | .other .. => inKindSource
  let amount := match period.moneyForWholePeriod entitlement (duty valid) life asOf with
    | .found value => s!"Für den ganzen Abschnitt sind {value} Cent geschuldet."
    | _ => "Bei belegtem Erleben des Abschnittsbeginns ist die ganze Abschnittsleistung geschuldet."
  ⟨"annuity-periods-" ++ id,text,[
    ⟨"advance",[advanceSource],entitlement.entitlement,"Die Leibrente ist im Voraus zu leisten.",
      period.advance entitlement (duty valid),some period.startingAt⟩,
    ⟨"chosen-period",[typeSource],period.interval,"Der rechtlich bestimmte Zeitraum für die geschuldete Vorausleistung ist begründet.",
      period.determined entitlement (duty valid),some period.startingAt⟩,
    ⟨"full-amount",[survivorSource],period.interval,amount,
      period.fullAmount entitlement (duty valid) life asOf,some period.startingAt⟩
  ],some asOf,[],[]⟩

def package : Package := ⟨"annuity-periods","Vorauszahlung einer Leibrente nach § 760 BGB",[
  row "money-three-months" "Die Geldrente folgt dem rechtlich als drei Monate bestimmten Abschnitt. Nila hat den Beginn erlebt."
    quarter .yes afterStart,
  row "money-too-short" "Der vorgeschlagene Geldrentenabschnitt umfasst nach der rechtlichen Kalenderbestimmung keine drei Monate."
    shortQuarter .yes afterStart,
  row "wood-supply" "Beschaffenheit und Zweck der konkret geschuldeten Brennholzlieferung bestimmen den Vorauslieferungsabschnitt."
    firewood .yes afterStart,
  row "wood-wrong-period" "Der vorgeschlagene Vorauslieferungsabschnitt entspricht den konkret geprüften Anforderungen dieser Brennholzlieferung nicht."
    {firewood with kind := .other "Brennholz" .no} .yes afterStart,
  row "death-before-start" "Nila starb vor dem Beginn des nächsten Zahlungsabschnitts."
    quarter .yes beforeStart,
  row "equal-mark-open" "Tod und Abschnittsbeginn haben im Fall dieselbe Zeitmarke. Die genauere Reihenfolge ist offen."
    quarter .yes sameMark,
  row "no-underlying-claim" "Ein Rechtsgrund für die Leibrente ist ausdrücklich ausgeschlossen."
    quarter .no afterStart
]⟩

end GermanLegalLean.BGB.AnnuityPeriodCases
