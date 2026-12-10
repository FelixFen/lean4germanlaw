import GermanLegalLean.Statutes.HGB.CommercialPerformancePeriod
import GermanLegalLean.Statutes.HGB.CommercialTransactionEffectsCases

namespace GermanLegalLean.HGB.CommercialPerformancePeriod
namespace Examples

open CommercialTransactionEffects.Examples (unilateral)

def spring : Review := ⟨unilateral,.spring,.yes⟩
def autumn : Review := { spring with term := .autumn }
def comparable : Review := { spring with term := .comparableSeason "Erntezeit" }
def eightDays : Review := { spring with term := .numberedDays 8 }
def sevenDays : Review := { spring with term := .numberedDays 7 }
def clearTerms : Review := { spring with interpretationInDoubt := .no }
def clearDayCount : Review := { eightDays with interpretationInDoubt := .no }
def unsettledTerm : Review := { spring with term := .unresolved }

def springUsage : PlaceUsage := ⟨"Berlin",.spring,date("2026-04-15"),date("2026-05-15"),.yes⟩
def autumnUsage : PlaceUsage := ⟨"Berlin",.autumn,date("2026-10-01"),date("2026-10-15"),.yes⟩
def comparableUsage : PlaceUsage :=
  ⟨"Berlin",.comparableSeason "Erntezeit",date("2026-07-01"),date("2026-08-15"),.yes⟩
def foreignUsage : PlaceUsage := { springUsage with place := "Bremen" }
def usageDisputed : PlaceUsage := { springUsage with applicable := .disputed }

set_option maxHeartbeats 600000

theorem spring_autumn_and_comparable_dates_follow_proved_local_usage :
    (spring.localUsageGoverns "Berlin" springUsage).established ∧
    (autumn.localUsageGoverns "Berlin" autumnUsage).established ∧
    (comparable.localUsageGoverns "Berlin" comparableUsage).established ∧
    (spring.seasonalDateFits "Berlin" springUsage (date("2026-05-15"))).established ∧
    (spring.seasonalDateFits "Berlin" springUsage (date("2026-05-16"))).established false := by decide

theorem usage_requires_exact_place_and_an_interpretive_doubt :
    (spring.localUsageGoverns "Berlin" foreignUsage).established false ∧
    (autumn.localUsageGoverns "Berlin" springUsage).established false ∧
    (clearTerms.localUsageGoverns "Berlin" springUsage).established false ∧
    !((spring.localUsageGoverns "Berlin" usageDisputed).established ||
      (spring.localUsageGoverns "Berlin" usageDisputed).established false) := by decide

theorem eight_day_default_is_distinct_from_the_basis_for_computing_the_end :
    eightDays.fullEightDays.established ∧ sevenDays.fullEightDays.established false ∧
    clearDayCount.fullEightDays.established false ∧
    !(unsettledTerm.fullEightDays.established || unsettledTerm.fullEightDays.established false) ∧
    (eightDays.rawLastDay (date("2026-04-28")) .event == some (date("2026-05-06"))) ∧
    (eightDays.rawLastDay (date("2026-04-28")) .dayStart == some (date("2026-05-05"))) := by decide

private def row (id details : String) (r : Review) (u : PlaceUsage := springUsage)
    (candidate := date("2026-04-30")) : BGB.PackageCase :=
  let a := r.transaction.deal.assessment
  ⟨"hgb-commercial-performance-period-" ++ id,details,[
    a.finding seasonSource [seasonSource] "Der bezeichnete Handelsgebrauch entscheidet die saisonale Zeitangabe"
      (r.localUsageGoverns "Berlin" u),
    a.finding "local-period-fit" [seasonSource] "Der geprüfte Tag liegt im Zeitraum des einschlägigen Handelsgebrauchs"
      (r.seasonalDateFits "Berlin" u candidate),
    a.finding eightDaysSource [eightDaysSource] "Die Frist ist als volle acht Tage zu verstehen" r.fullEightDays],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "spring" "Für die vereinbarte Frühjahrsleistung besteht ein einschlägiger Berliner Handelsgebrauch." spring,
  row "autumn" "Der örtliche Handelsgebrauch bestimmt die vereinbarte Herbstleistung." autumn autumnUsage (date("2026-10-06")),
  row "comparable-season" "Die vereinbarte Erntezeit folgt dem örtlichen Handelsgebrauch für diese Bezeichnung." comparable comparableUsage (date("2026-08-15")),
  row "wrong-place" "Der belegte Handelsgebrauch gilt in Bremen und der Leistungsort liegt in Berlin." spring foreignUsage,
  row "wrong-term" "Der vorgelegte Handelsgebrauch betrifft den Frühling und vereinbart war der Herbst." autumn,
  row "outside-window" "Die Frühjahrsleistung liegt einen Tag nach Ende des einschlägigen örtlichen Zeitraums." spring springUsage (date("2026-05-16")),
  row "definite-season" "Der Vertrag legt den Zeitraum eindeutig fest." clearTerms,
  row "disputed-usage" "Die Geltung des behaupteten örtlichen Handelsgebrauchs ist streitig." spring usageDisputed,
  row "eight-days" "Die Parteien haben ohne nähere Konkretisierung eine Frist von acht Tagen vereinbart." eightDays,
  row "seven-days" "Die Parteien haben nur sieben Tage vereinbart." sevenDays,
  row "definite-day-count" "Die Bedeutung der Acht-Tage-Frist ergibt sich eindeutig aus dem Vertrag." clearDayCount,
  row "term-open" "Der Wortlaut der Leistungsfrist ist ungeklärt." unsettledTerm
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-performance-period","Saisonale Leistungszeit und volle acht Tage nach § 359 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialPerformancePeriod
