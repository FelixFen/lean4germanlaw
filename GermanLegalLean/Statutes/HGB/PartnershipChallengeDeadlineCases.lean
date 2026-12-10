import GermanLegalLean.Statutes.HGB.PartnershipChallengeDeadline
import GermanLegalLean.Statutes.HGB.PartnershipChallengeStandingCases

namespace GermanLegalLean.HGB.PartnershipChallengeDeadline
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)

def standing := PartnershipChallengeStanding.Examples.current
def claimant := standing.claimant.holder
def companyId := standing.resolution.company.business.business.id
def resolutionId := standing.resolution.id
def notice : Notice := ⟨resolutionId,claimant,.occurred ⟨date("2026-03-04"),0⟩,.yes⟩
def holidays : BGB.Deadlines.Holidays :=
  [⟨date("2026-06-03"),"Berlin",.no⟩,⟨date("2026-06-04"),"Berlin",.no⟩,
   ⟨date("2026-06-08"),"Berlin",.no⟩,⟨date("2026-07-10"),"Berlin",.no⟩,
   ⟨date("2026-07-20"),"Berlin",.no⟩,⟨date("2026-04-06"),"Berlin",.yes⟩,
   ⟨date("2026-04-07"),"Berlin",.no⟩]
def review : Review :=
  ⟨standing,notice,none,.event,[],.yes,"Berlin",holidays,.occurred ⟨date("2026-06-04"),86399⟩⟩
def onDay (r : Review) (day : BGB.Deadlines.Date) : Review :=
  { r with effectiveFiling := .occurred ⟨day,86399⟩ }
def late : Review := onDay review (date("2026-06-05"))
def strict : Review := { review with countingBasis := .dayStart }
def unresolved : Review := { review with countingBasis := .unknown }
def inBothReadings : Review := onDay unresolved (date("2026-06-03"))
def lateInBothReadings : Review := onDay unresolved (date("2026-06-05"))
def invalidShort : ContractualPeriod := ⟨.days 14,.yes⟩
def minimum : ContractualPeriod := ⟨.months 1,.yes⟩
def longerTerm : ContractualPeriod := ⟨.months 6,.yes⟩
def shortAgreement : Review := { review with agreement := some invalidShort }
def oneMonth : Review := { review with agreement := some minimum }
def sixMonths : Review := { review with agreement := some longerTerm }
def noNotice : Notice := { notice with received := .absent }
def awaitingNotice : Review := { review with notice := noNotice }
def wrongRecipient : Review := { review with notice := { notice with recipient := "Franz Linden" } }
def wrongNotice : Review := { review with notice := { notice with resolutionId := "Beschluss B" } }
def noticeOpen : Review := { review with notice := { notice with received := .unknown } }
def noFiling : Review := { review with effectiveFiling := .absent }
def premature : Review := onDay review (date("2026-02-20"))
def weekendNotice : Notice := { notice with received := .occurred ⟨date("2026-03-06"),1200⟩ }
def weekend : Review := onDay { review with notice := weekendNotice } (date("2026-06-08"))
def afterWeekend : Review := onDay weekend (date("2026-06-09"))
def aprilSixNotice : Notice := { notice with received := .occurred ⟨date("2026-03-06"),1200⟩ }
def statutoryHoliday : Review := onDay { oneMonth with notice := aprilSixNotice } (date("2026-04-07"))
def afterHoliday : Review := onDay statutoryHoliday (date("2026-04-08"))
def noticeMonthEnd : Notice := { notice with received := .occurred ⟨date("2026-03-31"),0⟩ }
def shortMonth : Review := onDay { oneMonth with notice := noticeMonthEnd } (date("2026-04-30"))
def negotiations : Negotiation :=
  ⟨resolutionId,claimant,companyId,.yes,.yes,.occurred ⟨date("2026-05-30"),0⟩,
    .occurred ⟨date("2026-06-10"),0⟩,.known (date("2026-05-30")),.known (date("2026-06-11")),none⟩
def floorCase : Review := onDay { review with negotiations := [negotiations] } (date("2026-07-10"))
def afterFloor : Review := onDay floorCase (date("2026-07-11"))
def wrongNegotiation : Negotiation := { negotiations with partner := "Franz Linden" }
def withWrongNegotiation : Review := { floorCase with negotiations := [wrongNegotiation] }
def refusedAtOnce : Negotiation := { negotiations with mutualNegotiation := .no }
def noNegotiation : Review := { floorCase with negotiations := [refusedAtOnce] }
def unrelatedNegotiation : Negotiation := { negotiations with concernsSubjectOrCircumstances := .no }
def unrelatedTalks : Review := { floorCase with negotiations := [unrelatedNegotiation] }
def ongoingNegotiation : Negotiation :=
  { negotiations with failed := .absent, firstRunningAfter := .unknown, establishedThrough := some (date("2026-07-20")) }
def duringNegotiations : Review :=
  onDay { review with negotiations := [ongoingNegotiation] } (date("2026-07-15"))
def earlyNegotiations : Negotiation :=
  ⟨resolutionId,claimant,companyId,.yes,.yes,.occurred ⟨date("2026-03-20"),0⟩,
    .occurred ⟨date("2026-03-29"),0⟩,.known (date("2026-03-20")),.known (date("2026-03-30")),none⟩
def countOnly : Review :=
  onDay { review with negotiations := [earlyNegotiations] } (date("2026-06-12"))
def overlappingNegotiations : Review :=
  { countOnly with negotiations := [earlyNegotiations,earlyNegotiations] }
def lateNegotiations : Negotiation :=
  { negotiations with beginning := .occurred ⟨date("2026-06-08"),0⟩, firstPausedDay := .known (date("2026-06-08")) }
def negotiationsAfterExpiry : Review := { floorCase with negotiations := [lateNegotiations] }

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem three_calendar_months_and_one_month_contractual_minimum :
    review.timely.established ∧ late.timely.established false ∧
    shortAgreement.shortAgreementInvalid.established ∧ shortAgreement.timely.established ∧
    oneMonth.shortAgreementInvalid.established false ∧ oneMonth.timely.established false ∧
    sixMonths.timely.established ∧ shortMonth.timely.established := by decide

theorem deadline_start_requires_proper_announcement_and_no_assumption_on_counting :
    review.eligibleNotice.established ∧ wrongRecipient.eligibleNotice.established false ∧ wrongNotice.eligibleNotice.established false ∧
    awaitingNotice.eligibleNotice.established false ∧ awaitingNotice.timely.established ∧
    strict.timely.established false ∧ inBothReadings.timely.established ∧ lateInBothReadings.timely.established false ∧
    !(unresolved.timely.established || unresolved.timely.established false) ∧ premature.timely.established false := by decide

theorem settlement_requires_both_relevant_parties_and_matching_subject :
    floorCase.qualifyingNegotiations.established ∧ withWrongNegotiation.qualifyingNegotiations.established false ∧
    noNegotiation.qualifyingNegotiations.established false ∧ unrelatedTalks.qualifyingNegotiations.established false ∧
    withWrongNegotiation.timely.established false ∧ duringNegotiations.timely.established := by decide

def correctCountedEnd (r : Review) : Bool :=
  match r.clock .event with
  | .closed counted _ => compare counted (date("2026-06-15")) == .eq
  | _ => false

theorem suspension_does_not_count_overlap_twice :
    correctCountedEnd countOnly ∧ correctCountedEnd overlappingNegotiations := by decide

def expiredBeforeNegotiations (r : Review) : Bool :=
  match r.clock .event with
  | .closed _ adjusted => compare adjusted (date("2026-06-05")) == .eq
  | _ => false

def correctFloorEnd (r : Review) : Bool :=
  match r.clock .event with
  | .closed _ adjusted => compare adjusted (date("2026-07-11")) == .eq
  | _ => false

theorem one_month_floor_and_no_revival_of_expired_period :
    countOnly.timely.established ∧ countOnly.floorExtendsCountedDeadline.established false ∧
    floorCase.floorExtendsCountedDeadline.established ∧ floorCase.timely.established ∧
    correctFloorEnd floorCase ∧ expiredBeforeNegotiations negotiationsAfterExpiry := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

theorem weekend_and_recognized_holiday_move_last_day :
    weekend.timely.established ∧ afterWeekend.timely.established false ∧
    statutoryHoliday.timely.established ∧ afterHoliday.timely.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.resolution.company.assessment
  ⟨"hgb-partnership-challenge-deadline-" ++ id,details,[
    check.finding deadlineSource [deadlineSource] "Die Klage wurde innerhalb der maßgeblichen Frist wirksam erhoben" r.timely,
    check.finding minimumSource [minimumSource] "Die vereinbarte Frist unterschreitet die gesetzliche Mindestdauer"
      r.shortAgreementInvalid,
    check.finding noticeSource [noticeSource] "Die erforderliche Bekanntgabe hat die Klagefrist ausgelöst" r.eligibleNotice,
    check.finding negotiationsSource [negotiationsSource] "Der Sachverhalt enthält einschlägige Verhandlungen"
      r.qualifyingNegotiations,
    check.finding floorSource [floorSource] "Die Mindestfrist nach dem Scheitern verlängert das rechnerische Fristende"
      r.floorExtendsCountedDeadline],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "last-day" "Bei Nichtmitrechnung des Bekanntgabetags ist die Klage am letzten Tag wirksam erhoben." review,
  row "one-day-late" "Die Klage wird erst am Folgetag des Fristendes wirksam erhoben." late,
  row "notice-day-included" "Bei Mitrechnung des Bekanntgabetags ist dieselbe Klage verspätet." strict,
  row "counting-basis-open" "Die Klage wird am Tag zwischen den beiden rechnerischen Fristenden erhoben." unresolved,
  row "timely-on-both-readings" "Die Klage ist auch bei kürzerer Zählweise rechtzeitig erhoben." inBothReadings,
  row "late-on-both-readings" "Auch die längere Zählweise reicht nicht bis zur Klageerhebung." lateInBothReadings,
  row "invalid-two-week-rule" "Die Zweiwochenfrist im Vertrag unterschreitet das gesetzliche Mindestmaß." shortAgreement,
  row "valid-one-month-rule" "Der Gesellschaftsvertrag verkürzt die Klagefrist wirksam auf einen Monat." oneMonth,
  row "valid-longer-rule" "Eine wirksame Vertragsregelung verlängert die Klagefrist auf sechs Monate." sixMonths,
  row "notice-absent" "Die Klage wird nach der Beschlussfassung vor einer nachweislich noch nicht erfolgten Bekanntgabe erhoben." awaitingNotice,
  row "notice-to-wrong-person" "Die Bekanntgabe richtet sich an einen anderen Gesellschafter." wrongRecipient,
  row "wrong-resolution" "Die Bekanntgabe betrifft einen anderen Beschluss." wrongNotice,
  row "notice-date-open" "Ob eine wirksame Bekanntgabe erfolgt ist, steht noch nicht fest." noticeOpen,
  row "no-filing" "Eine wirksame Klageerhebung fehlt." noFiling,
  row "pre-adoption" "Die bezeichnete Klageerhebung liegt vor der Beschlussfassung." premature,
  row "weekend" "Das reguläre Fristende fällt auf einen Sonnabend. Die Klage wird montags erhoben." weekend,
  row "after-weekend" "Die Klage wird nach dem folgenden Werktag erhoben." afterWeekend,
  row "holiday" "Das Monatsfristende fällt auf Ostermontag. Die Klage wird am folgenden Werktag erhoben." statutoryHoliday,
  row "after-holiday" "Die Klage wird nach dem auf den Feiertag folgenden Werktag erhoben." afterHoliday,
  row "short-calendar-month" "Der letzte Monat enthält keine zum Bekanntgabetag passende Tageszahl." shortMonth,
  row "one-month-floor" "Die Klage wird am letzten Tag der Monatsfrist nach Scheitern der Verhandlungen erhoben." floorCase,
  row "one-day-after-floor" "Die Klage wird am Folgetag der Mindestfrist nach Scheitern der Verhandlungen erhoben." afterFloor,
  row "negotiation-with-another-partner" "Die Verhandlungen betreffen eine andere Person als die klagende Gesellschafterin." withWrongNegotiation,
  row "immediate-refusal" "Die Gesellschaft lehnt Verhandlungen sofort eindeutig ab." noNegotiation,
  row "unrelated-negotiations" "Die Parteien verhandeln über einen anderen Gegenstand ohne Bezug zum Beschluss." unrelatedTalks,
  row "still-negotiating" "Die Klage wird während nachweislich fortdauernder Vergleichsverhandlungen erhoben." duringNegotiations,
  row "counting-extension-only" "Der verbleibende Fristlauf nach dem Scheitern dauert länger als einen Monat." countOnly,
  row "overlap-counted-once" "Dieselbe Hemmungszeit ist in zwei überlappenden Verhandlungsnachweisen enthalten." overlappingNegotiations,
  row "negotiations-after-expiry" "Die Verhandlungen beginnen erst nach Fristablauf." negotiationsAfterExpiry
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-challenge-deadline","Anfechtungsfrist, Bekanntgabe und Verhandlungshemmung nach § 112 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipChallengeDeadline
