import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPeriod
import GermanLegalLean.Statutes.BGB.DistanceWithdrawalPerformance

namespace GermanLegalLean.Verification.IndependentDistanceWithdrawal

namespace Period

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics (Notice)
open GermanLegalLean.BGB.DistanceWithdrawalPeriod
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time

private def on (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (atTime : Moment) : Tick := atTime.tick?.getD 0
private def event (label : String) (atTime : Moment) : Occurrence := ⟨label,tick atTime,.yes⟩
private def dated (label : String) (atTime : Moment) : DatedOccurrence := ⟨event label atTime,atTime,.yes⟩
private def day (day : Day.Ordinal) : Moment := on 2036 3 day
private def closing := on 2036 2 29
private def review := on 2037 4 10
private def buyer := "Alex Studt"
private def trader := "Bergsportring OHG"

private def forContract (id : String) (finance : ConsumerContractScope.FinanceKind := .outside) : Scope :=
  let deal : ConsumerContractScope.Contract :=
    ⟨id,buyer,trader,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩
  let history : ConsumerContractScope.SalesHistory := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨event "Vertrag online zustande gekommen" closing,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩
    precedingApproach := ⟨none,.yes⟩
    trip := ⟨none,.yes⟩
    negotiations := [⟨event "Beratung per E-Mail" (on 2036 2 25),.business,.email,.yes⟩]
    negotiationsExhaustive := .yes
    organisedDistanceSalesOrService := .yes }
  ⟨⟨deal,tick review,event "Verbrauchererklärung" (on 2036 2 27),.yes⟩,history,
    .separatelyAssessed ⟨id,buyer,trader,"§ 312g Abs. 1 BGB",tick review,.yes⟩,.yes,finance,
    dated "Vertrag rechtswirksam geschlossen" closing⟩

private def goods := forContract "Kauf Campingzubehör U91"
private def finance := forContract "Vertrag über Ersparnisverwaltung X74" .investment
private def receipt (label : String) (d : Moment) (side : GoodsReceiptBy := .consumer buyer) : GoodsReceipt :=
  ⟨goods.withdrawal.contract.id,label,dated ("Erhalt von " ++ label) d,side,.yes⟩
private def split : ShipmentFile :=
  ⟨["Zelt","Gestänge"],[receipt "Zelt" (day 3),receipt "Gestänge" (day 7) (.designee "Y. Kraft" .yes .no)],.yes⟩
private def one : ShipmentFile := ⟨["Zelt"],[receipt "Zelt" (day 3)],.yes⟩
private def doc (s : Scope) (label : String) (atTime : Moment) : DocumentHistory :=
  .first ⟨s.withdrawal.contract.id,buyer,.yes,.yes,dated label atTime⟩
private def absent (s : Scope) : DocumentHistory :=
  .absentThrough s.withdrawal.contract.id buyer s.withdrawal.asOf .yes
private def goodsClock : Clock :=
  ⟨goods,.separatelyDeliveredGoods split .yes,
    { withdrawalInformation := doc goods "Zutreffende Belehrung B1" (day 11) },.other,.other,[]⟩
private def financeDocs : Disclosures := {
  financialInformation := doc finance "Unterrichtung zum Finanzprodukt" (day 5)
  financialContractAndTerms := doc finance "Termsheet mit AGB" (day 8)
  financialWithdrawalInformation := doc finance "Widerrufshinweise enthalten" (day 5) }
private def financeClock : Clock := ⟨finance,.residual .yes,financeDocs,.other,.other,[]⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def dispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 26000
set_option maxHeartbeats 50000000

theorem independently_verified_receipts_anchor_first_or_last_shipment_in_each_statutory_category :
    let foreignCarrier := {split with qualifiedReceipts := [receipt "Zelt" (day 3),receipt "Gestänge" (day 7) .carrier]}
    let missing := {split with qualifiedReceipts := [receipt "Zelt" (day 3)]}
    ((SubjectKind.ordinaryGoods one .yes).anchor goods).2.bind Moment.tick? = some (tick (day 3)) ∧
    ((SubjectKind.separatelyDeliveredGoods split .yes).anchor goods).2.bind Moment.tick? = some (tick (day 7)) ∧
    ((SubjectKind.consignmentParts split .yes).anchor goods).2.bind Moment.tick? = some (tick (day 7)) ∧
    ((SubjectKind.periodicGoods split .yes).anchor goods).2.bind Moment.tick? = some (tick (day 3)) ∧
    ((SubjectKind.separatelyDeliveredGoods foreignCarrier .yes).anchor goods).2.isNone ∧
    openGuard ((SubjectKind.separatelyDeliveredGoods missing .yes).anchor goods).1 ∧
    ((SubjectKind.utility .districtHeat .yes).anchor goods).2.bind Moment.tick? = some (tick closing) :=
  by decide +kernel

theorem observed_instruction_gates_regular_start_but_not_the_earlier_reasoned_absolute_bound :
    let noAdvice := {goodsClock with disclosures.withdrawalInformation := absent goods}
    let financialMissing := {financeClock with disclosures.financialWithdrawalInformation := absent finance}
    (goodsClock.ordinaryPeriodStart.2.bind Moment.tick?) = some (tick (day 11)) ∧
    goodsClock.regularLast.2 = some (tick (day 25) + 86399) ∧ noAdvice.ordinaryPeriodStart.2.isNone ∧
    noAdvice.absoluteLast.2 = goodsClock.absoluteLast.2 ∧
    (financeClock.ordinaryPeriodStart.2.bind Moment.tick?) = some (tick (day 8)) ∧
    financeClock.absoluteLast.2 = some (tick (on 2037 3 14) + 86399) ∧
    financialMissing.absoluteLast.2.isNone ∧
    (financialMissing.expiredAbsolutely (tick (on 2037 3 20))).established false :=
  by decide +kernel

theorem incompatible_times_for_one_financial_receipt_keep_the_operational_start_disputed :
    let conflicting := { financeClock with
      disclosures.financialContractAndTerms := doc finance "Unterrichtung zum Finanzprodukt" (day 8) }
    conflicting.ordinaryPeriodStart.2.isNone ∧ openGuard conflicting.ordinaryPeriodStart.1 ∧
    dispute conflicting.ordinaryPeriodStart.1 ∧
    (financeClock.ordinaryPeriodStart.2.bind Moment.tick?) = some (tick (day 8)) :=
  by decide +kernel

theorem late_first_withdrawal_notice_cannot_support_an_expiry_before_it_was_received :
    let late := on 2037 3 24
    let evaluated := on 2037 3 20
    let documents := {financeDocs with
      financialInformation := doc finance "Erst jetzt vollständige Finanzunterrichtung" late
      financialWithdrawalInformation := doc finance "Erst jetzt Widerrufshinweis Nr.16" late }
    let c := {financeClock with disclosures := documents}
    tick evaluated < tick late ∧ !(c.expiredAbsolutely (tick evaluated)).established ∧
    c.absoluteLast.2.isNone :=
  by decide +kernel

theorem earliest_absolute_limit_refutes_expiry_before_all_legally_possible_endings :
    let early := on 2037 2 1
    let horizon := {goodsClock with extinctionPurpose := .unknown}
    horizon.absoluteLast.2.isNone ∧ (horizon.expiredAbsolutely (tick early)).established false :=
  by decide +kernel

#print axioms independently_verified_receipts_anchor_first_or_last_shipment_in_each_statutory_category
#print axioms observed_instruction_gates_regular_start_but_not_the_earlier_reasoned_absolute_bound
#print axioms incompatible_times_for_one_financial_receipt_keep_the_operational_start_disputed
#print axioms late_first_withdrawal_notice_cannot_support_an_expiry_before_it_was_received
#print axioms earliest_absolute_limit_refutes_expiry_before_all_legally_possible_endings

end Period

namespace Performance

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics (Notice)
open GermanLegalLean.BGB.DistanceWithdrawalPeriod (Scope)
open GermanLegalLean.BGB.DistanceWithdrawalPerformance
open GermanLegalLean.BGB.PerformanceBreach (Occurrence Record)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time

private def on (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (atTime : Moment) : Tick := atTime.tick?.getD 0
private def event (label : String) (atTime : Moment) : Occurrence := ⟨label,tick atTime,.yes⟩
private def dated (label : String) (atTime : Moment) : DatedOccurrence := ⟨event label atTime,atTime,.yes⟩
private def day (day : Day.Ordinal) : Moment := on 2036 3 day
private def closing := on 2036 2 29
private def review := on 2037 4 10
private def buyer := "Alex Studt"
private def trader := "Bergsportring OHG"

private def forContract (id : String) (finance : ConsumerContractScope.FinanceKind := .outside) : Scope :=
  let deal : ConsumerContractScope.Contract :=
    ⟨id,buyer,trader,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩
  let history : ConsumerContractScope.SalesHistory := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨event "Vertrag online zustande gekommen" closing,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩
    precedingApproach := ⟨none,.yes⟩
    trip := ⟨none,.yes⟩
    negotiations := [⟨event "Beratung per E-Mail" (on 2036 2 25),.business,.email,.yes⟩]
    negotiationsExhaustive := .yes
    organisedDistanceSalesOrService := .yes }
  ⟨⟨deal,tick review,event "Verbrauchererklärung" (on 2036 2 27),.yes⟩,history,
    .separatelyAssessed ⟨id,buyer,trader,"§ 312g Abs. 1 BGB",tick review,.yes⟩,.yes,finance,
    dated "Vertrag rechtswirksam geschlossen" closing⟩


private def serviceScope := forContract "Buchung Reparatursoftware Schulung K24"
private def financeScope := forContract "Verwaltung Terminguthaben W21" .investment
private def digitalScope := forContract "Nicht körperliches Kursmaterial X45"
private def place : ConsumerContractScope.Contact :=
  ⟨event "Abschluss während des Besuchs beim Verbraucher" closing,.business,
    ⟨"Eigene Wohnung des Kunden",.neither,.business,.no,.no⟩,.yes⟩
private def repairScope : Scope :=
  let s := forContract "Vor-Ort Reparatur R31"
  {s with sales := {s.sales with faceAtConclusion := ⟨some place,.yes⟩,distanceAtConclusion := ⟨none,.yes⟩}}
private def performanceId := "Kennzeichneter Leistungsumfang"
private def selected (value : α) : Record α := ⟨some value,.yes⟩
private def actual (s : Scope) (actor name : String) (atTime : Moment) : PerformanceEvent :=
  ⟨s.withdrawal.contract.id,performanceId,actor,event name atTime,.yes⟩
private def history (s : Scope) : PerformanceHistory :=
  ⟨performanceId,selected (actual s trader "Ausführung begonnen" (day 8)),
    selected (actual s trader "Ausführung beendet" (day 13)),
    selected (actual s buyer "Vollständige Leistung des Kunden" (day 14))⟩
private def persistent : Form.DeclarationFacts :=
  {declarationOnMedium := .yes,personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}
private def decideOn (s : Scope) (name : String) (atTime : Moment) : ConsumerDecision :=
  ⟨s.withdrawal.contract.id,performanceId,buyer,event name atTime,.yes,.unknown,persistent⟩
private def service (s : Scope) : ServiceFile := {
  scope := s
  history := history s
  serviceContract := .yes
  consumerOwesPrice := .yes
  expressAdvanceConsent := selected (decideOn s "Ausdrückliche Zustimmung zum vorfristigen Beginn" (day 4))
  acknowledgementOfLossAtCompletion := selected (decideOn s "Rechtsverlust bei vollständiger Erbringung bestätigt" (day 5)) }
private def paidService := service serviceScope
private def freeService :=
  {paidService with consumerOwesPrice := .no,expressAdvanceConsent := {},acknowledgementOfLossAtCompletion := {}}
private def repair : ServiceFile := { service repairScope with
  consumerRequestedRepairVisit := selected (decideOn repairScope "Ausdrückliche Einladung zur Vor-Ort-Reparatur" (day 3))
  acknowledgementOfLossAtCompletion := ⟨none,.yes⟩ }
private def financial : ServiceFile := { service financeScope with
  expressRequestForFullPerformance := selected (decideOn financeScope "Ausdrücklicher Wunsch zur vollständigen Erfüllung beider Seiten" (day 3))
  exercise := .noExerciseThrough financeScope.withdrawal.contract.id financeScope.withdrawal.asOf .yes }
private def financesWithdrawal (name : String) (d : Moment) : Notice :=
  ⟨financeScope.withdrawal.contract.id,financeScope.withdrawal.originalDeclaration.name,event name d,
    buyer,trader,.yes,.no,none,none⟩
private def verifiedDocument : ExternalDigitalDocument :=
  ⟨digitalScope.withdrawal.contract.id,buyer,trader,event "Rechtmäßige Vertragsbestätigung zur Verfügung gestellt" (day 7),.yes⟩
private def paidDigital : DigitalFile := {
  scope := digitalScope
  history := history digitalScope
  digitalContentWithoutPhysicalMedium := .yes
  consumerOwesPrice := .yes
  expressAdvanceConsent := selected (decideOn digitalScope "Ausdrücklich in Vorabzugang zum Kurs eingewilligt" (day 4))
  acknowledgedLossAtBeginning := selected (decideOn digitalScope "Kenntnis vom Verlust bei Freischaltung bestätigt" (day 5))
  confirmation := .external verifiedDocument }
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 28000
set_option maxHeartbeats 55000000

theorem a_complete_service_and_a_true_advance_consent_are_distinct_requirements :
    let withoutCompletion := {paidService with history.finished := ⟨none,.yes⟩}
    let shared := decideOn serviceScope "Gleiche Zeitmarke wie Dienstleistungsbeginn" (day 8)
    let effectsInSameMark := {paidService with expressAdvanceConsent := selected shared}
    let foreign := { decideOn serviceScope "Fremde Zustimmung" (day 4) with consumer := "C. Künzel" }
    let wrongCustomer := {paidService with expressAdvanceConsent := selected foreign}
    freeService.completeFree.2 = some (tick (day 13)) ∧
    paidService.completePaid.2 = some (tick (day 13)) ∧ withoutCompletion.completePaid.1.established false ∧
    opened effectsInSameMark.completePaid.1 ∧ wrongCustomer.completePaid.1.established false :=
  by decide +kernel

theorem the_requested_repair_has_the_outside_medium_requirement_without_the_general_knowledge_requirement :
    let transient := { decideOn repairScope "Zustimmung ohne dauerhaften Datenträger" (day 4) with
      medium.unchangedReproduction := .no }
    let ambiguousMedium := {repair with expressAdvanceConsent := selected transient}
    repair.completeRequestedRepair.2 = some (tick (day 13)) ∧
    repair.acknowledgedFullCompletionLoss.established false ∧
    repair.outsideConsent.established ∧ ambiguousMedium.completeRequestedRepair.1.established false :=
  by decide +kernel

theorem financial_performance_ends_the_right_only_after_both_sides_have_fully_performed_before_exercise :
    let knownLater := {financial with exercise := .exercised (financesWithdrawal "Späterer Widerruf" (day 17)) .yes}
    let knownEarlier := {financial with exercise := .exercised (financesWithdrawal "Früherer Widerruf" (day 12)) .yes}
    let onePartyOnly := {financial with history.finishedByConsumer := ⟨none,.yes⟩}
    financial.fullyPerformedFinancial.2 = some (tick (day 14)) ∧
    knownLater.fullyPerformedFinancial.2 = some (tick (day 14)) ∧
    knownEarlier.fullyPerformedFinancial.1.established false ∧
    onePartyOnly.fullyPerformedFinancial.1.established false :=
  by decide +kernel

theorem digital_content_uses_the_actual_start_and_separately_verified_knowledge_consent_and_document :
    let free := {paidDigital with consumerOwesPrice := .no,confirmation := .unknown,expressAdvanceConsent := {}}
    let nonDigital := {free with digitalContentWithoutPhysicalMedium := .no}
    let uncertain := {paidDigital with confirmation := .unknown}
    let laterConsent := decideOn digitalScope "Zustimmung erst nach Freischaltung" (day 9)
    let late := {paidDigital with expressAdvanceConsent := selected laterConsent}
    paidDigital.paidStarted.2 = some (tick (day 8)) ∧ free.freeStarted.2 = some (tick (day 8)) ∧
    nonDigital.freeStarted.1.established false ∧ opened uncertain.paidStarted.1 ∧
    late.paidStarted.1.established false :=
  by decide +kernel

theorem positive_exclusion_of_any_start_disputes_completion_while_an_unknown_start_is_independent :
    let contrary := {freeService with history.underway := ⟨none,.yes⟩}
    let unknownStart := {freeService with history.underway := ⟨none,.unknown⟩}
    (contrary.history.started serviceScope freeServiceSource).1.established false ∧
    contrary.completeFree.2.isNone ∧ disputed contrary.completeFree.1 ∧
    unknownStart.completeFree.2 = some (tick (day 13)) :=
  by decide +kernel

theorem separate_meanings_can_share_one_document_at_one_time_but_two_proven_dates_dispute_its_use :
    let consent := decideOn digitalScope "Kombinierte Kundenerklärungen" (day 4)
    let knowledge := decideOn digitalScope "Kombinierte Kundenerklärungen" (day 5)
    let contrary := { paidDigital with
      expressAdvanceConsent := selected consent
      acknowledgedLossAtBeginning := selected knowledge }
    let simultaneous := {knowledge with act.atTime := consent.act.atTime}
    let united := {contrary with acknowledgedLossAtBeginning := selected simultaneous}
    contrary.paidStarted.2.isNone ∧ disputed contrary.paidStarted.1 ∧
    united.paidStarted.2 = some (tick (day 8)) :=
  by decide +kernel

theorem either_financial_completion_sharing_a_different_withdrawal_time_is_disputed :
    let sameIdentity := financesWithdrawal "Vollständige Leistung des Kunden" (day 17)
    let vendorIdentity := financesWithdrawal "Ausführung beendet" (day 17)
    let reuse := {financial with exercise := .exercised sameIdentity .yes}
    let alsoReused := {financial with exercise := .exercised vendorIdentity .yes}
    reuse.fullyPerformedFinancial.2.isNone ∧ disputed reuse.fullyPerformedFinancial.1 ∧
    alsoReused.fullyPerformedFinancial.2.isNone ∧ disputed alsoReused.fullyPerformedFinancial.1 :=
  by decide +kernel

theorem both_possible_orders_of_completion_and_exercise_at_a_shared_tick_are_kept_distinct :
    let sameTick := financesWithdrawal "Ausübung im selben Zeitmarker" (day 14)
    let same := {financial with exercise := .exercised sameTick .yes}
    let completionFirst := {financial with exercise := .exercised sameTick .yes .yes}
    let exerciseFirst := {financial with exercise := .exercised sameTick .yes .no}
    opened same.fullyPerformedFinancial.1 ∧
    completionFirst.fullyPerformedFinancial.2 = some (tick (day 14)) ∧
    exerciseFirst.fullyPerformedFinancial.1.established false :=
  by decide +kernel

#print axioms a_complete_service_and_a_true_advance_consent_are_distinct_requirements
#print axioms the_requested_repair_has_the_outside_medium_requirement_without_the_general_knowledge_requirement
#print axioms financial_performance_ends_the_right_only_after_both_sides_have_fully_performed_before_exercise
#print axioms digital_content_uses_the_actual_start_and_separately_verified_knowledge_consent_and_document
#print axioms positive_exclusion_of_any_start_disputes_completion_while_an_unknown_start_is_independent
#print axioms separate_meanings_can_share_one_document_at_one_time_but_two_proven_dates_dispute_its_use
#print axioms either_financial_completion_sharing_a_different_withdrawal_time_is_disputed
#print axioms both_possible_orders_of_completion_and_exercise_at_a_shared_tick_are_kept_distinct

end Performance

namespace Documentation

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics (Notice)
open GermanLegalLean.BGB.DistanceWithdrawalPeriod (Scope)
open GermanLegalLean.BGB.DistanceWithdrawalPerformance
open GermanLegalLean.BGB.PerformanceBreach (Occurrence Record)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time

private def on (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (atTime : Moment) : Tick := atTime.tick?.getD 0
private def event (label : String) (atTime : Moment) : Occurrence := ⟨label,tick atTime,.yes⟩
private def dated (label : String) (atTime : Moment) : DatedOccurrence := ⟨event label atTime,atTime,.yes⟩
private def day (day : Day.Ordinal) : Moment := on 2036 3 day
private def closing := on 2036 2 29
private def review := on 2037 4 10
private def buyer := "Alex Studt"
private def trader := "Bergsportring OHG"

private def forContract (id : String) (finance : ConsumerContractScope.FinanceKind := .outside) : Scope :=
  let deal : ConsumerContractScope.Contract :=
    ⟨id,buyer,trader,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩
  let history : ConsumerContractScope.SalesHistory := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨event "Vertrag online zustande gekommen" closing,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩
    precedingApproach := ⟨none,.yes⟩
    trip := ⟨none,.yes⟩
    negotiations := [⟨event "Beratung per E-Mail" (on 2036 2 25),.business,.email,.yes⟩]
    negotiationsExhaustive := .yes
    organisedDistanceSalesOrService := .yes }
  ⟨⟨deal,tick review,event "Verbrauchererklärung" (on 2036 2 27),.yes⟩,history,
    .separatelyAssessed ⟨id,buyer,trader,"§ 312g Abs. 1 BGB",tick review,.yes⟩,.yes,finance,
    dated "Vertrag rechtswirksam geschlossen" closing⟩


private def serviceScope := forContract "Buchung Reparatursoftware Schulung K24"
private def financeScope := forContract "Verwaltung Terminguthaben W21" .investment
private def digitalScope := forContract "Nicht körperliches Kursmaterial X45"
private def place : ConsumerContractScope.Contact :=
  ⟨event "Abschluss während des Besuchs beim Verbraucher" closing,.business,
    ⟨"Eigene Wohnung des Kunden",.neither,.business,.no,.no⟩,.yes⟩
private def repairScope : Scope :=
  let s := forContract "Vor-Ort Reparatur R31"
  {s with sales := {s.sales with faceAtConclusion := ⟨some place,.yes⟩,distanceAtConclusion := ⟨none,.yes⟩}}
private def performanceId := "Kennzeichneter Leistungsumfang"
private def selected (value : α) : Record α := ⟨some value,.yes⟩
private def actual (s : Scope) (actor name : String) (atTime : Moment) : PerformanceEvent :=
  ⟨s.withdrawal.contract.id,performanceId,actor,event name atTime,.yes⟩
private def history (s : Scope) : PerformanceHistory :=
  ⟨performanceId,selected (actual s trader "Ausführung begonnen" (day 8)),
    selected (actual s trader "Ausführung beendet" (day 13)),
    selected (actual s buyer "Vollständige Leistung des Kunden" (day 14))⟩
private def persistent : Form.DeclarationFacts :=
  {declarationOnMedium := .yes,personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes}
private def decideOn (s : Scope) (name : String) (atTime : Moment) : ConsumerDecision :=
  ⟨s.withdrawal.contract.id,performanceId,buyer,event name atTime,.yes,.unknown,persistent⟩
private def service (s : Scope) : ServiceFile := {
  scope := s
  history := history s
  serviceContract := .yes
  consumerOwesPrice := .yes
  expressAdvanceConsent := selected (decideOn s "Ausdrückliche Zustimmung zum vorfristigen Beginn" (day 4))
  acknowledgementOfLossAtCompletion := selected (decideOn s "Rechtsverlust bei vollständiger Erbringung bestätigt" (day 5)) }
private def paidService := service serviceScope
private def freeService :=
  {paidService with consumerOwesPrice := .no,expressAdvanceConsent := {},acknowledgementOfLossAtCompletion := {}}
private def repair : ServiceFile := { service repairScope with
  consumerRequestedRepairVisit := selected (decideOn repairScope "Ausdrückliche Einladung zur Vor-Ort-Reparatur" (day 3))
  acknowledgementOfLossAtCompletion := ⟨none,.yes⟩ }
private def financial : ServiceFile := { service financeScope with
  expressRequestForFullPerformance := selected (decideOn financeScope "Ausdrücklicher Wunsch zur vollständigen Erfüllung beider Seiten" (day 3))
  exercise := .noExerciseThrough financeScope.withdrawal.contract.id financeScope.withdrawal.asOf .yes }
private def financesWithdrawal (name : String) (d : Moment) : Notice :=
  ⟨financeScope.withdrawal.contract.id,financeScope.withdrawal.originalDeclaration.name,event name d,
    buyer,trader,.yes,.no,none,none⟩
private def verifiedDocument : ExternalDigitalDocument :=
  ⟨digitalScope.withdrawal.contract.id,buyer,trader,event "Rechtmäßige Vertragsbestätigung zur Verfügung gestellt" (day 7),.yes⟩
private def paidDigital : DigitalFile := {
  scope := digitalScope
  history := history digitalScope
  digitalContentWithoutPhysicalMedium := .yes
  consumerOwesPrice := .yes
  expressAdvanceConsent := selected (decideOn digitalScope "Ausdrücklich in Vorabzugang zum Kurs eingewilligt" (day 4))
  acknowledgedLossAtBeginning := selected (decideOn digitalScope "Kenntnis vom Verlust bei Freischaltung bestätigt" (day 5))
  confirmation := .external verifiedDocument }
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 28000
set_option maxHeartbeats 55000000


private def incompleteConfirmation : ConsumerContractDuties.DeliveredDocument := {
  event := event "Schlichte Vertragsbestätigung ohne Digitalerklärungen" (day 6)
  medium := .other "Herunterladbare PDF" .yes
  reproducesContractContent := .yes
  statesArt246a := .yes
  statesPriorExpressConsent := .no
  statesPriorAcknowledgment := .no
  withinReasonableTime := .yes }

private def conflictingDocumentation : ConsumerContractDuties.Facts := {
  scope := {
    contract := digitalScope.withdrawal.contract
    asOf := digitalScope.withdrawal.asOf
    pricePromised := .yes
    types := ⟨[],.yes⟩
    sales := digitalScope.sales
    financeKind := .outside
    delivery := {goods := .other}
    telecom := {contractedWithOperator := .no,connection := .other}
    notary := {notarised := .no} }
  subject := performanceId
  confirmations := {
    confirmation := selected incompleteConfirmation
    deadlines := {kind := .neither}
    digital := {suppliedDigitalContent327 := .no,noPhysicalMedium := .yes} } }

private def completedConfirmation : ConsumerContractDuties.DeliveredDocument := {
  incompleteConfirmation with
  event := event "Dokument enthält beide zugeordneten Digitalerklärungen" (day 6)
  statesPriorExpressConsent := .yes
  statesPriorAcknowledgment := .yes }

private def consistentDocumentation : ConsumerContractDuties.Facts := {
  conflictingDocumentation with
  confirmations.confirmation := selected completedConfirmation
  confirmations.digital := {
    suppliedDigitalContent327 := .yes
    noPhysicalMedium := .yes
    beforeExpiryConsent := selected ⟨event "Ausdrücklich in Vorabzugang zum Kurs eingewilligt" (day 4),.yes⟩
    lossAcknowledgement := selected ⟨event "Kenntnis vom Verlust bei Freischaltung bestätigt" (day 5),.yes⟩
    implementationStarts := selected (event "Ausführung begonnen" (day 8)) } }

theorem checked_recording_of_the_same_digital_declarations_can_still_discharge_the_documentation_branch :
    let checked := {paidDigital with confirmation := .checked consistentDocumentation}
    consistentDocumentation.distanceConfirmation.established ∧
    (consistentDocumentation.confirmations.digital.applies digitalScope.withdrawal.asOf).established ∧
    checked.paidStarted.2 = some (tick (day 8)) :=
  by decide +kernel

theorem a_positive_generic_confirmation_from_the_opposite_classification_cannot_end_the_digital_right :
    let inconsistent := {paidDigital with confirmation := .checked conflictingDocumentation}
    conflictingDocumentation.distanceConfirmation.established ∧
    (conflictingDocumentation.confirmations.digital.applies digitalScope.withdrawal.asOf).established false ∧
    inconsistent.paidStarted.2.isNone ∧ !(inconsistent.paidStarted.1.established) :=
  by decide +kernel

#print axioms checked_recording_of_the_same_digital_declarations_can_still_discharge_the_documentation_branch
#print axioms a_positive_generic_confirmation_from_the_opposite_classification_cannot_end_the_digital_right

end Documentation

namespace Website

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics (Notice)
open GermanLegalLean.BGB.DistanceWithdrawalPeriod
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open Std.Time

private def on (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (atTime : Moment) : Tick := atTime.tick?.getD 0
private def event (label : String) (atTime : Moment) : Occurrence := ⟨label,tick atTime,.yes⟩
private def dated (label : String) (atTime : Moment) : DatedOccurrence := ⟨event label atTime,atTime,.yes⟩
private def day (day : Day.Ordinal) : Moment := on 2036 3 day
private def closing := on 2036 2 29
private def review := on 2037 4 10
private def buyer := "Alex Studt"
private def trader := "Bergsportring OHG"

private def forContract (id : String) (finance : ConsumerContractScope.FinanceKind := .outside) : Scope :=
  let deal : ConsumerContractScope.Contract :=
    ⟨id,buyer,trader,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩
  let history : ConsumerContractScope.SalesHistory := {
    faceAtConclusion := ⟨none,.yes⟩
    distanceAtConclusion := ⟨some ⟨event "Vertrag online zustande gekommen" closing,.business,.email,.yes⟩,.yes⟩
    consumerOffer := ⟨none,.yes⟩
    precedingApproach := ⟨none,.yes⟩
    trip := ⟨none,.yes⟩
    negotiations := [⟨event "Beratung per E-Mail" (on 2036 2 25),.business,.email,.yes⟩]
    negotiationsExhaustive := .yes
    organisedDistanceSalesOrService := .yes }
  ⟨⟨deal,tick review,event "Verbrauchererklärung" (on 2036 2 27),.yes⟩,history,
    .separatelyAssessed ⟨id,buyer,trader,"§ 312g Abs. 1 BGB",tick review,.yes⟩,.yes,finance,
    dated "Vertrag rechtswirksam geschlossen" closing⟩

private def goods := forContract "Kauf Campingzubehör U91"

private def web : WebsiteOffer :=
  ⟨goods.withdrawal.contract.id,trader,"Schaltfläche für Formular W91",event "Möglichkeit freiwillig angeboten" (day 3),
    .yes,.yes,.otherClear .yes⟩
private def submitted : Occurrence := event "Widerruf Kampierausrüstung 91" (day 9)
private def entered : Occurrence := event "Zugeordneter Eingang des Webformulars" (day 10)
private def letter : Notice :=
  ⟨goods.withdrawal.contract.id,goods.withdrawal.originalDeclaration.name,submitted,buyer,trader,.yes,.no,
    some (.assessed ⟨submitted.name,trader,⟨submitted.atTime,entered.atTime,.yes,.yes⟩,.yes⟩),
    some ⟨submitted.name,buyer,trader,event "Webformular versandt" (day 9)⟩⟩
private def online : WebsiteUse := ⟨web.interfaceId,submitted.name,.yes⟩
private def handed : WebsiteConfirmation :=
  ⟨submitted.name,buyer,trader,event "Bestätigung des Zugangs an den Kunden gesandt" (day 10),
    {declarationOnMedium := .yes,personallyAddressed := .yes,sufficientlyAccessibleRetention := .yes,
      unchangedReproduction := .yes},.yes,.yes⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 40000000

theorem voluntary_website_choice_actual_use_and_timely_durable_ack_are_separate :
    let wrongWay := {online with interfaceId := "Nicht genutzte Website"}
    let wrongDate := {handed with issued := event "Bestätigung vor Zugang versandt" (day 9)}
    let cannotKeep := {handed with durable.sufficientlyAccessibleRetention := .no}
    let notOffered := {web with madeAvailable.established := .no}
    let wrongName := {online with statement := "Andere Widerrufserklärung"}
    let noReceipt := {letter with delivery := none}
    (web.qualifies goods.withdrawal).established ∧
    (online.confirmationOwed web (.direct goods) goods.withdrawal letter).established ∧
    (online.confirmationOwed web (.direct goods) goods.withdrawal noReceipt).established ∧
    (handed.complies online web (.direct goods) goods.withdrawal letter).established ∧
    (wrongWay.confirmationOwed web (.direct goods) goods.withdrawal letter).established false ∧
    (wrongName.confirmationOwed web (.direct goods) goods.withdrawal letter).established false ∧
    (online.confirmationOwed notOffered (.direct goods) goods.withdrawal letter).established false ∧
    (wrongDate.complies online web (.direct goods) goods.withdrawal letter).established false ∧
    (cannotKeep.complies online web (.direct goods) goods.withdrawal letter).established false :=
  by decide +kernel

#print axioms voluntary_website_choice_actual_use_and_timely_durable_ack_are_separate

end Website

end GermanLegalLean.Verification.IndependentDistanceWithdrawal
