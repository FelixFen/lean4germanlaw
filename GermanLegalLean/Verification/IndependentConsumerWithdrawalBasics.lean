import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalBasics

namespace GermanLegalLean.Verification.IndependentConsumerWithdrawalBasics

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.ConsumerWithdrawalBasics
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open Std.Time

private def on (day : Day.Ordinal) : Moment := WorkContracts.Examples.day 2039 5 day
private def tick (d : Moment) : Tick := d.tick?.getD 0
private def event (name : String) (day : Day.Ordinal) : Occurrence :=
  ⟨name,tick (on day),.yes⟩

private def buyer := "Mira Freese"
private def seller := "Freiluftgeräte KG"
private def purchase := "Versandkauf R412"
private def origin := event "Bestellvorgang R412" 1
private def closing := on 2
private def review := WorkContracts.Examples.day 2039 6 10
private def contract : ConsumerContractScope.Contract :=
  ⟨purchase,buyer,seller,tick closing,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def context : ConsumerWithdrawalBasics.Context :=
  ⟨contract,tick review,origin,.yes⟩

private def right : RightBasis :=
  .separatelyAssessed ⟨purchase,buyer,seller,"§ 312g Abs. 1 BGB",tick review,.yes⟩
private def ordinary : Deadline :=
  ⟨purchase,.fourteenDays (.conclusion closing .yes) (.ordinaryEnd .yes) .yes⟩

private def signed := event "Widerruf R412" 16
private def letter (act : Occurrence) (readOn : Day.Ordinal) (recipient : String := seller)
    (declaration : String := signed.name) : LeaseNoticeEvidence.Access :=
  .assessed ⟨declaration,recipient,⟨act.atTime,tick (on readOn),.yes,.yes⟩,.yes⟩
private def posted (d : Day.Ordinal) : DeliveryDispatch :=
  ⟨signed.name,buyer,seller,event "Postversand des Widerrufs R412" d⟩
private def notice : Notice :=
  ⟨purchase,origin.name,signed,buyer,seller,.yes,.no,some (letter signed 20),some (posted 16)⟩
private def onTimeCopy : Notice :=
  {notice with delivery := some (letter signed 16),dispatch := none}
private def early : Notice :=
  { notice with
    made := event signed.name 7
    delivery := some (letter (event signed.name 7) 9)
    dispatch := some (posted 8) }

private def goods : PerformanceReceipt :=
  ⟨purchase,"Zeltmodell R412",buyer,seller,event "Zelt vom Händler erhalten" 5,.yes,.yes⟩
private def money : PerformanceReceipt :=
  ⟨purchase,"Kaufpreis R412",seller,buyer,event "Kaufpreis gutgeschrieben" 2,.yes,.no⟩
private def shipBack : GoodsReturn :=
  ⟨purchase,goods.item,buyer,seller,event "Rücksendeauftrag für das Zelt" 30,.yes⟩
private def consumerReturn : ReturnDeadline :=
  ⟨purchase,.consumer,"§ 357 Abs. 1 BGB",.yes,some signed.atTime,some (tick (on 30) + 86399),.yes⟩
private def businessReturn : ReturnDeadline :=
  {consumerReturn with side := .business,recordedStart := some (tick (on 20)),lastInclusive := none}

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000

theorem dispatch_on_the_last_day_and_receipt_later_are_separate_sufficient_elements :
    (ordinary.bound context).2 = some (tick (on 16) + 86399) ∧
    (notice.timelyDispatch context right ordinary).established ∧
    (notice.relief context right ordinary).established ∧
    (notice.withoutReasons context right ordinary).established ∧
    ({notice with gaveReasons := .unknown}.relief context right ordinary).established ∧
    opened ({notice with delivery := none}.relief context right ordinary) ∧
    (onTimeCopy.relief context right ordinary).established :=
  by decide +kernel

theorem only_clear_and_lawfully_addressed_withdrawals_are_effective :
    let ambiguous := {notice with clearlyWithdrawsThisDeclaration := .no}
    let noRight := RightBasis.separatelyAssessed ⟨purchase,buyer,seller,"§ 312g Abs. 1 BGB",tick review,.no⟩
    let transportedLate := {notice with dispatch := some (posted 17)}
    let impossibleRoute := {onTimeCopy with dispatch := some (posted 17)}
    (ambiguous.relief context right ordinary).established false ∧
    (notice.relief context noRight ordinary).established false ∧
    (transportedLate.relief context right ordinary).established false ∧
    opened ({notice with dispatch := none}.relief context right ordinary) ∧
    disputed (impossibleRoute.relief context right ordinary) :=
  by decide +kernel

theorem the_default_event_day_and_special_start_give_different_verified_ends :
    let special : Deadline := ⟨purchase,.fourteenDays (.special (on 5) "§ 356 Abs. 2 BGB" .yes) (.ordinaryEnd .yes) .yes⟩
    let unknownCalendar : Deadline := ⟨purchase,.fourteenDays (.conclusion closing .yes) .unknown .yes⟩
    let correctedDay : Deadline := ⟨purchase,.fourteenDays (.conclusion closing .yes) (.postponed (on 19).day .yes) .yes⟩
    (special.bound context).2 = some (tick (on 19) + 86399) ∧
    (unknownCalendar.bound context).2 = none ∧
    (unknownCalendar.timely context (tick (on 16))).established ∧
    opened (unknownCalendar.timely context (tick (on 17))) ∧
    (correctedDay.bound context).2 = some (tick (on 19) + 86399) :=
  by decide +kernel

theorem each_return_uses_its_own_party_anchor_and_genuinely_received_performance :
    let noGoods := {goods with arrival.established := .no}
    let receiptUnknown := {goods with arrival.established := .unknown}
    let noLegalLimit := {consumerReturn with appliesToThisReturn := .no}
    (goods.returnWithoutUndueDelay context .consumer notice right ordinary).established ∧
    (money.returnWithoutUndueDelay context .business notice right ordinary).established ∧
    (noGoods.returnWithoutUndueDelay context .consumer notice right ordinary).established false ∧
    opened (receiptUnknown.returnWithoutUndueDelay context .consumer notice right ordinary) ∧
    (consumerReturn.starts context notice right ordinary).2 = some signed.atTime ∧
    (businessReturn.starts context notice right ordinary).2 = some (tick (on 20)) ∧
    (noLegalLimit.starts context notice right ordinary).2 = none :=
  by decide +kernel

theorem qualified_dispatch_and_transit_risk_require_the_concrete_returnable_goods :
    let aliasGoods := {goods with arrival.name := shipBack.sent.name}
    let nonGoods := {goods with isGoods := .no}
    let foreignItem := {shipBack with item := "Andere Mietsache"}
    let late := {shipBack with sent.atTime := tick (WorkContracts.Examples.day 2039 6 1)}
    (shipBack.meetsDeadlineByDispatch goods consumerReturn context notice right ordinary).established ∧
    (shipBack.meetsDeadlineByDispatch goods businessReturn context notice right ordinary).established false ∧
    (late.meetsDeadlineByDispatch goods consumerReturn context notice right ordinary).established false ∧
    (foreignItem.meetsDeadlineByDispatch goods consumerReturn context notice right ordinary).established false ∧
    disputed (shipBack.meetsDeadlineByDispatch aliasGoods consumerReturn context notice right ordinary) ∧
    (goods.businessBearsReturnRisk context notice right ordinary).established ∧
    (nonGoods.businessBearsReturnRisk context notice right ordinary).established false :=
  by decide +kernel

theorem unrelated_or_refuted_calendar_route_leaves_the_actual_deadline_open :
    let foreign := {ordinary with contract := "Fremder Verbraucherkauf"}
    let alternativeUnknown : Deadline :=
      ⟨purchase,.fourteenDays (.conclusion closing .no) (.ordinaryEnd .yes) .yes⟩
    (early.relief context right ordinary).established ∧
    opened (early.relief context right foreign) ∧
    opened (early.relief context right alternativeUnknown) :=
  by decide +kernel

theorem a_legally_asserted_postponement_before_the_regular_end_is_reported_as_disputed :
    let impossible : Deadline :=
      ⟨purchase,.fourteenDays (.conclusion closing .yes) (.postponed (on 10).day .yes) .yes⟩
    let contradicted := early.relief context right impossible
    (early.relief context right ordinary).established ∧
    opened contradicted ∧ disputed contradicted :=
  by decide +kernel

theorem uncertain_postponement_does_not_erase_timeliness_inside_the_safe_ordinary_end :
    let unknownShift : Deadline := ⟨purchase,.fourteenDays (.conclusion closing .yes) (.postponed (on 19).day .unknown) .yes⟩
    let unknownEnd : Deadline := ⟨purchase,.fourteenDays (.conclusion closing .yes) .unknown .yes⟩
    (early.relief context right unknownEnd).established ∧
    (early.relief context right unknownShift).established ∧
    opened (unknownShift.timely context (tick (on 17))) :=
  by decide +kernel

theorem a_foreign_receipt_stamp_is_excluded_from_the_comparison_of_making_times :
    let wrong := {notice with delivery := some (letter origin 6 "Andere Firma" "Fremde Erklärung")}
    (wrong.received context).2 = none ∧
    (wrong.timelyDispatch context right ordinary).established ∧
    opened ((wrong.received context).1) ∧
    !(disputed ((wrong.received context).1)) ∧
    opened (wrong.relief context right ordinary) ∧
    !(disputed (wrong.relief context right ordinary)) :=
  by decide +kernel

theorem differently_dated_shared_occurrence_identifiers_dispute_only_the_dependent_return_consequences :
    let impossible := {goods with arrival.name := notice.made.name}
    (notice.relief context right ordinary).established ∧
    disputed (impossible.returnWithoutUndueDelay context .consumer notice right ordinary) ∧
    disputed (impossible.businessBearsReturnRisk context notice right ordinary) ∧
    disputed (shipBack.meetsDeadlineByDispatch impossible consumerReturn context notice right ordinary) :=
  by decide +kernel

#print axioms dispatch_on_the_last_day_and_receipt_later_are_separate_sufficient_elements
#print axioms only_clear_and_lawfully_addressed_withdrawals_are_effective
#print axioms the_default_event_day_and_special_start_give_different_verified_ends
#print axioms each_return_uses_its_own_party_anchor_and_genuinely_received_performance
#print axioms qualified_dispatch_and_transit_risk_require_the_concrete_returnable_goods
#print axioms unrelated_or_refuted_calendar_route_leaves_the_actual_deadline_open
#print axioms a_legally_asserted_postponement_before_the_regular_end_is_reported_as_disputed
#print axioms uncertain_postponement_does_not_erase_timeliness_inside_the_safe_ordinary_end
#print axioms a_foreign_receipt_stamp_is_excluded_from_the_comparison_of_making_times
#print axioms differently_dated_shared_occurrence_identifiers_dispute_only_the_dependent_return_consequences

end GermanLegalLean.Verification.IndependentConsumerWithdrawalBasics
