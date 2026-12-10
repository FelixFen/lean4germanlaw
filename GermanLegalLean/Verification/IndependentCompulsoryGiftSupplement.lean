import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement

namespace GermanLegalLean.Verification.IndependentCompulsoryGiftSupplement

open GermanLegalLean.BGB

open Std.Time
open Std.Internal (Rat mkRat)
open AvoidanceGrounds (Moment)
open CompulsoryShareBasics (EligibleClaimant RetainedInheritanceShare estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open GiftAgreementAndForm (GiftRef)
open CompulsoryShareGiftSupplement

set_option maxRecDepth 24000
set_option maxHeartbeats 45000000

def day (year : Year.Offset) (month : Month.Ordinal) (number : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month number, 0⟩

def opened : Moment := day 2026 8 20
def checked : Moment := day 2026 9 2

def context : IntestateSuccession.Context :=
  ⟨"Estate A81", "Independent appraisal and retention", "Nora", "Nora estate",
   opened.tick?.getD 0, checked.tick?.getD 0, .yes, .yes, .no⟩

def beneficiary : EligibleClaimant :=
  ⟨context, living "Juno", .descendant 1 .yes, .no, .no, .no⟩

def facts : EstateAssessment :=
  let asset : ValuedPosition :=
    ⟨estateKey context, "Market-valued estate position", context.fallAt, "EUR",
      1000, .yes, .appraised .yes⟩
  let assessed : EstateInventory :=
    ⟨beneficiary, "EUR", [⟨asset, .otherwiseEstablished .no⟩], [], .yes⟩
  ⟨beneficiary, assessed, .reviewed ⟨beneficiary.key, mkRat 1 2, .yes⟩, opened, checked⟩

def item (transaction event : String) (atGift : Moment) (legalPerformance : Moment := atGift)
    (valueThen : Nat := 600) (valueNow : Nat := 900)
    (asset : String := "Identified transferable plot") : Position :=
  let ref : GiftRef := ⟨transaction, context.decedent, "Alma", asset⟩
  let gift : Gift :=
    ⟨⟨ref, checked, .yes⟩, ⟨ref, .occurred atGift, .yes, .yes, .yes, .no⟩,
     .agreed ⟨ref, .occurred atGift, .yes⟩, .direct .yes, .ordinary .yes,
     ⟨ref, event, .occurred legalPerformance, .yes, .yes⟩, .ordinary .yes⟩
  let basis := "Legally comparable EUR valuations of the same parcel"
  ⟨gift, .nonConsumable .yes, basis,
   some ⟨ref, atGift, "EUR", basis, valueThen, .yes⟩,
   some ⟨ref, opened, "EUR", basis, valueNow, .yes⟩⟩

def known : Position := item "Parcel transfer C7" "Completion record P27" (day 2024 4 10)

def ledger (entries : List Position) : Ledger := ⟨facts, entries, .yes⟩

def decisiveStatus (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.supported)

def hasDispute (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)

theorem two_year_weight_and_lower_valuation_produce_the_increment_between_identical_quotas :
    known.gift.weight facts == some (mkRat 4 5) &&
    known.baseValue facts == some 600 &&
    (item "Later lower" "Falling value" (day 2024 4 10) (day 2024 4 10)
      900 600).baseValue facts == some 600 &&
    ((ledger [known]).balance.map
       (fun value => (value.withoutGifts, value.creditedGifts, value.withGifts, value.increment)))
      == some (250, 480, 370, 120) := by decide +kernel

theorem consumable_gift_needs_only_the_bound_transfer_value_while_other_property_stays_open :
    let noDeathAppraisal := {known with deathValue := none}
    let consumable := {noDeathAppraisal with nature := .consumable .yes}
    consumable.amount facts == some 480 &&
    (noDeathAppraisal.amount facts).isNone &&
    !(ledger [noDeathAppraisal]).positiveIncrement.established &&
    !(ledger [noDeathAppraisal]).positiveIncrement.established false := by decide +kernel

theorem same_calendar_anniversary_still_counts_one_tenth_but_preceding_day_counts_zero :
    let anniversary := item "Anniversary" "Performance A9" (day 2016 8 20)
    let earlier := {item "Previous day" "Performance E8" (day 2016 8 19) with
      deathValue := none, giftValue := none}
    anniversary.gift.weight facts == some (mkRat 1 10) &&
    earlier.gift.weight facts == some 0 &&
    earlier.amount facts == some 0 := by decide +kernel

theorem late_economic_completion_controls_the_scale_and_a_promise_alone_cannot_replace_it :
    let late := item "Old transfer, later complete surrender" "Later surrender D7"
      (day 2013 8 21) (day 2024 4 10)
    let onlyPromise := {late with gift.transfer.effected := .absent}
    late.gift.weight facts == some (mkRat 4 5) &&
    late.amount facts == some 480 &&
    (onlyPromise.amount facts).isNone &&
    !(onlyPromise.gift.formationByOpening facts).established := by decide +kernel

def spousalEarly : Position :=
  item "During relationship" "Documented legal surrender" (day 2013 8 21) (day 2013 9 21)

def marriageFor (p : Position) (dissolved : Moment) : MarriageAccount :=
   ⟨p.gift.ref, "Marriage record D77", context.decedent, "Alma", .yes,
     .occurred dissolved, .yes, .no⟩

theorem earlier_gift_between_spouses_uses_later_dissolution_and_early_divorce_never_backdates_performance :
    let linked := {spousalEarly with gift.clock := .betweenSpouses (marriageFor spousalEarly (day 2023 11 10))}
    let delayed := {spousalEarly with gift.completed.performance := .occurred (day 2024 11 10)}
    let linkedDelayed := {delayed with gift.clock := .betweenSpouses (marriageFor delayed (day 2023 11 10))}
    linked.gift.weight facts == some (mkRat 4 5) &&
    linkedDelayed.gift.weight facts == some (mkRat 9 10) &&
    decisiveStatus (linked.findings facts) "2325-for-a-spousal-gift-use-the-verified-dissolution-boundary" :=
  by decide +kernel

theorem inconsistent_double_time_for_one_event_disputes_the_ledger :
    let second := item "Alternate transfer ID C8" known.gift.completed.event (day 2024 4 11)
    known.gift.completed.event == second.gift.completed.event &&
    known.gift.ref.transaction != second.gift.ref.transaction &&
    (known.gift.completed.performance.when?.bind (·.tick?)) !=
      (second.gift.completed.performance.when?.bind (·.tick?)) &&
    !(ledger [known, second]).positiveIncrement.established &&
    (ledger [known, second]).balance.isNone &&
    hasDispute (ledger [known, second]).base &&
    hasDispute (ledger [known, known]).base := by decide +kernel

theorem proven_pre_gift_dissolution_disputes_that_same_marriage :
    let wrongMarriage := {known with gift.clock := .betweenSpouses (marriageFor known (day 2022 9 1))}
    !(wrongMarriage.gift.clockGuard facts).established &&
    hasDispute (wrongMarriage.gift.clockGuard facts) &&
    !decisiveStatus (wrongMarriage.findings facts)
      "2325-for-a-spousal-gift-use-the-verified-dissolution-boundary" := by decide +kernel

theorem a_shared_tick_does_not_order_the_dissolution_and_gift :
    let pair := {known with gift.clock := .betweenSpouses (marriageFor known (day 2024 4 10))}
    !(pair.gift.clockGuard facts).established &&
    !(pair.gift.clockGuard facts).established false &&
    !hasDispute (pair.gift.clockGuard facts) := by decide +kernel

theorem two_claims_of_full_transfer_of_the_exact_same_property_dispute_the_valuation :
    let second := item "Alias with the same performance" known.gift.completed.event (day 2024 4 10)
    known.gift.ref.subject == second.gift.ref.subject &&
    known.gift.ref.donor == second.gift.ref.donor &&
    known.gift.ref.donee == second.gift.ref.donee &&
    known.gift.completed.event == second.gift.completed.event &&
    known.gift.share == 1 && second.gift.share == 1 &&
    known.gift.ref.transaction != second.gift.ref.transaction &&
    (known.gift.completed.performance.when?.bind (·.tick?)) ==
      (second.gift.completed.performance.when?.bind (·.tick?)) &&
    !(ledger [known, second]).positiveIncrement.established &&
    hasDispute (ledger [known, second]).base &&
    (ledger [known, second]).balance.isNone := by decide +kernel

theorem the_same_dated_delivery_may_still_contain_two_distinct_items :
    let otherAsset := item "Additional separately transferred asset"
      known.gift.completed.event (day 2024 4 10) (asset := "Agricultural apparatus L19")
    (ledger [known, otherAsset]).positiveIncrement.established &&
    ((ledger [known, otherAsset]).balance.map (·.creditedGifts)) == some 960 := by decide +kernel

#print axioms two_year_weight_and_lower_valuation_produce_the_increment_between_identical_quotas
#print axioms consumable_gift_needs_only_the_bound_transfer_value_while_other_property_stays_open
#print axioms same_calendar_anniversary_still_counts_one_tenth_but_preceding_day_counts_zero
#print axioms late_economic_completion_controls_the_scale_and_a_promise_alone_cannot_replace_it
#print axioms earlier_gift_between_spouses_uses_later_dissolution_and_early_divorce_never_backdates_performance
#print axioms inconsistent_double_time_for_one_event_disputes_the_ledger
#print axioms proven_pre_gift_dissolution_disputes_that_same_marriage
#print axioms a_shared_tick_does_not_order_the_dissolution_and_gift
#print axioms two_claims_of_full_transfer_of_the_exact_same_property_dispute_the_valuation

#print axioms the_same_dated_delivery_may_still_contain_two_distinct_items

end GermanLegalLean.Verification.IndependentCompulsoryGiftSupplement
