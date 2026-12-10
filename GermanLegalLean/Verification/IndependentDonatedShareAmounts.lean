import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement

namespace GermanLegalLean.Verification.IndependentDonatedShareAmounts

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


def splitReceipt (transaction : String) (share : Rat) : Position :=
  let original := item transaction known.gift.completed.event (day 2024 4 10)
  let attributed := Attribution.assessedPart original.gift.ref facts.claimant.key.estate share "The certified share of this same whole asset" .yes
  {original with gift.attributed := attributed}

theorem paid_shares_cannot_exceed_the_whole_when_registered_under_three_distinct_ids :
    let records := [splitReceipt "Partial row A7" (mkRat 2 5), splitReceipt "Partial row B7" (mkRat 2 5),
      splitReceipt "Partial row C7" (mkRat 2 5)]
    (records.foldl (fun q p => q + p.gift.share) (0 : Rat)) == mkRat 6 5 &&
    !(ledger records).positiveIncrement.established &&
    (ledger records).balance.isNone &&
    hasDispute (ledger records).base := by decide +kernel

#print axioms paid_shares_cannot_exceed_the_whole_when_registered_under_three_distinct_ids


theorem independently_certified_share_positions_may_exhaust_the_distinct_allocations_exactly :
    let portions := [splitReceipt "Partial row A7" (mkRat 2 5), splitReceipt "Partial row B7" (mkRat 2 5),
      splitReceipt "Partial row C7" (mkRat 1 5)]
    (portions.foldl (fun q p => q + p.gift.share) (0 : Rat)) == 1 &&
    (ledger portions).positiveIncrement.established &&
    ((ledger portions).balance.map (·.creditedGifts)) == some 480 := by decide +kernel

theorem an_unconfirmed_last_portion_does_not_create_a_conflicting_positive_allocation :
    let original := splitReceipt "Partial row C7" (mkRat 2 5)
    let withheld := Attribution.assessedPart original.gift.ref facts.claimant.key.estate (mkRat 2 5)
      "Precisely this still uncertain portion of the asset" .unknown
    let portions := [splitReceipt "Partial row A7" (mkRat 2 5), splitReceipt "Partial row B7" (mkRat 2 5),
      {original with gift.attributed := withheld}]
    !(ledger portions).positiveIncrement.established &&
    !(ledger portions).positiveIncrement.established false &&
    !(hasDispute (ledger portions).base) &&
    (ledger portions).balance.isNone := by decide +kernel

#print axioms independently_certified_share_positions_may_exhaust_the_distinct_allocations_exactly
#print axioms an_unconfirmed_last_portion_does_not_create_a_conflicting_positive_allocation

end GermanLegalLean.Verification.IndependentDonatedShareAmounts
