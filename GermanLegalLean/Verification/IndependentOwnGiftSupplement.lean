import GermanLegalLean.Statutes.BGB.CompulsoryShareOwnGiftSupplement

namespace GermanLegalLean.Verification.IndependentOwnGiftSupplement

open GermanLegalLean.BGB

open Std.Time
open Std.Internal (Rat mkRat)
open AvoidanceGrounds (Moment)
open CompulsoryShareBasics (EligibleClaimant estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open GiftAgreementAndForm (GiftRef)
open CompulsoryShareGiftSupplement (EstateAssessment Gift Ledger Position)
open CompulsoryShareOwnGiftSupplement

set_option maxRecDepth 27000
set_option maxHeartbeats 57000000

def day (year : Year.Offset) (month : Month.Ordinal) (number : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month number, 0⟩

def opened : Moment := day 2026 8 20
def checked : Moment := day 2026 9 2

def context : IntestateSuccession.Context :=
  ⟨"Estate E82", "Independent comparison of own gifts", "Nora", "Nora estate",
   opened.tick?.getD 0, checked.tick?.getD 0, .yes, .yes, .no⟩

def beneficiary : EligibleClaimant :=
  ⟨context, living "Juno", .descendant 1 .yes, .no, .no, .no⟩

def facts (forPerson : EligibleClaimant := beneficiary) : EstateAssessment :=
  let asset : ValuedPosition :=
    ⟨estateKey context, "Market-valued estate position", context.fallAt, "EUR",
      1000, .yes, .appraised .yes⟩
  let assessed : EstateInventory :=
    ⟨forPerson, "EUR", [⟨asset, .otherwiseEstablished .no⟩], [], .yes⟩
  ⟨forPerson, assessed, .reviewed ⟨forPerson.key, mkRat 1 2, .yes⟩, opened, checked⟩

def item (transaction event recipient subject : String) (atGift : Moment) (value : Nat) : Position :=
  let ref : GiftRef := ⟨transaction, context.decedent, recipient, subject⟩
  let gift : Gift :=
    ⟨⟨ref, checked, .yes⟩, ⟨ref, .occurred atGift, .yes, .yes, .yes, .no⟩,
     .agreed ⟨ref, .occurred atGift, .yes⟩, .direct .yes, .ordinary .yes,
     ⟨ref, event, .occurred atGift, .yes, .yes⟩, .ordinary .yes⟩
  let basis := "Comparable valuations of the same item, in EUR"
  ⟨gift, .nonConsumable .yes, basis,
   some ⟨ref, atGift, "EUR", basis, value, .yes⟩,
   some ⟨ref, opened, "EUR", basis, value, .yes⟩⟩

def other : Position :=
  item "Other transfer U6" "Completion record P27" "Alma" "Workshop" (day 2024 4 10) 600

def ownOrdinaryPosition : Position :=
  item "Own gift K7" "Own completion K9" beneficiary.beneficiary.id "Bench" (day 2026 2 8) 40

def ownOrdinary : OwnGift := ⟨ownOrdinaryPosition, .direct, .againstSupplement .yes⟩

def ledger (a : EstateAssessment := facts) : Ledger := ⟨a, [other], .yes⟩

def review (own : List OwnGift) : Review := ⟨ledger, own, .yes⟩

def decisive (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.supported)

def disputed (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)

theorem own_grant_of_40_is_added_once_then_deducted_only_from_the_supplement :
    let plain := review [ownOrdinary]
    plain.checked.established &&
    (plain.amounts.map fun v => (v.giftValueAdded, v.ordinaryBeforeOffsets,
      v.supplementaryBeforeOffsets, v.appliedOnlyToSupplement, v.appliedToTotal, v.combinedRemaining))
       == some (40, 250, 130, 40, 0, 340) := by decide +kernel

theorem established_addition_is_preserved_when_the_proper_offset_remains_open :
    let unknownOffset := {ownOrdinary with offset := .unknown}
    unknownOffset.addition facts == some 40 &&
    decisive (unknownOffset.findings facts) "2327-own-gift-added-to-the-same-valuation-base-as-gifts-to-others" &&
    (review [unknownOffset]).amounts.isNone &&
    !(review [unknownOffset]).checked.established false := by decide +kernel

def jointPosition : Position :=
  item "Gift with imposed credit J94" "Delivery to Juno A18" beneficiary.beneficiary.id
    "Workshop equipment" (day 2026 2 8) 200

def credit (amount : Nat := 200) : CompulsoryShareCredit.Review :=
  let ref := jointPosition.gift.ref
  let t := (day 2026 2 8).tick?.getD 0
  let directionTime := (day 2026 2 7).tick?.getD 0
  let received : PerformanceBreach.Occurrence := ⟨jointPosition.gift.completed.event, t, .yes⟩
  let transfer : CompulsoryShareCredit.Transfer :=
    ⟨beneficiary.key.estate, ref.transaction, "Instrument E19", ref.donor, ref.donee,
     ref.subject, received, ⟨"Credit directed H5", directionTime, .yes⟩, .yes,
     .compulsoryShare .yes, .yes⟩
  ⟨beneficiary, transfer, ⟨beneficiary.key.estate, ref.transaction, ref.subject,
    received.name, t, amount, "EUR", .yes⟩, none, .yes⟩

def joint : OwnGift := ⟨jointPosition, .direct, .againstBoth credit⟩

theorem a_linked_2315_value_applies_against_the_combined_claim_and_a_foreign_record_does_not :
    let wrong := {joint with offset := .againstBoth {credit with transfer.firstRecipient := "Ivo"}}
    let differentValuation := {joint with offset := .againstBoth (credit 220)}
    (review [joint]).checked.established &&
    ((review [joint]).amounts.map fun v => (v.giftValueAdded, v.ordinaryBeforeOffsets,
      v.supplementaryBeforeOffsets, v.appliedToTotal, v.combinedRemaining))
       == some (200, 300, 120, 200, 220) &&
    (review [wrong]).amounts.isNone &&
    !((review [differentValuation]).checked.established false) &&
    (review [differentValuation]).amounts.isNone := by decide +kernel

theorem proved_moral_duty_excludes_the_individual_statutory_addition_and_offset_reports :
    let exempt := {ownOrdinary with position.gift.exception := .moralDuty .yes}
    exempt.addition facts == some 0 &&
    !decisive (exempt.findings facts) "2327-own-gift-added-to-the-same-valuation-base-as-gifts-to-others" &&
    !decisive (exempt.findings facts) "2327-own-gift-offset-ordinarily-limited-to-the-supplement" &&
    ((review [exempt]).amounts.map (·.combinedRemaining)) == some 370 := by decide +kernel

theorem two_distinct_positive_times_for_identical_delivery_dispute_both_ledgers_together :
    let alias := {ownOrdinary with position.gift.completed.event := other.gift.completed.event}
    let table := review [alias]
    alias.position.gift.completed.event == other.gift.completed.event &&
    alias.position.gift.ref.transaction != other.gift.ref.transaction &&
    (alias.position.gift.completed.performance.when?.bind (·.tick?)) !=
      (other.gift.completed.performance.when?.bind (·.tick?)) &&
    !table.checked.established && disputed table.checked &&
    table.amounts.isNone := by decide +kernel

def original : String := "Xena"

def successor : EligibleClaimant := {beneficiary with relation := .descendant 2 .yes}

def family : IntestateSuccession.Facts :=
  ⟨context, {
      people := [successor.beneficiary, living "Ben", ⟨original, {atFall := .predeceased}⟩],
      legalRelationshipsReviewed := .yes,
      descendants := ⟨[.line original .yes .yes [.line successor.beneficiary.id .yes .yes []],
          .line "Ben" .yes .yes []], .yes⟩,
      parents := {noEligibleSecondOrder := .yes}
    }, none, .yes, [], []⟩

def earlierPosition : Position :=
  item "Earlier transfer to Xena" "Completed grant to Xena" original "Painting"
    (day 2026 1 3) 40

def change : CompulsoryShareCredit.Substitution :=
  ⟨successor.key, earlierPosition.gift.ref.transaction, original, successor.beneficiary.id,
   ⟨"Xena's death", (day 2026 3 5).tick?.getD 0, .yes⟩, .predeceased, family, .yes, .yes, .yes⟩

def successorGift (proof : CompulsoryShareCredit.Substitution) : OwnGift :=
  ⟨earlierPosition, .replacing proof, .againstSupplement .yes⟩

theorem replacement_applies_only_to_the_proved_stem_after_the_original_grant :
    let claimed := successorGift change
    let wrongStem := successorGift {change with originalDescendant := "Ben"}
    let wrongfulDate := successorGift {change with vacancy.atTime := (day 2025 3 5).tick?.getD 0}
    (claimed.appliesToRecipient (facts successor)).established &&
    (Review.amounts ⟨ledger (facts successor), [claimed], .yes⟩).map (·.combinedRemaining) == some 340 &&
    ((wrongStem.appliesToRecipient (facts successor)).established false) &&
    disputed (wrongfulDate.appliesToRecipient (facts successor)) := by decide +kernel

theorem coinciding_identifiers_for_gift_delivery_and_predecessor_death_with_distinct_times_are_disputed :
    let aliased := {change with vacancy.name := earlierPosition.gift.completed.event}
    let adopted := successorGift aliased
    !(adopted.appliesToRecipient (facts successor)).established &&
    disputed (adopted.appliesToRecipient (facts successor)) &&
    (adopted.addition (facts successor)).isNone := by decide +kernel

#print axioms own_grant_of_40_is_added_once_then_deducted_only_from_the_supplement
#print axioms established_addition_is_preserved_when_the_proper_offset_remains_open
#print axioms a_linked_2315_value_applies_against_the_combined_claim_and_a_foreign_record_does_not
#print axioms proved_moral_duty_excludes_the_individual_statutory_addition_and_offset_reports
#print axioms two_distinct_positive_times_for_identical_delivery_dispute_both_ledgers_together
#print axioms replacement_applies_only_to_the_proved_stem_after_the_original_grant
#print axioms coinciding_identifiers_for_gift_delivery_and_predecessor_death_with_distinct_times_are_disputed

end GermanLegalLean.Verification.IndependentOwnGiftSupplement
