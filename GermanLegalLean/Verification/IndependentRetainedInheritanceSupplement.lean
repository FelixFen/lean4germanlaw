import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftSupplement
import GermanLegalLean.Statutes.BGB.CompulsoryShareRetainedInheritanceSupplement

namespace GermanLegalLean.Verification.IndependentRetainedInheritanceSupplement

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
    (valueThen : Nat := 600) (valueNow : Nat := 900) : Position :=
  let ref : GiftRef := ⟨transaction, context.decedent, "Alma", "Identified transferable plot"⟩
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

def retained (q : Rat) : RetainedInheritanceShare :=
  ⟨beneficiary.key, "Valid will W336", "Retained estate share", q, .yes, .yes⟩

def adjustment (q : Rat) (entries : List Position := [known]) :
    CompulsoryShareRetainedInheritanceSupplement.Review :=
  ⟨ledger entries, retained q, ⟨.yes⟩⟩

theorem exactly_half_preserves_full_120_and_only_extra_50_reduces_it_to_70 :
    let exactly := adjustment (mkRat 1 4)
    let higher := adjustment (mkRat 3 10)
    let entirely := adjustment (mkRat 1 2)
    exactly.afterRetainingHalf.established &&
    exactly.remaining == some 120 &&
    higher.excluded.established && higher.excessValue == some 50 && higher.exclusionAmount == some 50 &&
    higher.remaining == some 70 &&
    entirely.excluded.established && entirely.excessValue == some 250 &&
    entirely.exclusionAmount == some 120 && entirely.remaining == some 0 := by decide +kernel

theorem a_fully_retained_share_does_not_supply_an_unestablished_comparable_value :
    let missing := {adjustment (mkRat 3 10) with valueBasis.sameShareValueUsesThisAssessedNetEstate := .unknown}
    !(missing.excluded.established) && !(missing.excluded.established false) &&
    missing.remaining.isNone := by decide +kernel

theorem surplus_value_still_exists_without_a_compulsory_supplement_to_cut :
    let noGifts := adjustment (mkRat 3 10) []
    (noGifts.giftLedger.balance.map (·.increment)) == some 0 &&
    noGifts.excessValue == some 50 &&
    noGifts.remaining == some 0 &&
    noGifts.exclusionAmount == some 0 &&
    noGifts.excluded.established false &&
    !decisiveStatus noGifts.findings
      "2326-the-value-of-the-excess-estate-share-excludes-only-that-amount" &&
    decisiveStatus noGifts.findings "2326-proved-retained-value-above-statutory-half" := by decide +kernel

#print axioms exactly_half_preserves_full_120_and_only_extra_50_reduces_it_to_70
#print axioms a_fully_retained_share_does_not_supply_an_unestablished_comparable_value
#print axioms surplus_value_still_exists_without_a_compulsory_supplement_to_cut

end GermanLegalLean.Verification.IndependentRetainedInheritanceSupplement
