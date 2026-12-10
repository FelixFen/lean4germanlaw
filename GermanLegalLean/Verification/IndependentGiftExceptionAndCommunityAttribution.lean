import GermanLegalLean.Statutes.BGB.CompulsoryShareGiftException
import GermanLegalLean.Statutes.BGB.CompulsoryShareCommunityGiftAttribution

namespace GermanLegalLean.Verification.IndependentGiftExceptionAndCommunityAttribution

open GermanLegalLean.BGB

open Std.Time
open Std.Internal (Rat mkRat)
open AvoidanceGrounds (Moment)
open CompulsoryShareBasics (EligibleClaimant estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open GiftAgreementAndForm (GiftRef)
open CompulsoryShareGiftSupplement (EstateAssessment Gift Ledger Position)

set_option maxRecDepth 26000
set_option maxHeartbeats 60000000

def day (year : Year.Offset) (month : Month.Ordinal) (number : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month number, 0⟩

def opened : Moment := day 2026 9 5
def checked : Moment := day 2026 10 6
def received : Moment := day 2026 3 20

def context : IntestateSuccession.Context :=
  ⟨"Estate J521", "Independent statutory gift exceptions", "Tekla", "Tekla estate",
   opened.tick?.getD 0, checked.tick?.getD 0, .yes, .yes, .no⟩

def beneficiary : EligibleClaimant :=
  ⟨context, living "Emil", .descendant 1 .yes, .no, .no, .no⟩

def facts : EstateAssessment :=
  let asset : ValuedPosition :=
    ⟨estateKey context, "Confirmed net estate items", context.fallAt, "EUR",
      1000, .yes, .appraised .yes⟩
  let assessed : EstateInventory :=
    ⟨beneficiary, "EUR", [⟨asset, .otherwiseEstablished .no⟩], [], .yes⟩
  ⟨beneficiary, assessed, .reviewed ⟨beneficiary.key, mkRat 1 2, .yes⟩, opened, checked⟩

def item (transaction event recipient subject : String) (expense : Nat := 600) : Position :=
  let ref : GiftRef := ⟨transaction, context.decedent, recipient, subject⟩
  let gift : Gift :=
    ⟨⟨ref, checked, .yes⟩, ⟨ref, .occurred received, .yes, .yes, .yes, .no⟩,
     .agreed ⟨ref, .occurred received, .yes⟩, .direct .yes, .unknown,
     ⟨ref, event, .occurred received, .yes, .yes⟩, .ordinary .yes⟩
  let basis := "Common exact appraisal in EUR for the same identified gift"
  ⟨gift, .nonConsumable .yes, basis,
   some ⟨ref, received, "EUR", basis, expense, .yes⟩,
   some ⟨ref, opened, "EUR", basis, expense, .yes⟩⟩

def deed : Position := item "Gift D418" "Recorded transfer K5" "Mara" "Particular parcel P15"

def award (p : Position := deed) (moral : Evidence := .yes) (decency : Evidence := .no) :
    CompulsoryShareGiftException.Review :=
  ⟨facts, p, ⟨p.gift.ref, "Whole identified transfer D418", .yes, moral, decency⟩⟩

def ledger (positions : List Position) : Ledger := ⟨facts, positions, .yes⟩

def unsettled (g : Guard) : Bool := !g.established && !g.established false

def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def decisive (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.supported)

theorem actual_moral_or_decency_gift_is_excluded_only_for_the_listed_supplementary_consequences :
    (award.excludes .giftSupplement).established &&
    (award.excludes .retainedEstateSupplement).established &&
    (award.excludes .ownGiftCredit).established &&
    (award.excludes .supplementRefusal).established &&
    ((award deed .no .yes).excludes .doneeRecovery).established &&
    (award.excludes .ordinaryCompulsoryShare).established false &&
    (award.excludes .other).established false &&
    (ledger [award.updated]).balance.map (·.increment) == some 0 :=
  by decide +kernel

theorem independent_unknown_exception_and_absent_actual_performance_are_distinct :
    let unknownReason := award deed .no .unknown
    let ordinary := award deed .no .no
    let unrelated := {award with assessment.gift.transaction := "Different transaction"}
    let promised := award {deed with gift.transfer.effected := .absent}
    unsettled (unknownReason.excludes .giftSupplement) &&
    unknownReason.updated.amount facts == none &&
    (ordinary.excludes .giftSupplement).established false &&
    ordinary.updated.amount facts == some 600 &&
    !(unrelated.excludes .giftSupplement).established &&
    !(promised.excludes .giftSupplement).established := by decide +kernel

theorem a_missing_new_assessment_preserves_the_already_verified_moral_exception :
    let earlier := {deed with gift.exception := .moralDuty .yes}
    let noNewInformation := award earlier .unknown .unknown
    earlier.amount facts == some 0 &&
    (noNewInformation.excludes .giftSupplement).established &&
    noNewInformation.updated.amount facts == some 0 := by decide +kernel

theorem an_explicit_prior_rejection_of_the_exact_moral_reason_makes_the_new_assessment_disputed :
    let earlier := {deed with gift.exception := .moralDuty .no}
    let contradicted := award earlier
    disputed contradicted.evidenceAgrees &&
    disputed (contradicted.excludes .giftSupplement) &&
    !decisive (contradicted.findings .giftSupplement) "2330-gift-for-a-concrete-moral-duty-is-excluded" :=
  by decide +kernel

theorem a_confirmed_alternative_preserves_the_effect_and_reports_the_other_grounds_dispute :
    let earlier := {deed with gift.exception := .moralDuty .yes}
    let contradictoryMoralButDecencyIsPositive := award earlier .no .yes
    disputed contradictoryMoralButDecencyIsPositive.evidenceAgrees &&
    disputed contradictoryMoralButDecencyIsPositive.moral &&
    (contradictoryMoralButDecencyIsPositive.excludes .doneeRecovery).established &&
    decisive (contradictoryMoralButDecencyIsPositive.findings .doneeRecovery)
      "2330-gift-for-an-identified-consideration-of-decency-is-excluded" := by decide +kernel

theorem an_explicitly_negated_ordinary_gift_does_not_reenter_the_account :
    let earlier := {deed with gift.exception := .ordinary .no}
    let contradicted := award earlier .no .no
    earlier.amount facts == some 0 &&
    disputed contradicted.evidenceAgrees &&
    disputed (contradicted.excludes .giftSupplement) &&
    (contradicted.updated.amount facts).isNone := by decide +kernel

theorem a_confirmed_exception_remains_known_while_the_separate_share_calculation_stays_open :
    let unallocated := {deed with gift.attributed := .unknown}
    let morallyEstablished := award unallocated .yes .no
    (unallocated.gift.formationByOpening facts).established &&
    unsettled (unallocated.gift.attribution facts) &&
    (morallyEstablished.excludes .giftSupplement).established &&
    (morallyEstablished.updated.amount facts).isNone :=
  by decide +kernel

def first : String := "Tekla"
def second : String := "Liv"

def community (p : Position := deed) : CompulsoryShareCommunityGiftAttribution.Review :=
  ⟨facts, {p with gift.attributed := .unknown},
   ⟨p.gift.ref, first, second, "Precisely identified community property account G75",
     .communityOfProperty .yes, .yes⟩, .noException .yes, .noException .yes, .noException .yes⟩

def supplement (r : CompulsoryShareCommunityGiftAttribution.Review) : Option Rat := do
  let attributed ← r.forDecedent
  let positions := match attributed with
    | .goesIntoTheSupplement p => [p]
    | .attributableToOtherSpouse => []
  let outcome ← (ledger positions).balance
  pure outcome.increment

theorem half_one_and_zero_of_the_same_property_transfer_reach_the_real_2325_calculation :
    let ordinary := community {deed with gift.exception := .ordinary .yes}
    let descendant := {ordinary with onlyParentSpouse := .exclusively first .yes}
    let ancestor := {ordinary with onlyDescendantSpouse := .exclusively first .yes}
    let reimbursed := {ordinary with reimbursingSpouse := .exclusively second .yes}
    ordinary.distribution first == some (mkRat 1 2) &&
    ordinary.distribution second == some (mkRat 1 2) &&
    descendant.distribution first == some 1 && ancestor.distribution first == some 1 &&
    reimbursed.distribution first == some 0 && reimbursed.distribution second == some 1 &&
    supplement ordinary == some 75 && supplement descendant == some 150 &&
    supplement ancestor == some 150 && supplement reimbursed == some 0 := by decide +kernel

theorem opposing_attribution_has_no_computed_share_and_two_consistent_grounds_can_coexist :
    let ordinary := community {deed with gift.exception := .ordinary .yes}
    let consistent := {ordinary with
      onlyParentSpouse := .exclusively first .yes,
      reimbursingSpouse := .exclusively first .yes}
    let opposed := {consistent with reimbursingSpouse := .exclusively second .yes}
    let unspecified := {ordinary with onlyParentSpouse := .unsettled}
    consistent.distribution first == some 1 &&
    supplement consistent == some 150 &&
    opposed.opposingAttributions.established &&
    opposed.forDecedent.isNone && (supplement opposed).isNone &&
    unspecified.forDecedent.isNone := by decide +kernel

theorem continued_and_different_property_and_missing_attribution_take_separate_routes :
    let standard := community {deed with gift.exception := .ordinary .yes}
    let continued := {standard with scope.origin := .continuedCommunityOfProperty "Previous documented G75" .yes}
    let foreign := {standard with scope.origin := .differentProperty}
    let misbound := {standard with scope.gift.transaction := "Different transfer"}
    continued.distribution first == some (mkRat 1 2) &&
    supplement continued == some 75 &&
    foreign.base.established false && foreign.forDecedent.isNone &&
    misbound.base.established false && misbound.forDecedent.isNone := by decide +kernel

theorem a_prior_denial_or_dispute_of_the_same_numerical_share_blocks_the_valuation :
    let standard := community {deed with gift.exception := .ordinary .yes}
    let denied := {standard with
      position.gift.attributed := .assessedPart deed.gift.ref beneficiary.key.estate
        (mkRat 1 2) "Same § 2331 attribution to Tekla" .no}
    let contested := {standard with
      position.gift.attributed := .assessedPart deed.gift.ref beneficiary.key.estate
        (mkRat 1 2) "Same § 2331 attribution to Tekla" .disputed}
    disputed (denied.matchesRecordedShare (mkRat 1 2)) &&
    disputed (contested.matchesRecordedShare (mkRat 1 2)) &&
    (supplement denied).isNone && (supplement contested).isNone :=
  by decide +kernel

theorem a_spouse_is_never_their_own_sole_descendant_or_ancestor :
    let givenToSpouse := item "Gift to Liv" "Recorded K77" second "Community property C31"
    let standard := community {givenToSpouse with gift.exception := .ordinary .yes}
    let ownDescendant := {standard with onlyParentSpouse := .exclusively second .yes}
    let ownAncestor := {standard with onlyDescendantSpouse := .exclusively second .yes}
    disputed (ownDescendant.descent second) &&
    disputed (ownAncestor.ancestry second) &&
    (ownDescendant.distribution second).isNone &&
    (ownAncestor.distribution second).isNone &&
    (supplement ownDescendant).isNone && (supplement ownAncestor).isNone :=
  by decide +kernel


theorem a_reimbursing_spouse_can_still_be_the_gift_recipient_in_the_exact_case :
    let p := item "Gift to Liv" "Recorded K77" second "Community property C31"
    let given := community {p with gift.exception := .ordinary .yes}
    let reimbursing := {given with reimbursingSpouse := .exclusively second .yes}
    (reimbursing.reimbursement second).established &&
    reimbursing.distribution second == some 1 && supplement reimbursing == some 0 := by decide +kernel

theorem an_unrelated_new_assessment_does_not_mutate_the_bound_prior_gift_status :
    let earlier := {deed with gift.exception := .moralDuty .yes}
    let unrelated := {award earlier .no .no with assessment.gift.transaction := "A different gift"}
    unrelated.updated.amount facts == some 0 &&
    !(unrelated.decency).established := by decide +kernel

#print axioms actual_moral_or_decency_gift_is_excluded_only_for_the_listed_supplementary_consequences
#print axioms independent_unknown_exception_and_absent_actual_performance_are_distinct
#print axioms a_missing_new_assessment_preserves_the_already_verified_moral_exception
#print axioms an_explicit_prior_rejection_of_the_exact_moral_reason_makes_the_new_assessment_disputed
#print axioms a_confirmed_alternative_preserves_the_effect_and_reports_the_other_grounds_dispute
#print axioms an_explicitly_negated_ordinary_gift_does_not_reenter_the_account
#print axioms a_confirmed_exception_remains_known_while_the_separate_share_calculation_stays_open
#print axioms half_one_and_zero_of_the_same_property_transfer_reach_the_real_2325_calculation
#print axioms opposing_attribution_has_no_computed_share_and_two_consistent_grounds_can_coexist
#print axioms continued_and_different_property_and_missing_attribution_take_separate_routes
#print axioms a_prior_denial_or_dispute_of_the_same_numerical_share_blocks_the_valuation
#print axioms a_spouse_is_never_their_own_sole_descendant_or_ancestor


#print axioms a_reimbursing_spouse_can_still_be_the_gift_recipient_in_the_exact_case
#print axioms an_unrelated_new_assessment_does_not_mutate_the_bound_prior_gift_status

end GermanLegalLean.Verification.IndependentGiftExceptionAndCommunityAttribution
