import GermanLegalLean.Statutes.BGB.CompulsoryShareDoneeRecovery

namespace GermanLegalLean.Verification.IndependentSupplementDefenseAndRecovery

open GermanLegalLean.BGB

open Std.Time
open Std.Internal (Rat mkRat)
open AvoidanceGrounds (Moment)
open CompulsoryShareBasics (EligibleClaimant LiableHeir estateKey)
open CompulsoryShareBasics.Examples (living)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open GiftAgreementAndForm (GiftRef)
open CompulsoryShareGiftSupplement (EstateAssessment Gift Ledger Position)
open CompulsoryShareSupplementDefense (Supplement SupplementDebt OwnMinimum)
open CompulsoryShareTestamentaryBurden (Account Appraisal Load)
open ClaimReleaseAndAssignment (ClaimRef)
open CompulsoryShareDoneeRecovery

set_option maxRecDepth 27000
set_option maxHeartbeats 57000000

def day (year : Year.Offset) (month : Month.Ordinal) (number : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month number, 0⟩

def opened : Moment := day 2026 8 20
def checked : Moment := day 2026 9 2

def context : IntestateSuccession.Context :=
  ⟨"Estate E82", "Independent review of refusal and gift recovery", "Nora", "Nora estate",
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

def ledger (entries : List Position := [other]) (a : EstateAssessment := facts) : Ledger :=
  ⟨a, entries, .yes⟩

def decisive (findings : List (Branch String)) (id : String) : Bool :=
  findings.any (fun branch => branch.id == id && branch.supported)

def disputed (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)

def assessmentAccount : Account := ⟨beneficiary.key.estate, "Common estate account 982", context.asOf, "EUR"⟩

def appraise (position person : String) (amount : Rat) : Appraisal :=
  ⟨assessmentAccount, position, person, amount, .yes⟩

def heir : LiableHeir := ⟨beneficiary.key.estate, "Bert", .yes⟩
def whom := heir.person
def creditor := beneficiary.beneficiary.id
def legalDefenceLabel := "Supplement from §§ 2325, 2328 BGB"

def underlying : ClaimRef :=
  ⟨"Direct supplemental debt B17", legalDefenceLabel, whom, creditor⟩

def claimOrigin : CompulsoryShareClaimSuccession.Claim :=
  ⟨beneficiary, heir, underlying, ⟨"Death of Nora", context.fallAt, .yes⟩,
    .reviewed beneficiary.key whom legalDefenceLabel .yes⟩

def debt : Load :=
  ⟨claimOrigin, assessmentAccount, appraise underlying.id creditor 25, .yes,
    .separatelyVerifiedHeirLiability underlying .yes⟩

def due : SupplementDebt := ⟨.giftLedger ledger, debt, .yes, .yes⟩

def heirFacts : EstateAssessment :=
  facts {beneficiary with beneficiary := living whom}

def appraisedMinimum (ownExtra : Rat := 10) : OwnMinimum :=
  .independentlyMeasured heirFacts (appraise "Eigener rechtlich bestimmter Pflichtteil" whom 35)
    (appraise "Eigene rechtlich bestimmte Ergänzung" whom ownExtra) .yes

def defence : CompulsoryShareSupplementDefense.Review :=
  ⟨due, appraisedMinimum, appraise "Verbleibendes Vermögen des Erben vor dieser Pflichtteilsergänzung" whom 60⟩

theorem verified_own_compulsory_share_and_supplement_jointly_protect_10_of_25 :
    (appraisedMinimum.amount debt) == some 45 &&
    defence.mayRefuse.established && defence.refusable == some 10 &&
    ({defence with minimum := appraisedMinimum 0}.refusable) == some 0 &&
    ({defence with minimum := appraisedMinimum 0}.mayRefuse).established false := by decide +kernel

theorem unrelated_person_and_different_liability_capacity_cannot_supply_the_defence :
    let otherMinimum :=
      OwnMinimum.independentlyMeasured
        (facts {beneficiary with beneficiary := living "Clara"})
        (appraise "Eigener rechtlich bestimmter Pflichtteil" whom 35)
        (appraise "Eigene rechtlich bestimmte Ergänzung" whom 10) .yes
    ({defence with minimum := otherMinimum}.mayRefuse).established false &&
    ({defence with debt.debt.debtCapacity := .personalLiabilityOfDonee}.mayRefuse).established false &&
    !(defence.mayRefuse.established false) &&
    ({defence with minimum := .unknown}.refusable).isNone &&
    !({defence with minimum := .unknown}.mayRefuse).established false := by decide +kernel

def noGifts : CompulsoryShareOwnGiftSupplement.Review := ⟨ledger [], [], .yes⟩

def baselessApportionment : Supplement := .apportioned noGifts 25 .yes

theorem external_apportionment_cannot_extract_supplement_from_a_proved_zero_gift_account :
    noGifts.amounts.map (·.ordinaryBeforeOffsets) == some 250 &&
    noGifts.amounts.map (·.supplementaryBeforeOffsets) == some 0 &&
    noGifts.amounts.map (·.giftValueAdded) == some 0 &&
    baselessApportionment.amount.isNone && !baselessApportionment.hasCompulsoryBasis.established &&
    !({defence with debt.calculation := baselessApportionment}.mayRefuse).established := by decide +kernel

def shortfallId := "Missing supplement U92"
def remedyId := "Recovery of identified workshop A19"

def remedy (p : Position := other) : Remedy :=
  ⟨p.gift.ref, remedyId, .giftInKind .yes, appraise remedyId p.gift.ref.donee 100, .yes⟩

def remedyAgainst (remainingHeirDebt : Rat := 20) : Claim :=
  ⟨.giftLedger ledger, shortfallId, assessmentAccount,
   .otherReasons (appraise shortfallId creditor remainingHeirDebt) .yes, .yes⟩

def recovery : Review := ⟨remedyAgainst, other, remedy, [], .yes⟩

theorem legal_lack_of_heir_liability_and_actual_sole_heirship_are_distinct_paths :
    recovery.claim.shortfall == some 100 &&
    recovery.maximumRecovery == some 100 && recovery.entitled.established &&
    ({recovery with claim := remedyAgainst 120}.entitled).established false &&
    ({recovery with claim.access := .soleHeir creditor .yes}.entitled).established &&
    ({recovery with claim.access := .soleHeir whom .yes}.entitled).established false &&
    ({recovery with claim.access := .unknown}.maximumRecovery).isNone &&
    !({recovery with claim.access := .unknown}.entitled).established false := by decide +kernel

def cash (amount : Rat) : Payment :=
  ⟨shortfallId, other.gift.ref, other.gift.ref.donee, creditor,
   ⟨"Money received on bank account S7", (day 2026 8 30).tick?.getD 0, .yes⟩,
   appraise shortfallId creditor amount, .yes⟩

theorem only_a_paid_full_identified_amount_averts_return_and_a_different_legal_capacity_does_not :
    ((cash 100).averts recovery).established &&
    (recovery.recoveryAfterPayment (cash 100)).established false &&
    ((cash 99).averts recovery).established false &&
    (recovery.recoveryAfterPayment (cash 99)).established &&
    (({cash 100 with claim := "Unrelated debt"}).averts recovery).established false &&
    !(({cash 100 with paid.established := .unknown}).averts recovery).established := by decide +kernel

def later : Position :=
  item "Later transfer M1" "Completion of M1" "Clara" "Legal bundle of tools" (day 2026 2 8) 300

def rank (earlier : Position := other) (laterOwes : Rat := 70) : LaterDonee :=
  ⟨earlier.gift.ref, later, shortfallId, appraise shortfallId later.gift.ref.donee laterOwes, .yes⟩

def withLater : Review := {
  recovery with
   claim.supplement := .giftLedger (ledger [other, later]),
   claim.access := .otherReasons (appraise shortfallId creditor 95) .yes,
   laterObligations := [rank]
}

theorem verified_later_obligation_reduces_early_exposure_from_100_to_30 :
    withLater.claim.shortfall == some 100 &&
    withLater.priority.established && withLater.afterLaterParties == some 30 &&
    withLater.maximumRecovery == some 30 &&
    ({withLater with laterObligations := [rank other 100]}.maximumRecovery) == some 0 &&
    ({withLater with laterObligations := [{rank with cashShortfall := "Unrelated deficiency"}]}.entitled).established false :=
  by decide +kernel

theorem two_known_dates_for_the_same_registered_performance_of_the_sued_gift_conflict :
    let renamedTime := {other with gift.completed.performance := .occurred (day 2024 4 25)}
    renamedTime.amount facts == other.amount facts &&
    (renamedTime.gift.completed.performance.when?.bind (·.tick?)) !=
       (other.gift.completed.performance.when?.bind (·.tick?)) &&
    !({recovery with gift := renamedTime}.entitled).established &&
    disputed ({recovery with gift := renamedTime}.entitled) := by decide +kernel

theorem excluded_moral_gift_does_not_support_a_specific_earlier_donee_priority_finding :
    let moral := {other with gift.exception := .moralDuty .yes}
    let adapted := {withLater with
      gift := moral,
      claim.supplement := .giftLedger (ledger [moral, later]),
      claim.access := .otherReasons (appraise shortfallId creditor 20) .yes,
      laterObligations := [rank moral 45]}
    (adapted.entitled).established false &&
    !decisive adapted.findings "2329-earlier-donee-is-exposed-only-to-the-remainder-after-later-donees" :=
  by decide +kernel

theorem in_kind_substitute_object_and_monetary_remedy_have_distinct_textual_effects :
    let substitute := {recovery with remedy.form := .substituteAsset "Insurance proceeds K21" .yes}
    let money := {recovery with remedy.form := .substituteValue .yes}
    recovery.entitled.established && substitute.entitled.established && money.entitled.established &&
    (recovery.findings.map (·.outcome)) != (substitute.findings.map (·.outcome)) &&
    (recovery.findings.map (·.outcome)) != (money.findings.map (·.outcome)) &&
    (money.findings.map (·.outcome)) != (substitute.findings.map (·.outcome)) := by decide +kernel

def unrelatedAllEqualGift : Position :=
  item "Separate complete gift list N33" "Separate disposition N34" "Dora"
    "A different legal object" (day 2024 4 10) 600

def alternativeDefence : Review := {
  recovery with
   gift := unrelatedAllEqualGift, remedy := remedy unrelatedAllEqualGift,
   claim.supplement := .giftLedger (ledger [unrelatedAllEqualGift]),
   claim.access := .protectedHeir defence .yes .yes
}

theorem matching_amount_alone_cannot_reuse_the_defence_from_an_unrelated_gift_inventory :
    alternativeDefence.claim.supplement.amount == due.calculation.amount &&
    alternativeDefence.gift.gift.ref != other.gift.ref &&
    alternativeDefence.claim.accessGuard.established false &&
    alternativeDefence.maximumRecovery.isNone &&
    !alternativeDefence.entitled.established := by decide +kernel

theorem the_same_supplement_defence_cannot_be_reused_with_inconsistent_performance_dates :
    let renamedTime := {other with gift.completed.performance := .occurred (day 2024 4 25)}
    let derived := {recovery with
      claim.supplement := .giftLedger (ledger [renamedTime]),
      claim.access := .protectedHeir defence .yes .yes,
      gift := renamedTime}
    derived.claim.supplement.amount == due.calculation.amount &&
    (renamedTime.gift.completed.performance.when?.bind (·.tick?)) !=
      (other.gift.completed.performance.when?.bind (·.tick?)) &&
    !derived.claim.accessGuard.established &&
    disputed derived.claim.accessGuard &&
    derived.maximumRecovery.isNone &&
    !derived.entitled.established := by decide +kernel


theorem separately_apportioned_supplement_respects_actual_retention_but_not_raw_combined_value :
    let ownItem := item "Actual own gift C9" "Completed C9" creditor "Own tool set" (day 2026 2 8) 200
    let settled : CompulsoryShareOwnGiftSupplement.Review :=
      ⟨ledger, [⟨ownItem, .direct, .againstSupplement .yes⟩], .yes⟩
    let noOwn : CompulsoryShareOwnGiftSupplement.Review := ⟨ledger, [], .yes⟩
    (settled.amounts.map (·.ordinaryBeforeOffsets)) == some 250 &&
    (settled.amounts.map (·.appliedOnlyToSupplement)) == some 170 &&
    (settled.amounts.map (·.supplementaryBeforeOffsets)) == some 170 &&
    (Supplement.apportioned settled 25 .yes).amount.isNone &&
    (Supplement.apportioned noOwn 120 .yes).amount == some 120 &&
    (Supplement.apportioned noOwn 121 .yes).amount.isNone := by decide +kernel

theorem contradictory_date_of_later_donation_cannot_support_the_exact_rank_deduction :
    let inconsistent := {later with gift.completed.performance := .occurred (day 2026 3 5)}
    let collision := {withLater with laterObligations := [{rank with later := inconsistent}]}
    inconsistent.amount facts == later.amount facts &&
    !collision.priority.established && disputed collision.priority &&
    collision.maximumRecovery.isNone := by decide +kernel

theorem complete_coverage_by_later_donee_preserves_the_explanatory_priority_finding :
    let covered := {withLater with laterObligations := [rank other 100]}
    covered.priority.established &&
    covered.maximumRecovery == some 0 &&
    covered.entitled.established false &&
    decisive covered.findings "2329-earlier-donee-is-exposed-only-to-the-remainder-after-later-donees" :=
  by decide +kernel

theorem exact_debt_and_exact_gift_still_carry_a_protected_heir_shortfall :
    let checked := {recovery with claim.access := .protectedHeir defence .yes .yes}
    checked.claim.accessGuard.established &&
    checked.claim.shortfall == some 10 &&
    checked.maximumRecovery == some 10 && checked.entitled.established := by decide +kernel

#print axioms verified_own_compulsory_share_and_supplement_jointly_protect_10_of_25
#print axioms unrelated_person_and_different_liability_capacity_cannot_supply_the_defence
#print axioms external_apportionment_cannot_extract_supplement_from_a_proved_zero_gift_account
#print axioms legal_lack_of_heir_liability_and_actual_sole_heirship_are_distinct_paths
#print axioms only_a_paid_full_identified_amount_averts_return_and_a_different_legal_capacity_does_not
#print axioms verified_later_obligation_reduces_early_exposure_from_100_to_30
#print axioms two_known_dates_for_the_same_registered_performance_of_the_sued_gift_conflict
#print axioms excluded_moral_gift_does_not_support_a_specific_earlier_donee_priority_finding
#print axioms in_kind_substitute_object_and_monetary_remedy_have_distinct_textual_effects
#print axioms matching_amount_alone_cannot_reuse_the_defence_from_an_unrelated_gift_inventory

#print axioms the_same_supplement_defence_cannot_be_reused_with_inconsistent_performance_dates


#print axioms separately_apportioned_supplement_respects_actual_retention_but_not_raw_combined_value
#print axioms contradictory_date_of_later_donation_cannot_support_the_exact_rank_deduction
#print axioms complete_coverage_by_later_donee_preserves_the_explanatory_priority_finding
#print axioms exact_debt_and_exact_gift_still_carry_a_protected_heir_shortfall

end GermanLegalLean.Verification.IndependentSupplementDefenseAndRecovery
