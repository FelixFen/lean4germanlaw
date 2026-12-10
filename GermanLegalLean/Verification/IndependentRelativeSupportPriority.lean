import GermanLegalLean.Statutes.BGB.RelativePriority

namespace GermanLegalLean.Verification.IndependentRelativeSupportPriority

open GermanLegalLean.BGB

open RelativeSupport RelativePriority
open KinshipAndParentage (Event)

private def claimCtx (debtor : String) : RelativeSupport.Review :=
  ⟨⟨"Ersatzunterhalt U21","Leonie Küster",debtor,"Unterhalt für den bezifferten Mai"⟩,580,790,.yes⟩

private def parent := claimCtx "Bernd Küster"
private def maternalParent := claimCtx "Alina Küster"
private def grandmother := claimCtx "Almut Küster"
private def greatGrandchild := claimCtx "Noel Küster"

private def descent (r : RelativeSupport.Review) (chain : List String) : Kinship :=
  ⟨r.context,{
    first := r.key.creditor
    second := r.key.debtor
    straightPath := ⟨r.key.creditor,chain.map (fun person => ⟨person,.yes⟩)⟩
    noStraightLine := .no
    mediatingPathVerified := .yes
  }⟩

private def linkParent := descent parent [parent.key.debtor]
private def linkMother := descent maternalParent [maternalParent.key.debtor]
private def linkGrandmother := descent grandmother [parent.key.debtor,grandmother.key.debtor]
private def linkGreatGrandchild : Kinship := ⟨greatGrandchild.context,{
  first := greatGrandchild.key.creditor
  second := greatGrandchild.key.debtor
  straightPath := ⟨greatGrandchild.key.debtor,
    [⟨"Theresia Küster",.yes⟩,⟨"Gerrit Küster",.yes⟩,⟨greatGrandchild.key.creditor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes
}⟩

private def measured (r : RelativeSupport.Review) (cents : Nat) : Measured := ⟨r.context,cents,.yes⟩
private def need (r : RelativeSupport.Review) (age : Nat) : NeedReview :=
  ⟨r.context,measured r 90000,measured r 0,measured r 0,measured r 0,
    some ⟨r.context,age,.yes,.unknown,.unknown,.unknown⟩,.unknown,.unknown⟩
private def primary : FamilyClaim := ⟨parent,linkParent,need parent 16⟩
private def mother : FamilyClaim := ⟨maternalParent,linkMother,need maternalParent 16⟩
private def secondary : FamilyClaim := ⟨grandmother,linkGrandmother,need grandmother 16⟩
private def fartherDescending : FamilyClaim := ⟨greatGrandchild,linkGreatGrandchild,need greatGrandchild 58⟩
private def regularParentalOrder : Pair := ⟨primary,secondary,.yes⟩
private def oppositeLines : Pair := ⟨fartherDescending,{primary with need := need parent 58},.yes⟩
private def equal : Pair := ⟨primary,mother,.yes⟩
private def share : Allocation := ⟨measured parent 114000,measured maternalParent 76000,measured parent 90000,.yes,.yes⟩
private def care : CaringParent := ⟨parent.context,.yes,.no⟩
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false

theorem relative_order_and_actual_care_have_separately_checkable_factors :
    (regularParentalOrder.firstCloser).established ∧
    oppositeLines.firstDescendant.established ∧
    ({oppositeLines with first := oppositeLines.second,second := oppositeLines.first}.firstPrecedes).established false ∧
    equal.equalDegree.established ∧ (share.amounts equal).2 = some (54000,36000) ∧
    (care.performs primary).established := by decide

theorem a_fully_aged_child_or_atypical_facts_do_not_get_the_same_care_default :
    (care.performs {primary with need := need parent 18}).established false ∧
    ({care with atypicalFactsRequireSeparateMonetaryContribution := .yes}.performs primary).established false ∧
    ambiguous ({care with actualCareAndEducationOfThisMinorInTheDemandedPeriod := .unknown}.performs primary) := by decide

private def originalClaim : OriginalClaim := ⟨parent.context,.yes,some (measured parent 90000)⟩
private def inaccessible : PursuitObstacle := ⟨parent.context,.yes,.no,some originalClaim⟩
private def hindered : PursuitObstacle := ⟨parent.context,.no,.yes,some originalClaim⟩
private def perfectlyReachable : PursuitObstacle := ⟨parent.context,.no,.no,some originalClaim⟩
private def liable : FurtherLiability := ⟨regularParentalOrder,.yes,.yes⟩
private def paid : Payment := ⟨parent.context,"Unterhaltszahlung E21",grandmother.key.debtor,Event.known 600,.yes,.yes,some (measured parent 62500)⟩
private def enforced : Assertion := ⟨parent.context,paid.reference,paid.person,Event.known 715,.unknown,.no⟩

theorem subsidiary_cap_and_domestic_prosecution_are_separate_routes_and_performance_controls_the_amount :
    (liable.onCapacity (.separatelyReviewed parent.context .yes (some (measured parent 25000)))).established ∧
    (liable.onCapacity (.separatelyReviewed parent.context .no none)).established false ∧
    (liable.onObstacle inaccessible).established ∧ (liable.onObstacle hindered).established ∧
    (liable.onObstacle perfectlyReachable).established false ∧
    (paid.transfers primary hindered (.nextRelative liable)).established ∧
    paid.transferredCents primary hindered (.nextRelative liable) = some 62500 ∧
    ({paid with amountPaid := none}.transfers primary hindered (.nextRelative liable)).established ∧
    ({paid with amountPaid := none}.transferredCents primary hindered (.nextRelative liable)) = none ∧
    (enforced.allowed paid primary).established ∧
    ({enforced with causesDisadvantageToTheOriginalRecipient := .yes}.allowed paid primary).established false := by decide

private def excessivePayment := {paid with amountPaid := some (measured parent 100000)}
private def stepSpouse : String := "Ingo König"
private def paidBySpouse := {paid with person := stepSpouse}
private def otherParentSpouse : Performer :=
  .spouseOfOtherParent maternalParent.key.debtor ⟨"Ein standesamtlicher Ehevorgang M19",stepSpouse,maternalParent.key.debtor⟩ .yes
private def voluntaryFather : Performer := .thirdPersonAsFather .yes

theorem a_large_payment_transfer_stops_at_the_original_duty_and_uses_actual_actor_roles :
    primary.need.shortfall primary.kinship primary.review = some 90000 ∧
    excessivePayment.transferredCents primary hindered (.nextRelative liable) = some 90000 ∧
    (paidBySpouse.transfers primary hindered otherParentSpouse).established ∧
    (paidBySpouse.transfers primary hindered voluntaryFather).established ∧
    (paidBySpouse.transfers primary perfectlyReachable otherParentSpouse).established false := by decide

private def unknownBase := {hindered with originalClaim := none}
private def noBase := {hindered with originalClaim := some {originalClaim with positiveSubstantiveClaimOutstandingInThisSubstitution := .no,amountStillOwed := none}}
private def notYetQuantifiable := {hindered with originalClaim := some {originalClaim with amountStillOwed := none}}
private def exactOnly := {hindered with originalClaim := some {originalClaim with positiveSubstantiveClaimOutstandingInThisSubstitution := .unknown}}
private def paidOnlyByAmount := {paid with positivePerformanceEstablished := .unknown}
private def disputed (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)

theorem no_transfer_of_a_proved_nonexistent_claim_and_ground_of_transfer_without_a_measured_total :
    ambiguous (paid.transfers primary unknownBase (.nextRelative liable)) ∧
    (paid.transfers primary noBase (.nextRelative liable)).established false ∧
    (paid.transfers primary notYetQuantifiable (.nextRelative liable)).established ∧
    paid.transferredCents primary notYetQuantifiable (.nextRelative liable) = none ∧
    disputed (paid.transfers primary {hindered with originalClaim := some {originalClaim with positiveSubstantiveClaimOutstandingInThisSubstitution := .no}}
      (.nextRelative liable)) := by decide

theorem the_verified_amounts_prove_their_own_positive_facts_without_repeated_qualitative_inputs :
    (paid.transfers primary exactOnly (.nextRelative liable)).established ∧
    (paidOnlyByAmount.transfers primary hindered (.nextRelative liable)).established ∧
    paidOnlyByAmount.transferredCents primary exactOnly (.nextRelative liable) = some 62500 ∧
    disputed ({paid with positivePerformanceEstablished := .no}.transfers primary hindered (.nextRelative liable)) := by decide

#print axioms relative_order_and_actual_care_have_separately_checkable_factors
#print axioms no_transfer_of_a_proved_nonexistent_claim_and_ground_of_transfer_without_a_measured_total
#print axioms the_verified_amounts_prove_their_own_positive_facts_without_repeated_qualitative_inputs
#print axioms a_fully_aged_child_or_atypical_facts_do_not_get_the_same_care_default
#print axioms subsidiary_cap_and_domestic_prosecution_are_separate_routes_and_performance_controls_the_amount
#print axioms a_large_payment_transfer_stops_at_the_original_duty_and_uses_actual_actor_roles

end GermanLegalLean.Verification.IndependentRelativeSupportPriority
