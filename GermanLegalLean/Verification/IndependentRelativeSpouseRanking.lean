import GermanLegalLean.Statutes.BGB.RelativeSpouseRanking

namespace GermanLegalLean.Verification.IndependentRelativeSpouseRanking

open GermanLegalLean.BGB

open RelativeSupport RelativeSpouseRanking
open RelativePriority (FamilyClaim OriginalClaim PursuitObstacle Payment Assertion)
open PostDivorceRanking (Rank Relation)
open KinshipAndParentage (Event)

private def ledger (debtor : String) : RelativeSupport.Review :=
  ⟨⟨"Unterhaltsbestand Mehrpersonenkontext E12","Gesa Heinrich",debtor,"Lebensbedarf und einzusetzende Mittel im Mai"⟩,580,890,.yes⟩
private def spouse := ledger "Jürgen Heinrich"
private def descendant := ledger "Loris Neumann"
private def relation : Kinship := ⟨descendant.context,{
  first := descendant.key.creditor
  second := descendant.key.debtor
  straightPath := ⟨descendant.key.debtor,[⟨descendant.key.creditor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes
}⟩
private def amount (r : RelativeSupport.Review) (cents : Nat) : Measured := ⟨r.context,cents,.yes⟩
private def need : NeedReview :=
  ⟨descendant.context,amount descendant 120000,amount descendant 0,amount descendant 0,amount descendant 0,
    some ⟨descendant.context,43,.yes,.unknown,.unknown,.unknown⟩,.unknown,.unknown⟩
private def family : FamilyClaim := ⟨descendant,relation,need⟩
private def validUnion : PresentUnion :=
  ⟨spouse,.marriage,⟨"Rechtlich bestehende Ehe E41",spouse.key.creditor,spouse.key.debtor⟩,Event.known 260,.yes⟩
private def capacity : CapacityReview :=
  ⟨spouse.context,amount spouse 158000,amount spouse 68000,amount spouse 20000,.unknown⟩
private def weights : SpousePriority := ⟨validUnion,family,capacity,.unknown,.unknown,.yes,.yes,.yes⟩
private def original : OriginalClaim := ⟨spouse.context,.yes,some (amount spouse 65500)⟩
private def trouble : PursuitObstacle := ⟨spouse.context,.no,.yes,some original⟩
private def replacement : Payment :=
  ⟨spouse.context,"Tatsächlich bewirkter Ersatz Z15",descendant.key.debtor,Event.known 680,.yes,.yes,some (amount spouse 110000)⟩
private def detriment : Assertion :=
  ⟨spouse.context,replacement.reference,replacement.person,Event.known 704,.unknown,.yes⟩
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)

theorem spouse_precedes_for_70000_and_qualified_relative_for_50000_given_a_real_union_and_duty :
    weights.amounts = some (70000,50000) ∧ (weights.somePortion true).established ∧ (weights.relativeFirst).established ∧
    ({weights with spousal.kind := .registeredPartnership}.relativeFirst).established ∧
    ({weights with spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart := .no}.somePortion true).established false ∧
    ambiguous ({weights with spouseOrPartnerHasAnOrdinaryStatutoryDutyForThisNeedPart := .unknown}.relativeFirst) ∧
    ({weights with spousal.formed := Event.known 620}.somePortion true).established false := by decide

theorem passed_spousal_claim_is_limited_to_the_original_claim_and_actual_eligible_payment :
    (weights.replacement trouble).established ∧ (weights.transfers trouble replacement).established ∧
    weights.transferCents trouble replacement = some 65500 ∧
    ambiguous (weights.transfers {trouble with originalClaim := none} replacement) ∧
    (weights.transfers {trouble with originalClaim := some {original with positiveSubstantiveClaimOutstandingInThisSubstitution := .no,amountStillOwed := none}} replacement).established false ∧
    (weights.transfers trouble {replacement with amountPaid := none}).established ∧
    weights.transferCents trouble {replacement with amountPaid := none} = none ∧
    (detriment.allowedAt replacement spouse detrimentSource).established false := by decide

private def atClaim (name caseFile : String) : AtClaim :=
  ⟨⟨caseFile,name,spouse.key.debtor,"Belegter eigener Anspruch in demselben Mai"⟩,580⟩
private def candidate (person : String) (name : String) (kin : Relation) : Candidate :=
  ⟨atClaim person name,kin,.yes⟩
private def baby := candidate "Tilo Heinrich" "eigener U1" (.child .yes ⟨15,.yes,.unknown,.unknown,.unknown⟩)
private def privileged := candidate "Isa Heinrich" "eigener U2" (.child .yes ⟨20,.yes,.yes,.yes,.yes⟩)
private def nonPrivileged := candidate "Marta Heinrich" "eigener U3" (.child .yes ⟨21,.yes,.yes,.yes,.yes⟩)
private def motherCare := candidate "Lene Kruschel" "eigener U4" (.parentCare ⟨"Marta Kruschel",.yes,.yes,.no⟩)
private def shortMarriage := candidate "Nina Ludwig" "eigener U5" (.spouse ⟨"Vormalige Ehe E1",true,.yes,[],.yes,⟨"Vormalige Ehe E1",.yes,.yes,.no⟩⟩)
private def nephew := candidate "Malte Heinrich" "eigener U6" (.furtherDescendant 2 .yes)
private def parentRank := candidate "Karl Heinrich" "eigener U7" (.ascendant 1 .yes)
private def grandParent := candidate "Erna Heinrich" "eigener U8" (.ascendant 2 .yes)
private def moreDistant := candidate "Anna Heinrich" "eigener U9" (.ascendant 3 .yes)
private def hierarchy : Ranking :=
  ⟨spouse.context,[baby,privileged,nonPrivileged,motherCare,shortMarriage,nephew,parentRank,grandParent,moreDistant],.yes,.unknown,
    some ⟨amount spouse 210000,amount spouse 170000⟩⟩
private def allRanks (a : Ranking) : List (Option Rank) :=
  a.candidates.map (fun person => (a.rankFor spouse person.claim.key.creditor).2)

theorem the_actual_shortfall_orders_the_seven_legal_levels_for_distinct_creditors :
    (hierarchy.applies spouse).established ∧
    allRanks hierarchy = [.some .priorityChild,.some .priorityChild,.some .otherChild,.some .caregiverOrLongMarriage,
      .some .otherSpouse,.some .descendant,.some .parent,.some (.ascendant 2),.some (.ascendant 3)] ∧
    (hierarchy.precedes spouse grandParent.claim.key.creditor moreDistant.claim.key.creditor).established ∧
    (hierarchy.precedes spouse baby.claim.key.creditor privileged.claim.key.creditor).established false ∧
    ({hierarchy with amounts := some ⟨amount spouse 210000,amount spouse 210000⟩}.applies spouse).established false := by decide

private def disputedRelation := {hierarchy with candidates := hierarchy.candidates ++ [{grandParent with relation := .disputed}]}
private def disputedEntitlement := {hierarchy with candidates :=
  hierarchy.candidates ++ [{grandParent with concreteStatutorySupportRightForThisCreditorAndPart := .disputed}]}

theorem contested_relation_stops_the_proper_rank_even_when_the_other_people_remain_independently_eligible :
    (disputedRelation.applies spouse).established ∧
    disputed (disputedRelation.rankFor spouse grandParent.claim.key.creditor).1 ∧
    (disputedRelation.rankFor spouse grandParent.claim.key.creditor).2 = none ∧
    (disputedRelation.rankFor spouse baby.claim.key.creditor).2 = some .priorityChild := by decide

theorem the_explicitly_disputed_same_claim_cannot_support_a_certain_rank :
    (disputedEntitlement.applies spouse).established ∧
    disputed (disputedEntitlement.rankFor spouse grandParent.claim.key.creditor).1 ∧
    (disputedEntitlement.rankFor spouse grandParent.claim.key.creditor).2 = none ∧
    (disputedEntitlement.rankFor spouse baby.claim.key.creditor).2 = some .priorityChild := by decide

#print axioms spouse_precedes_for_70000_and_qualified_relative_for_50000_given_a_real_union_and_duty
#print axioms passed_spousal_claim_is_limited_to_the_original_claim_and_actual_eligible_payment
#print axioms the_actual_shortfall_orders_the_seven_legal_levels_for_distinct_creditors
#print axioms contested_relation_stops_the_proper_rank_even_when_the_other_people_remain_independently_eligible
#print axioms the_explicitly_disputed_same_claim_cannot_support_a_certain_rank

end GermanLegalLean.Verification.IndependentRelativeSpouseRanking
