import GermanLegalLean.Statutes.BGB.CompulsoryShareCoheirDefense

namespace GermanLegalLean.IndependentCompulsoryBurden

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareBasics (EligibleClaimant LiableHeir estateKey)
open CompulsoryShareTestamentaryBurden
open ClaimReleaseAndAssignment (ClaimRef)
open TestamentaryLegacyAllocation (Scope)
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

def event (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
def uncertain (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def claimantName := "Ausgeschlossene Tochter A101"
def debtorName := "Beschwerter Erbe B102"
def beneficiary := "Bedachter C103"
def coheirName := "Andere Miterbin D104"
def furtherHeirName := "Weiterer Erbe E105"

def probate : IntestateSuccession.Context :=
  ⟨"Nachlassakte A100","Unabhängige Lastenprüfung","Erblasser F106","Nachlass F106",185,600,.yes,.yes,.no⟩

def person (who : String) : IntestateSuccession.Person := ⟨who,{atFall := .living}⟩
def eligible (who : String := claimantName) : EligibleClaimant :=
  ⟨probate,person who,.descendant 1 .yes,.no,.no,.no⟩

def liable (who : String := debtorName) : LiableHeir := ⟨estateKey probate,who,.yes⟩
def firstFall : Occurrence := event "Vom Nachlass erfasster Erbfall F108" 185
def entitlement : CompulsoryShareClaimSuccession.Entitlement :=
  .excluded ⟨(eligible).key,"Ausgefertigtes Testament V107","Ausschluss Q108",.yes⟩

def right : CompulsoryShareClaimSuccession.Claim :=
  ⟨eligible,liable,⟨"Bezeichnete Pflichtteilsforderung F109",entitlement.origin.getD "",debtorName,claimantName⟩,
    firstFall,entitlement⟩

def account : Account := ⟨(eligible).key.estate,"Nachlasswertprüfung R110",370,"EUR"⟩
def value (position holder : String) (amount : Rat) : Appraisal := ⟨account,position,holder,amount,.yes⟩
def burdenAmount (amount : Rat := 20000) : Load := ⟨right,account,value right.identity.id claimantName amount,.yes,.fromOrdinaryCompulsoryEntitlement⟩
def allocated (amount : Rat := 20000) : AllocatedLoad := ⟨account,right.identity,debtorName,amount,.yes⟩

def ownFloor (who : String) (protectedValue : Rat) (elsewhere : Rat := 0) : ProtectedPosition :=
  ⟨eligible who,value "Eigener Pflichtteilswert" who protectedValue,
    value "Für Eigenpflichtteil anderweitig gesicherter Wert" who elsewhere⟩

def order (clause benefit : String) (extent : String := "Vollständiger Betrag") : Scope := ⟨
  ⟨⟨⟨probate.id,"Belegte testamentarische Anordnung",600,.yes⟩,"Testamentsurkunde U112",probate.decedent,.at 111⟩,
    clause,probate.estate,185,.yes,.yes,.unknown,.unknown⟩,benefit,extent,.yes⟩

def deed := order "Vermächtnis Q114" "Festgelegte Geldleistung für C103"
def requiredWork := order "Auflage Q115" "Grabpflege im geprüften Zeitraum"

def burdened (s : Scope := deed) (who : String := debtorName) : TestamentaryLegacyAllocation.Burden.Facts :=
  ⟨⟨s,.yes⟩,who,⟨s.key,who,.heir,600,.yes⟩,
    .noOtherInstruction ⟨s.key,"Andere Anordnung für diese Beschwer ausgeschlossen",.yes⟩⟩

def legacy : CompulsoryShareTestamentaryBurden.Subject := .legacy (burdened) beneficiary .yes
def charge : CompulsoryShareTestamentaryBurden.Subject := .charge ⟨⟨requiredWork,.yes⟩,debtorName,debtorName,.yes⟩

def regular : CompulsoryShareTestamentaryBurden.Review :=
  ⟨burdenAmount,legacy,allocated,value "Verbleibender Erbteil vor Pflichtteilslast" debtorName 90000,
    value deed.subject beneficiary 30000,[],.yes,.ordinary .yes,none,.unknown⟩
def protectedReceiver : CompulsoryShareTestamentaryBurden.Review :=
  {regular with protection := .hasOwnMinimum (ownFloor beneficiary 28000)}
def own : CompulsoryShareTestamentaryBurden.Review :=
  {regular with ownHeirPosition := some (ownFloor debtorName 80000)}

def afterTestament : EstateInterimAdministration.Estate :=
  ⟨probate.id,probate.description,probate.decedent,probate.estate,probate.fallAt,probate.asOf,.yes,.yes⟩
def communityMember (who : String) : EstateCommunity.Member :=
  ⟨who,.yes,185,280,.yes,.no,some ⟨1,3⟩,.yes⟩
def division : CoheirLiabilityAfterPartition.EstateStatus :=
  ⟨⟨afterTestament,[communityMember debtorName,communityMember coheirName,communityMember furtherHeirName],
    .yes,.yes,.completed (.at 280) .yes⟩,.yes⟩

def debtorReview : CompulsoryShareCoheirDefense.Review := ⟨burdenAmount 40000,division,ownFloor debtorName 30000,
  value "Erhaltener Teilungswert vor Befriedigung der Last" debtorName 55000⟩

def exercised : CompulsoryShareCoheirDefense.Exercise :=
  ⟨right.identity,debtorName,event "Konkrete Teilverweigerung Ereignis M118" 370,
    value "Tatsächlich ausgefallener Pflichtteilsteil" debtorName 13000,.yes,.yes⟩

set_option maxRecDepth 48000
set_option maxHeartbeats 125000000

theorem proper_proportionate_reduction_uses_the_actual_weight_and_either_statutory_object :
    let work := {regular with subject := charge,subjectValue := value requiredWork.subject debtorName 30000, chargeBearsOnThisPersonAsHeir := .yes}
    regular.proportional = some (mkRat 5000 1) ∧
    regular.regularReduction = some (mkRat 5000 1) ∧
    work.regularReduction = some (mkRat 5000 1) ∧
    work.ordinaryPermission.established ∧
    uncertain ({work with chargeBearsOnThisPersonAsHeir := .unknown}.ordinaryPermission) ∧
    ({regular with subjectValue.account.currency := "CHF"}.proportional).isNone ∧
    ({regular with subject := .legacy (burdened deed coheirName) beneficiary .yes}.proportional).isNone := by decide +kernel

theorem exact_legacy_recipient_minimum_is_distinct_from_the_heirs_special_protection :
    let both := {own with protection := protectedReceiver.protection}
    regular.maximumAfterRecipientFloor = mkRat 30000 1 ∧
    protectedReceiver.regularReduction = some (mkRat 2000 1) ∧
    ({protectedReceiver with protection := .hasOwnMinimum (ownFloor beneficiary 30000)}.ordinaryPermission).established false ∧
    uncertain ({regular with protection := .unknown}.ordinaryPermission) ∧
    own.heirNeed = some (mkRat 10000 1) ∧
    own.specialPermission.established ∧
    both.protectedNeedsCollide ∧ uncertain both.specialPermission ∧
    both.regularReduction = some (mkRat 2000 1) := by decide +kernel

theorem both_repeated_weights_and_using_the_same_load_as_a_distribution_weight_are_disputed :
    let record := value "Rechnerisch berücksichtigte andere eigenständige Beschwer Q119" beneficiary 10000
    let duplicate := {regular with furtherWeights := [record,record]}
    let sameLoad := {regular with furtherWeights := [regular.load.balance]}
    disputed duplicate.fullWeights ∧ duplicate.proportional.isNone ∧
    disputed sameLoad.fullWeights ∧ sameLoad.proportional.isNone := by decide +kernel

theorem a_proved_zero_burden_cannot_fill_an_entirely_preexisting_inheritance_deficit :
    let noBurden := {regular with
      load := burdenAmount 0
      allocated := allocated 0
      ownHeirPosition := some (ownFloor debtorName 100000)}
    let zeroInternal := {noBurden with load := burdenAmount}
    noBurden.common.established ∧ noBurden.regularReduction = some (mkRat 0 1) ∧
    noBurden.heirNeed = some (mkRat 0 1) ∧ noBurden.specialPermission.established false ∧
    zeroInternal.specialPermission.established false ∧
    ({zeroInternal with allocated.amount := mkRat 10000 1}.heirNeed) = some (mkRat 10000 1) := by decide +kernel

theorem the_explicit_burden_as_a_legatee_alone_is_not_subject_to_the_heirs_proportional_rule :
    let sub : TestamentaryLegacyAllocation.Burden.Facts := {burdened with
      roleAtIssue.role := .legatee
      direction := .appoints ⟨deed.key,"Ausdrückliche Beschwer in der Stellung als Vermächtnisnehmer",.yes⟩ debtorName}
    let paired := {regular with subject := .legacy sub beneficiary .yes}
    sub.burdened.established ∧ (sub.role .heir [legacySource]).established false ∧
    paired.ordinaryPermission.established false ∧ paired.regularReduction.isNone := by decide +kernel

theorem final_partition_and_an_actual_necessary_unpaid_balance_are_distinct_inputs :
    let waiting := {debtorReview with divided.community.division := .undividedThrough 450 .yes}
    let incompleteDivision := {debtorReview with divided.reviewedWholeEstateDivision := .no}
    let sameMarker := {debtorReview with divided.community.division := .completed (.at 370) .yes}
    debtorReview.refusalCeiling = some (mkRat 15000 1) ∧ debtorReview.mayRefuse.established ∧
    (waiting.mayRefuse).established false ∧ uncertain incompleteDivision.mayRefuse ∧ uncertain sameMarker.mayRefuse ∧
    ({debtorReview with valueRetainedAfterDivisionBeforeThisClaim.value := 100000}.mayRefuse).established false ∧
    (exercised.otherHeirFacesLoss debtorReview (liable coheirName)).established ∧
    (exercised.otherHeirFacesLoss debtorReview liable).established false ∧
    uncertain ({exercised with becameUnpaidThroughThisDefence := .unknown}.otherHeirFacesLoss debtorReview (liable coheirName)) ∧
    ({exercised with actuallyWithheld.value := 15001}.otherHeirFacesLoss debtorReview (liable coheirName)).established false := by decide +kernel

theorem the_proved_exit_before_partition_is_disputed_against_the_claimed_partition_share :
    let leftEarly := {communityMember debtorName with through := 250}
    let b := {debtorReview with divided.community.members := [leftEarly,communityMember coheirName,communityMember furtherHeirName]}
    (b.divided.community.memberAt debtorName 280 [CompulsoryShareCoheirDefense.defenseSource]).established false ∧
    disputed b.mayRefuse ∧ !b.mayRefuse.established ∧ b.refusalCeiling.isNone := by decide +kernel

#print axioms proper_proportionate_reduction_uses_the_actual_weight_and_either_statutory_object
#print axioms exact_legacy_recipient_minimum_is_distinct_from_the_heirs_special_protection
#print axioms both_repeated_weights_and_using_the_same_load_as_a_distribution_weight_are_disputed
#print axioms a_proved_zero_burden_cannot_fill_an_entirely_preexisting_inheritance_deficit
#print axioms the_explicit_burden_as_a_legatee_alone_is_not_subject_to_the_heirs_proportional_rule
#print axioms final_partition_and_an_actual_necessary_unpaid_balance_are_distinct_inputs
#print axioms the_proved_exit_before_partition_is_disputed_against_the_claimed_partition_share

end GermanLegalLean.IndependentCompulsoryBurden
