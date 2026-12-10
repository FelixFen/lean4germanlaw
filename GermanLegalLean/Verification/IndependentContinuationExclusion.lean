import GermanLegalLean.Statutes.BGB.ContinuedCommunityExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationExclusion

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ContinuedCommunityExclusion
open PerformanceBreach (Occurrence)

private def whenSigned : Occurrence := ⟨"Vor dem ersten Tod errichtetes Testament AN57",335,.yes⟩
private def clause : FamilyWill :=
  ⟨spouses,contract.id,lost.estateId,"Erbfallakte A16",spouses.first,"Testament B25","Ziffer 7",whenSigned,
    .anotherTestamentaryForm "Im Fall ausdrücklich geprüfte letztwillige Form" "Testament B25" spouses.first whenSigned.name 335 .yes,
    .yes,.unknown⟩
private def concreteGround := "Beharrliche Weigerung beim Verwaltungsvorgang M29"
private def refusal : CommunityJointTermination.PersistentRefusal :=
  ⟨concreteGround,spouses.second,"Mitwirkung an der sachgerechten Bestandsaufnahme Q61",.known 320,joint 320,.yes,.yes,.yes⟩
private def available : CommunityJointTermination.PetitionReview := {
  management := joint 335
  application := concreteGround
  applicant := spouses.first
  other := spouses.second
  persistent := some refusal
}
private def assertion : Assertion :=
  ⟨clause.document,clause.clause,concreteGround,common.person,⟨"Tatsächliche Geltendmachung im Erbfall",400,.yes⟩,.yes,.yes,.unknown⟩
private def basis : SpecifiedGround :=
  ⟨.jointManagement available,clause.document,clause.clause,concreteGround,.yes,.yes,.yes,some assertion,.unknown⟩
private def file : ExclusionDocument := ⟨clause,[basis],.yes,.yes,.yes⟩
private def excluded : ExclusionReview := ⟨localReview,.document file⟩
private def negatedMeaning := {basis with adequatelyIdentifiedByTheClause := .no}
private def contradictory := {file with grounds := [basis,negatedMeaning]}
private def noContentAssertion := {file with grounds := [{basis with proof := none}]}
private def unaffected : ExclusionReview := ⟨localReview,.noneProvedAfterCompleteReview .yes⟩

theorem one_separately_proved_management_ground_is_enough_and_decedents_share_passes_to_the_estate :
    available.mayFile.established ∧
    (basis.basis.material clause lost concreteGround).established ∧
    (file.effective lost).established ∧ excluded.estateUnder1510.established ∧
    (excluded.continues .bottom).established false ∧
    (unaffected.continues .bottom).established ∧
    unaffected.estateUnder1510.established false ∧
    ({file with will.form := .notTestamentary}.effective lost).established false :=
  by decide

private def uncontested := {basis with proof := none, independentlyEstablishedForThisGroundAndClause := .yes}
private def undemanded := {file with grounds := [uncontested]}
private def extraId := "Eigenständiger Grund zur Mitwirkung M31"
private def furtherRefusal := {refusal with application := extraId, administration := "Eigenständige Planung Q81"}
private def furtherAvailable := {available with application := extraId, persistent := some furtherRefusal}
private def distinctGround :=
  {uncontested with basis := .jointManagement furtherAvailable, ground := extraId}
private def furtherReason := {contradictory with grounds := [basis,negatedMeaning,distinctGround]}

theorem substantive_effect_does_not_require_an_assertion_and_conflicts_stay_with_their_own_ground :
    (basis.basis.material clause lost concreteGround).established ∧
    (basis.stated clause).established ∧
    basis.survivesForgiveness.established ∧
    openIssue (noContentAssertion.effective lost) ∧
    (undemanded.effective lost).established ∧
    openIssue (uncontested.proofBurden clause lost) ∧
    (negatedMeaning.supports clause lost).established false ∧
    hasDispute (contradictory.groundGuard lost) ∧
    openIssue (contradictory.effective lost) ∧
    (furtherReason.effective lost).established ∧
    hasDispute (furtherReason.reconciledGround lost basis) :=
  by decide

private def usedMarriage : MarriageImpediments.Case := ⟨spouses,80,426,.yes,.yes⟩
private def marriageGround : MarriageAnnulmentExclusions.GroundReview :=
  ⟨usedMarriage,"Eigenständiger gesetzlicher Antragsgrund K21",.fraud,spouses.first,.yes,.yes⟩
private def filingTime (secondsAtSyntheticEpoch : Fin 86400) : AvoidanceGrounds.Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1,secondsAtSyntheticEpoch⟩
private def courtPetition : MarriageAnnulmentProcedure.Petition :=
  ⟨spouses,marriageGround.id,"Im Fall tatsächlich gestellter Antrag K22",spouses.first,"Familiengericht B46",
    filingTime 320,.yes,.spouse .yes .no⟩
private def legalPetition : MarriagePetition :=
  ⟨marriageGround,courtPetition,.yes,.yes,.yes,.unknown,.unknown,.unknown⟩

theorem marriage_annulment_needs_the_actual_petition_and_checks_its_time_independently_of_the_right :
    (legalPetition.preparedFor clause lost).established ∧
    ({legalPetition with petition.specificallyFiledInThisAnnulmentProceeding := .no}.preparedFor clause lost).established false ∧
    ({legalPetition with petition.filed := filingTime 381}.preparedFor clause lost).established false ∧
    openIssue ({legalPetition with petition.filed := filingTime 348}.preparedFor clause lost) ∧
    ({legalPetition with petition.filed := filingTime 348, afterExecutionSatisfiesCorrespondingPrerequisites := .yes}.preparedFor clause lost).established ∧
    openIssue ({legalPetition with petition.filed := filingTime 369, afterExecutionSatisfiesCorrespondingPrerequisites := .yes}.preparedFor clause lost) :=
  by decide

#print axioms one_separately_proved_management_ground_is_enough_and_decedents_share_passes_to_the_estate
#print axioms substantive_effect_does_not_require_an_assertion_and_conflicts_stay_with_their_own_ground
#print axioms marriage_annulment_needs_the_actual_petition_and_checks_its_time_independently_of_the_right

end GermanLegalLean.Verification.IndependentContinuationExclusion
