import GermanLegalLean.Statutes.BGB.ContinuedCommunityTestamentaryConsent
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationConsent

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

open ContinuedCommunityExclusion ContinuedCommunityTestamentaryConsent
open PerformanceBreach (Occurrence)

private def act : Occurrence := ⟨"Tatsächlich errichtetes Testament E81",335,.yes⟩
private def document := "Testament C29"
private def will : FamilyWill :=
  ⟨spouses,contract.id,lost.estateId,"Gemeinsame Akte zum Testament",spouses.first,document,"Klausel 5",act,
    .anotherTestamentaryForm "Bereits unabhängig geprüfte Form" document spouses.first act.name 335 .yes,.yes,.unknown⟩
private def individual : IndividualClause := ⟨will,.reduceShare,common.person,.yes⟩
private def ownDeclaration : Occurrence := ⟨"Persönliche notarielle Erklärung im Termin D27",338,.yes⟩
private def notarialRecord : NotarialEvidence :=
  ⟨"Zustimmung S41",spouses.second,ownDeclaration.name,338,"Notarin Lydia Ernst","UR 619/26",.yes⟩
private def instrument : ConsentInstrument :=
  ⟨.willClause individual.key,spouses.second,"Zustimmung S41",.spousePersonally spouses.second,ownDeclaration,
    .notarized notarialRecord,.known 340,.yes,.unknown,.yes⟩
private def approval : IndividualConsent := ⟨instrument,.unknown,.unknown⟩
private def withdrawal : AttemptedWithdrawal :=
  ⟨instrument.id,instrument.target,spouses.second,⟨"Konkret zugeordneter Widerrufsversuch W63",350,.yes⟩,.yes,.unknown⟩
private def priorReview : DeathOfSpouse :=
  {lost with assessedAt := 355,died := {occurred := .no}, endedExactlyThisMarriage := .no}
private def path : TestamentaryRoute := .individual (.documented approval)
private def carried := {instrument with madeBy := .messenger "Jakob Simon" .yes}
private def representative := {instrument with madeBy := .representative "Jakob Simon"}
private def olderReception := {instrument with receivedOrOtherwiseEffective := .known 332}

theorem the_specific_personal_notarial_consent_changes_only_its_own_clause_and_is_irrevocable :
    (path.formAndConsent individual lost).established ∧
    (approval.laterWithdrawalIneffective individual (.fromOpening lost) withdrawal).established ∧
    ({approval with instrument := carried}.sufficient individual lost).established ∧
    ({approval with instrument := representative}.sufficient individual lost).established false ∧
    openIssue (approval.sufficient {individual with subject := onlyDecedent.person} lost) ∧
    hasDispute ({approval with instrument := olderReception}.sufficient individual lost) :=
  by decide

private def livingContext : ConsentContext :=
  ⟨spouses,contract.id,lost.estateId,spouses.first,spouses.second,355,.yes,.unknown⟩
private def specifiedFutureClause : IndividualClause :=
  {individual with will.execution := ⟨"Konkret bezeichnete geplante Klausel AC9",362,.unknown⟩}
private def advanceApproval : IndividualConsent :=
  {approval with instrument.target := .willClause specifiedFutureClause.key}

theorem completed_consent_is_irrevocable_during_life_but_disposition_effect_has_its_own_death_requirement :
    (instrument.matches (.willClause individual.key) spouses.second requiredSource).established ∧
    (instrument.personallyDeclared personalSource).established ∧
    (instrument.isNotarized notarizedSource).established ∧
    (instrument.received 355 requiredSource).established ∧
    (withdrawal.afterConsent instrument 355 irrevocableSource).established ∧
    (individual.coveredAt livingContext requiredSource).established ∧
    (approval.irrevocable individual livingContext).established ∧
    (approval.laterWithdrawalIneffective individual livingContext withdrawal).established ∧
    (path.formAndConsent individual priorReview).established false :=
  by decide

theorem a_concretely_assessed_advance_consent_remains_scoped_to_its_future_clause :
    openIssue (advanceApproval.operativeAt specifiedFutureClause livingContext) ∧
    (advanceApproval.operativeAt specifiedFutureClause {livingContext with prospectiveClauseLegallyIdentifiedForAdvanceConsent := .yes}).established ∧
    openIssue (advanceApproval.operativeAt individual {livingContext with prospectiveClauseLegallyIdentifiedForAdvanceConsent := .yes}) :=
  by decide

private def makerPart : TestamentaryDesignations.Will :=
  ⟨⟨will.probateCase,"Tatsächlich protokollierter gemeinschaftlicher Errichtungsweg",426,.yes⟩,document,spouses.first,.at 335⟩
private def spousePart : TestamentaryDesignations.Will := {makerPart with testator := spouses.second,executed := .at 349}
private def personalPart (testator : TestamentaryDesignations.Will) : TestamentaryDesignations.Execution.Facts :=
  ⟨testator,.yes,.personal testator.testator .yes⟩
private def jointInstrument : JointTestamentForms.JointInstrument :=
  ⟨personalPart makerPart,personalPart spousePart,spouses.marriage,.spouses .yes,.yes⟩
private def jointAct : JointDisposition :=
  ⟨.otherwise jointInstrument "Rechtlich geprüfte Form der gemeinsamen Erklärungen" .yes,individual.key,.yes,.unknown⟩

theorem a_joint_clause_has_its_own_completion_and_does_not_impute_a_separate_consent :
    jointAct.completion = some 349 ∧
    (jointAct.formedAt individual livingContext).established ∧
    (jointAct.formedAt individual {livingContext with reviewedAt := 348}).established false ∧
    (TestamentaryRoute.formAndConsent (.joint jointAct) individual lost).established ∧
    (TestamentaryRoute.formAndConsent (.individual (.noneAfterExaminingThisClause .yes)) individual lost).established false :=
  by decide

#print axioms the_specific_personal_notarial_consent_changes_only_its_own_clause_and_is_irrevocable
#print axioms completed_consent_is_irrevocable_during_life_but_disposition_effect_has_its_own_death_requirement
#print axioms a_concretely_assessed_advance_consent_remains_scoped_to_its_future_clause
#print axioms a_joint_clause_has_its_own_completion_and_does_not_impute_a_separate_consent

end GermanLegalLean.Verification.IndependentContinuationConsent
