import GermanLegalLean.Statutes.BGB.ContinuedCommunityGovernance

namespace GermanLegalLean.Verification.IndependentContinuationGovernance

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

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
open ContinuedCommunityGovernance
open CommunitySoleApproval (SubstituteOrder)

private def scope : ScopeObject := ⟨continuing,"Verfügung zu B13","Eigentum am Grundstück B13",.yes,.yes⟩
private def assetNotThing : ScopeObject := ⟨continuing,"Forderung auf Zinsen","Reine Kontoforderung ohne verkörpertes Recht",.yes,.no⟩
private def actual : ActReview :=
  ⟨scope,spouses.second,.known 390,.yes,.landOrVessel .land .disposition .yes⟩
private def permission : ConsentAtAct := ⟨continuing.continuedPool,scope.subject,390,.no⟩
private def loss : LossReview := ⟨actual,permission,40000,30000,.yes,.yes,.no,.no⟩
private def omitted : LossReview := {
  loss with
  act.legallyActuallyUndertaken := .no
  act.scope.subject := "Unterlassene Dachabdeckung bei dokumentiertem Starkregen"
}
private def value : ValueUse := ⟨actual,.outToReserved,3333,.yes,.yes⟩
private def interior : InteriorMaturity :=
  ⟨continuing,"Innenaufwendungsersatz J10",spouses.second,.survivorOwesPool,"Ersatzpflicht nach tatsächlicher Verwendung",.yes,.stillExists .yes⟩
private def stashed (r : InteriorMaturity) : Bool :=
  r.rules.any (fun b => b.id == "interne-leistung-vor-beendigung-aufgeschoben" && b.supported)
private def returned (r : InteriorMaturity) : Bool :=
  r.rules.any (fun b => b.id == "gesetzlicher-aufschub-nach-beendigung-entfallen" && b.supported)
private def main (petitionTime : Tick) : CourtRequest :=
  ⟨"Antrag auf Ersetzung A8","Familiengericht D2","21 F 74/26",spouses.second,common.person,.known petitionTime,.yes,.yes,.yes,.no,.no,.no,.yes⟩
private def relationship : OrderConnection :=
  ⟨"Antrag auf Ersetzung A8","21 F 74/26","Beschluss CC21","21 F 74/26",.yes,.unknown,.unknown⟩
private def approval (petitionTime : Tick) : LaterApproval := {
  act := actual,initial := permission,otherParty := "Vertragspartnerin Eva Voigt",authorizedOtherRole := common.person,
  procedurallyRepresentsNecessaryPositions := .yes,outsidePartyHasThisProtectedPosition := .yes,contractEstablished := .yes,
  demand := .noneTraced .yes,allLegallyRelevantEventsKnown := .yes,courtRequest := some (main petitionTime),courtLink := some relationship
}
private def order : SubstituteOrder :=
  ⟨spouses,scope.subject,"Familiengericht D2","Beschluss CC21",.known 405,.yes,.yes⟩

theorem operative_spouse_and_proven_participant_have_distinct_rights_in_the_same_continued_mass :
    (roleRules continuing spouses.second common.person).all (·.supported) ∧
    !(roleRules continuing spouses.second onlyDecedent.person).all (·.supported) ∧
    (scope.individualRestriction common.person .disposeParticularAssetShare).supported ∧
    !(scope.individualRestriction onlyDecedent.person .disposeParticularAssetShare).supported ∧
    (scope.setOffRestriction .no).supported ∧ !(scope.setOffRestriction .yes).supported ∧
    actual.requiresConsent.established ∧
    ({actual with issue := .giftFromPool .yes}.requiresConsent).established false := by decide

theorem a_pure_claim_is_not_a_thing_and_the_report_cites_the_applicable_statutory_sentences :
    let rules := assetNotThing.ordinaryAdministration spouses.second .possession .no
    !rules.head?.any (·.supported) ∧
    (scope.ordinaryAdministration spouses.second .possession .no).head?.any (fun finding =>
      finding.supported && finding.sources.contains CommunitySoleManagement.possessionSource) ∧
    (scope.setOffRestriction .no).sources.contains CommunityAssetAdministration.jointSetOffSource := by decide

theorem a_proved_culpable_omission_is_independent_of_the_unapproved_transaction_route :
    loss.amount = 10000 ∧ loss.obligation.established ∧ omitted.amount = 10000 ∧ omitted.obligation.established ∧
    omitted.unauthorized.established false ∧
    ({omitted with causedAndAtFault := .no}.obligation).established false := by decide

theorem the_basis_for_value_replacement_is_separate_from_quantification :
    value.rule.supported ∧ value.valueRule.supported ∧
    ({value with concreteValueEstablished := .unknown}.rule).supported ∧
    openIssue ({value with concreteValueEstablished := .unknown}.valueRule).guard := by decide

theorem a_proved_end_and_an_inconsistent_status_are_handled_separately :
    stashed interior ∧
    returned {interior with c.continuedPoolStillExistsAtAssessment := .no,ended := .ended (.known 409) .yes} ∧
    (let conflict := {interior with c.continuedPoolStillExistsAtAssessment := .no,ended := .stillExists .yes};
      !stashed conflict ∧ !returned conflict ∧ hasDispute conflict.termination) := by decide

theorem a_court_order_must_match_the_petition_and_follow_its_filing :
    (((approval 401).process 390).bindsOrder order 425).established ∧
    (((approval 407).process 390).bindsOrder order 425).established false ∧
    openIssue (({approval 401 with courtLink := some {relationship with order := "Fremder Beschluss"}}.process 390).bindsOrder order 425) ∧
    openIssue (((approval 405).process 390).bindsOrder order 425) ∧
    (({approval 405 with courtLink := some {relationship with applicationPrecededOrderWithinSameTick := .yes}}.process 390).bindsOrder order 425).established := by decide

theorem actual_use_alone_can_ground_value_replacement_with_no_separate_transaction :
    let factualUse := {value with
      act.scope.subject := "Tatsächlicher Einbau von Material der Masse in private Anlage"
      act.legallyActuallyUndertaken := .no
      act.issue := .ordinary .yes}
    factualUse.act.timedManagementAffair.established ∧ factualUse.applies.established ∧ factualUse.rule.supported ∧
    factualUse.valueRule.supported ∧ ({factualUse with legallyUsedFromThisSourceForThisDestination := .no}.applies).established false := by decide

#print axioms operative_spouse_and_proven_participant_have_distinct_rights_in_the_same_continued_mass
#print axioms a_pure_claim_is_not_a_thing_and_the_report_cites_the_applicable_statutory_sentences
#print axioms a_proved_culpable_omission_is_independent_of_the_unapproved_transaction_route
#print axioms the_basis_for_value_replacement_is_separate_from_quantification
#print axioms a_proved_end_and_an_inconsistent_status_are_handled_separately
#print axioms a_court_order_must_match_the_petition_and_follow_its_filing

#print axioms actual_use_alone_can_ground_value_replacement_with_no_separate_transaction

end GermanLegalLean.Verification.IndependentContinuationGovernance
