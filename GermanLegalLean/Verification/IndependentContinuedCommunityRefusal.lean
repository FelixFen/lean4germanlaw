import GermanLegalLean.Statutes.BGB.ContinuedCommunityRefusal

namespace GermanLegalLean.Verification.IndependentContinuedCommunityRefusal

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
private def legalDeclaration : CourtDeclaration :=
  ⟨spouses.second,lost.estateId,"Nachlassgericht M",.courtRecord .yes,.known 405,
    .yes,.personally .yes,.yes,.unknown,.unknown⟩
private def refusal : RefusalReview :=
  ⟨reviewedWithLaw,timeEvidence,.none .yes,.refusal legalDeclaration .yes⟩
private def protests : RefusalChallenge :=
  ⟨{legalDeclaration with delivered := .known 418},.refusal,405,.learnedGround (.known 410),.yes,
    ⟨410,435,.sixWeeks,.yes,.no,none,.unknown⟩,.no,832,.yes⟩
private def protestFile : ChallengeFile := .challenged protests
private def incompleteMerits : ChallengeFile := .challenged {protests with reasonLegallyRelevant := .unknown}
private def inspection : ChallengeInspection := ⟨lost.estateId,"Frau Rosa Saal",.known 419,.yes⟩
private def notice : ChallengeNotice := ⟨lost.estateId,onlyDecedent.person,.yes⟩
private def earlierAct : PriorAct := ⟨lost.estateId,spouses.second,"Unaufschiebbare Sicherung S6",.known 398,.yes,.yes⟩
private def originalUnexercised : RefusalReview := {refusal with original := .none .yes}
private def heir : InheritedRefusalRight :=
  ⟨originalUnexercised,"Siegfried Lenz","Nachlass des Überlebenden L81",.known 408,.yes,.yes,423,.yes,1/3,.yes,
    {legalDeclaration with person := "Siegfried Lenz",delivered := .known 419},1/3⟩

theorem individual_right_is_timed_by_the_specific_date_and_no_actual_acceptance :
    timeEvidence.starts reviewedWithLaw = some 381 ∧
    timeEvidence.nominal reviewedWithLaw = some .sixWeeks ∧
    ({timeEvidence with deceasedDomiciledOnlyAbroad := .yes,stayAt := none}.nominal reviewedWithLaw) = some .sixMonths ∧
    ({timeEvidence with stayAt := some 373}.nominal reviewedWithLaw) = none ∧
    (refusal.timely 412).established ∧ (refusal.timely 413).established false ∧
    (refusal.originalRefusal).established ∧
    ({refusal with acceptance := .confirmed (.known 388) .yes}.originalRefusal).established false ∧
    openIssue ({refusal with acceptance := .unknown}.originalRefusal) ∧
    originalUnexercised.deemedAcceptance.established := by decide

private def priorCareOrder : CareApprovalOrder :=
  ⟨"Betreuungsgericht R","Beschluss vor Entgegennahme B31",.known 401,.known 403,.prior,.yes,.yes,.yes⟩
private def validCarerDeclaration : CourtDeclaration :=
  {legalDeclaration with representation := .carer "Betreuerin R" .yes (some priorCareOrder)}

theorem the_proper_court_actual_role_form_and_unconditional_whole_declaration_are_independent :
    refusal.originalRefusal.established ∧
    ({refusal with original := .refusal {legalDeclaration with textForm := .electronicSimple} .yes}.originalRefusal).established false ∧
    ({refusal with original := .refusal {legalDeclaration with declaredWithoutConditionOrTime := .no} .yes}.originalRefusal).established false ∧
    ({refusal with original := .refusal legalDeclaration .no}.originalRefusal).established false ∧
    openIssue ({refusal with original := .refusal {legalDeclaration with estate := "Andere Nachlassakte"} .yes}.originalRefusal) ∧
    openIssue ({refusal with original := .refusal {legalDeclaration with representation := .carer "Betreuerin R" .yes none} .yes}.originalRefusal) ∧
    ({refusal with original := .refusal validCarerDeclaration .yes}.originalRefusal).established := by decide

theorem refusal_changes_just_the_community_share_reverting_to_section_1482_while_valid_challenge_removes_refusal :
    (refusal.finalRefusal (.none .yes)).established ∧
    (reviewedWithLaw.ordinary (refusal.finalRefusal (.none .yes))).established ∧
    (reviewedWithLaw.continued (refusal.finalRefusal (.none .yes))).established false ∧
    (protests.applies refusal).established ∧
    (refusal.finalRefusal protestFile).established false ∧
    (reviewedWithLaw.continued (refusal.finalRefusal protestFile)).established ∧
    openIssue (reviewedWithLaw.ordinary (refusal.finalRefusal .unknown)) := by decide

theorem the_inherited_part_only_reaches_the_specifically_proved_person_and_fraction_with_its_minimum_date :
    heir.entitled.established ∧ heir.minimumBoundary.established ∧ heir.fractionEffective.established ∧
    ({heir with statement.delivered := .known 424}.fractionEffective).established false ∧
    ({heir with declaredFraction := 1/4}.fractionEffective).established false ∧
    ({heir with current := refusal,originalRightUnexercisedAtDeath := .no}.entitled).established false ∧
    openIssue ({heir with current := refusal}.entitled) ∧ hasDispute ({heir with current := refusal}.entitled) :=
  by decide

theorem actual_protective_interim_acts_need_real_chronology_and_legal_character :
    (earlierAct.rule (.disposition .yes) refusal (.none .yes)).supported ∧
    !(earlierAct.rule (.disposition .no) refusal (.none .yes)).supported ∧
    (earlierAct.rule (.management .yes) refusal (.none .yes)).supported ∧
    (earlierAct.rule (.towardFormer .yes) refusal (.none .yes)).supported ∧
    !({earlierAct with occurred := .known 408}.rule (.management .yes) refusal (.none .yes)).supported := by decide

theorem inspection_of_the_concrete_statement_does_not_require_proved_merits :
    (inspection.rule refusal protestFile).supported ∧
    (notice.rule refusal protestFile).supported ∧
    (inspection.rule refusal incompleteMerits).supported ∧
    !(notice.rule refusal incompleteMerits).supported ∧
    !({inspection with credibleLegalInterestInTheRecognizedProceeding := .no}.rule refusal incompleteMerits).supported ∧
    !({inspection with asked := .known 417}.rule refusal protestFile).supported := by decide

#print axioms individual_right_is_timed_by_the_specific_date_and_no_actual_acceptance
#print axioms the_proper_court_actual_role_form_and_unconditional_whole_declaration_are_independent
#print axioms refusal_changes_just_the_community_share_reverting_to_section_1482_while_valid_challenge_removes_refusal
#print axioms the_inherited_part_only_reaches_the_specifically_proved_person_and_fraction_with_its_minimum_date
#print axioms actual_protective_interim_acts_need_real_chronology_and_legal_character
#print axioms inspection_of_the_concrete_statement_does_not_require_proved_merits

private def subsequentCourtOrder : CareApprovalOrder :=
  ⟨"Betreuungsgericht R","Späterer Beschluss R8",.known 415,.known 420,.subsequent (.known 403),.yes,.yes,.yes⟩
private def laterApproved : CourtDeclaration :=
  {legalDeclaration with representation := .carer "Betreuerin R" .yes (some subsequentCourtOrder)}
private def protectedCalendar : CalendarLimit :=
  {timeFrame with extensionRequired := .yes,firstAfterProtectedEnd := some 425,protectedEndEstablished := .yes}
private def subsequentReview : RefusalReview :=
  {refusal with clock.calendar := protectedCalendar,original := .refusal laterApproved .yes}
private def interveningBindingAcceptance : RefusalReview :=
  {subsequentReview with acceptance := .confirmed (.known 409) .yes}

theorem subsequent_approval_requires_legal_time_protection_and_takes_effect_at_finality :
    subsequentReview.originalRefusal.established ∧
    subsequentReview.recordedRefusalTime (.none .yes) = some 420 ∧
    (subsequentReview.alreadyRefused 419).established false ∧
    (subsequentReview.alreadyRefused 420).established ∧
    ({subsequentReview with clock.calendar := timeFrame}.originalRefusal).established false ∧
    openIssue ({subsequentReview with clock.calendar.protectedEndEstablished := .unknown}.originalRefusal) := by decide

theorem a_binding_acceptance_between_declaration_and_final_approval_blocks_refusal :
    (interveningBindingAcceptance.acceptance.byTime 409).established ∧
    interveningBindingAcceptance.originalRefusal.established false ∧
    interveningBindingAcceptance.recordedRefusalTime (.none .yes) = none := by decide

#print axioms subsequent_approval_requires_legal_time_protection_and_takes_effect_at_finality
#print axioms a_binding_acceptance_between_declaration_and_final_approval_blocks_refusal

end GermanLegalLean.Verification.IndependentContinuedCommunityRefusal
