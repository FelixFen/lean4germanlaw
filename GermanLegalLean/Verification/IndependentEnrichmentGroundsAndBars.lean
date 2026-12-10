import GermanLegalLean.Statutes.BGB.EnrichmentDefences

namespace GermanLegalLean.Verification.IndependentEnrichmentGroundsAndBars

open GermanLegalLean.BGB

open EnrichmentClaims EnrichmentDefences
open SuretyAgreement (PrincipalKey)
open PerformanceBreach (Occurrence)

private def person := "Regina Henschel"
private def payee := "Jakob Streit"
private def key : BenefitKey := ⟨"Abwicklung U17","Geldbetrag aus Gutschrift G18",person,payee⟩
private def debt : PrincipalKey := ⟨"Zahlungsverbindlichkeit R19","Werkvertragsakte V1",payee,person⟩
private def act : Occurrence := ⟨"Bewirkte Überweisung R22",44,.yes⟩
private def result : Benefit := ⟨key,.money "EUR" (.found 27500),⟨"Tatsächliche Gutschrift G18",45,.yes⟩,.yes,.yes⟩
private def attribution : EnrichmentClaims.Performance := ⟨key,act,person,payee,.yes,.yes,.unknown⟩
private def absentGround : InitialGround := ⟨key,"",45,.no⟩
private def originalGround : InitialGround := ⟨key,"Rechtlicher Erwerbstitel V11",45,.yes⟩
private def claim : Review := ⟨result,.actOfPerformance attribution,absentGround,none,none⟩
private def courtRemoved : GroundLoss := ⟨key,originalGround.title,⟨"Aufhebung des genau zugeordneten Rechtsgrundes",66,.yes⟩,.yes,.unknown,.no⟩
private def later : Review := {claim with initial := originalGround,groundLoss := some courtRemoved}
private def purpose := "Fortführung der gemeinsam geplanten Produktionslinie"
private def agreement : AgreedPurpose := ⟨key,purpose,⟨"Beiderseitige Zweckvereinbarung P4",38,.yes⟩,.yes,.yes,.unknown⟩
private def boundary : PurposeResult := ⟨key,purpose,⟨"Rechtlich festgestellter Misserfolg M42",71,.yes⟩,.yes,.unknown⟩
private def purposeClaim : Review := {claim with agreedPurpose := some (agreement,boundary)}
private def link : DebtRelation := ⟨key,debt,act,.yes⟩
private def fulfilled : Fulfillment := ⟨link,.yes⟩
private def dueEarlier : EarlyPerformance := ⟨debt,.no,.found 40,.unknown⟩
private def legalDefence : ClaimDefence := ⟨debt,44,.yes,.permanent .yes⟩
private def limitation : LimitationSatisfaction := ⟨link,.performance,⟨debt,act.name,44,.no⟩,.yes⟩
private def knew : KnowledgeAtPerformance := ⟨key,debt,person,44,.yes,.yes⟩
private def ethics : EthicalReview := ⟨key,debt,44,.no,.no⟩
private def obstacle : InitialImpossibility := ⟨key,purpose,.no,44,.no⟩
private def sabotage : Interference := ⟨key,purpose,⟨"Einstellung der eigenen Handlungen A17",62,.yes⟩,
  person,.no,.no,.unknown,.unknown⟩
private def recovery : RecoveryReview := ⟨claim,fulfilled,legalDefence,limitation,dueEarlier,
  {knew with actuallyKnewThereWasNoDuty := .no},ethics,obstacle,sabotage⟩
private def periodic : RecoveryReview := {recovery with enrichment := {claim with initial := originalGround}}
private def actualCancellation := {sabotage with actuallyPreventsTheSpecificLegalPurpose := .yes,violatesGoodFaithInThisRelation := .yes}
private def acknowledgmentAct : Occurrence := ⟨"Vertraglich beurkundetes Anerkenntnis Q51",48,.yes⟩
private def acknowledgmentKey : BenefitKey := {key with subject := "Vertraglich anerkannte Rechtsposition Q51"}
private def acknowledgmentResult : Benefit := ⟨acknowledgmentKey,.legalPosition,acknowledgmentAct,.yes,.yes⟩
private def recognition : Acknowledgment := ⟨acknowledgmentKey,debt,.existingRelationship,acknowledgmentAct,.yes,.yes,.yes,.yes⟩
private def acknowledged : Review := ⟨acknowledgmentResult,.contractualAcknowledgment recognition,
  ⟨acknowledgmentKey,"",48,.no⟩,none,none⟩
private def ackBar : LimitationSatisfaction := ⟨⟨acknowledgmentKey,debt,acknowledgmentAct,.yes⟩,.contractualAcknowledgement,⟨debt,acknowledgmentAct.name,48,.yes⟩,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem an_initial_unjust_benefit_depends_on_the_real_receipt_and_its_specific_source :
    (claim.initialPerformance 80).established ∧
    (claim.initialNonPerformance 80).established false ∧
    ({claim with attribution := .otherwiseAcquired key .yes .yes}.initialNonPerformance 80).established ∧
    ({claim with attribution := .otherwiseAcquired key .no .yes}.initialNonPerformance 80).established false ∧
    ({claim with benefit.received.established := .no,benefit.actuallyGainedTheIdentifiedBenefit := .no}.initialPerformance 80).established false ∧
    hasDispute ({claim with benefit.received.established := .no}.initialPerformance 80) ∧
    hasDispute ({claim with benefit.kind := .money "EUR" (.found 0)}.initialPerformance 80) ∧
    openIssue ({claim with initial.effectiveLegalGroundEstablished := .unknown}.initialPerformance 80) ∧
    openIssue ({claim with attribution := .actOfPerformance {attribution with key.claimant := "Fremder Leistender"}}.initialPerformance 80) := by decide

theorem ending_one_origin_does_not_establish_recovery_if_another_ground_still_applies :
    (later.subsequentLoss 80).established ∧
    (later.initialPerformance 80).established false ∧
    (later.subsequentLoss 50).established false ∧
    (courtRemoved.titleEnded originalGround result 80).established ∧
    ({later with groundLoss := some {courtRemoved with effectiveAlternativeGroundStillCoversBenefit := .yes}}.subsequentLoss 80).established false ∧
    openIssue ({later with groundLoss := some {courtRemoved with effectiveAlternativeGroundStillCoversBenefit := .unknown}}.subsequentLoss 80) ∧
    openIssue ({later with groundLoss := some {courtRemoved with title := "Fremde Rechtsgrundakte"}}.subsequentLoss 80) := by decide

theorem a_contractual_acknowledgment_of_either_type_is_distinct_from_the_limitation_exception :
    (acknowledged.initialPerformance 80).established ∧
    ({acknowledged with attribution := .contractualAcknowledgment {recognition with statement := .noExistingRelationship}}.initialPerformance 80).established ∧
    ({acknowledged with attribution := .contractualAcknowledgment {recognition with contractualRecognitionActuallyAgreed := .no}}.initialPerformance 80).established false ∧
    (ackBar.barsRecovery acknowledged 80).established ∧
    (ackBar.barsRecovery {acknowledged with attribution := .contractualAcknowledgment {recognition with statement := .noExistingRelationship}} 80).established false := by decide

theorem the_persistent_defense_and_the_early_payment_questions_use_the_same_performance :
    (periodic.recovery .permanentDefence 80).established ∧
    ({periodic with defence.kind := .temporary .yes}.recovery .permanentDefence 80).established false ∧
    openIssue ({periodic with defence.examinedAt := 54}.recovery .permanentDefence 80) ∧
    openIssue ({periodic with defence.debt.creditor := "Fremder Gläubiger"}.recovery .permanentDefence 80) ∧
    ({dueEarlier with owedAlreadyWhenPerformed := .yes,dueAt := .found 70}.recoveryBar fulfilled claim 80).established ∧
    ({dueEarlier with owedAlreadyWhenPerformed := .yes,dueAt := .found 70}.interestBar fulfilled claim 80).established ∧
    ({dueEarlier with owedAlreadyWhenPerformed := .no,dueAt := .found 70}.recoveryBar fulfilled claim 80).established false ∧
    openIssue ({dueEarlier with owedAlreadyWhenPerformed := .yes,dueAt := .found 44}.recoveryBar fulfilled claim 80) := by decide

theorem positive_knowledge_and_ethical_paths_presuppose_a_purpose_but_not_a_real_debt :
    (recovery.recovery .initialPerformance 80).established ∧
    (knew.established fulfilled claim 80).established ∧
    ({recovery with knowledge := knew}.recovery .initialPerformance 80).established false ∧
    openIssue ({recovery with knowledge := {knew with examinedAt := 70}}.recovery .initialPerformance 80) ∧
    ({recovery with knowledge := {knew with actuallyKnewThereWasNoDuty := .unknown},ethical.performanceMetSpecificMoralDuty := .yes}.recovery .initialPerformance 80).established false ∧
    ({recovery with ethical.performanceMetSpecificDecencyConsideration := .yes}.recovery .initialPerformance 80).established false ∧
    (knew.established {fulfilled with madeToFulfilThisObligation := .no} claim 80).established false := by decide

theorem purpose_failure_only_depends_on_the_documented_agreement_and_specific_interference :
    (purposeClaim.failedPurpose 80).established ∧
    ({purposeClaim with agreedPurpose := some ({agreement with establishedInTheLegalTransaction := .no},boundary)}.failedPurpose 80).established false ∧
    openIssue ({purposeClaim with agreedPurpose := some (agreement,{boundary with failedAfterPerformance := .unknown})}.failedPurpose 80) ∧
    ({recovery with enrichment := purposeClaim}.recovery .failedPurpose 80).established ∧
    ({recovery with enrichment := purposeClaim,interference := actualCancellation}.recovery .failedPurpose 80).established false ∧
    ({recovery with enrichment := purposeClaim,interference := actualCancellation}.recovery .initialPerformance 80).established ∧
    ({recovery with enrichment := purposeClaim,interference := {actualCancellation with violatesGoodFaithInThisRelation := .no}}.recovery .failedPurpose 80).established ∧
    ({obstacle with actuallyImpossibleAtStart := .yes,performerKnewTheImpossibilityAtThatTime := .yes}.bars purposeClaim 80).established ∧
    ({obstacle with actuallyImpossibleAtStart := .yes}.bars purposeClaim 80).established false := by decide

private def bothExpired : RecoveryReview := {
  periodic with
  defence.kind := .limitation
  limitation.expiry.expired := .yes
}

theorem exact_expiry_is_a_shared_timed_fact_and_section_214_displaces_the_recovery :
    (bothExpired.candidate .permanentDefence 80).established ∧
    (bothExpired.limitation.barsRecovery bothExpired.enrichment 80).established ∧
    (bothExpired.recovery .permanentDefence 80).established false ∧
    ({bothExpired with limitation.expiry.expired := .no}.candidate .permanentDefence 80).established false ∧
    ({bothExpired with limitation.expiry.expired := .no}.limitation.barsRecovery bothExpired.enrichment 80).established false ∧
    openIssue ({bothExpired with limitation.expiry.assessedAt := 62}.recovery .permanentDefence 80) ∧
    openIssue ({bothExpired with limitation.expiry.actName := "Fremde Überweisung am selben Tag"}.recovery .permanentDefence 80) ∧
    hasDispute ({bothExpired with limitation.expiry.expired := .disputed}.recovery .permanentDefence 80) := by decide

#print axioms an_initial_unjust_benefit_depends_on_the_real_receipt_and_its_specific_source
#print axioms ending_one_origin_does_not_establish_recovery_if_another_ground_still_applies
#print axioms a_contractual_acknowledgment_of_either_type_is_distinct_from_the_limitation_exception
#print axioms the_persistent_defense_and_the_early_payment_questions_use_the_same_performance
#print axioms positive_knowledge_and_ethical_paths_presuppose_a_purpose_but_not_a_real_debt
#print axioms purpose_failure_only_depends_on_the_documented_agreement_and_specific_interference
#print axioms exact_expiry_is_a_shared_timed_fact_and_section_214_displaces_the_recovery

end GermanLegalLean.Verification.IndependentEnrichmentGroundsAndBars
