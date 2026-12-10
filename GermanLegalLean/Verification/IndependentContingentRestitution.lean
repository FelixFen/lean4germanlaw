import GermanLegalLean.Statutes.BGB.ContingentRestitution

namespace GermanLegalLean.Verification.IndependentContingentRestitution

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

open EnrichmentScope EnrichmentLiability ContingentRestitution

private def checkedLoss : RecoveryReview := {recovery with enrichment := later}
private def basis : RestitutionBasis := .enrichment checkedLoss .subsequentLoss
private def receivedKey := ReceiptKey.fromBenefit result
private def direct : RestitutionBasis := .enrichment recovery .initialPerformance

private def purposeBasis : RestitutionBasis := .enrichment {recovery with enrichment := purposeClaim} .failedPurpose
private def riskAccepted : Occurrence := ⟨"Belegte gemeinsame Unsicherheitsannahme im Rechtsgeschäft",40,.yes⟩
private def conditionalPurpose : ContingentRecovery := ⟨receivedKey,.purpose purpose,riskAccepted,.yes,.yes⟩
private def conditionalGround : ContingentRecovery := ⟨receivedKey,.legalGround originalGround.title,riskAccepted,.yes,.yes⟩
private def knowledgeOfPurpose : OutcomeKnowledge := ⟨receivedKey,.purpose purpose,payee,⟨"Tatsächlich erstmals vom verfehlten Erfolg erfahren",74,.yes⟩,.yes,.yes⟩
private def leaseAmount : Benefit := ⟨⟨"Bestimmte Nutzung A81","Nutzungsertrag aus genau dem Erlangten",person,payee⟩,
  .money "EUR" (.found 10000),⟨"Gezogener Zinsvorteil für konkrete Nutzung",59,.yes⟩,.yes,.yes⟩
private def earned : FurtherBenefit := ⟨key,leaseAmount,.yield "Tatsächlich erlangte konkrete Verzinsung des Betrags" .yes⟩
private def remainingAtKnowledge : BalanceAtReview := ⟨leaseAmount.key,74,.yes,.yes,.amount "EUR" 6000⟩
private def value : Valuation := ⟨leaseAmount.key,"EUR",⟨"Vollwert der konkreten Nutzung am Kenntnistag",74,.yes⟩,74,.found 10000,.yes⟩

theorem contractual_uncertainty_is_assessed_on_the_documented_performance_and_its_specific_outcome :
    (conditionalPurpose.applies purposeBasis 80).established ∧
    (conditionalPurpose.liability purposeBasis 80).eventAt = some 45 ∧
    (conditionalGround.applies basis 80).established ∧
    ({conditionalPurpose with anticipatedUncertaintyOrPossibleLoss := .no}.applies purposeBasis 80).established false ∧
    ({conditionalPurpose with termsEstablished.atTime := 49}.applies purposeBasis 80).established false ∧
    openIssue ({conditionalPurpose with concerns := .purpose "Fremde Zweckbestimmung"}.applies purposeBasis 80) := by decide

theorem later_knowledge_of_the_actual_outcome_governs_interest_and_preexisting_yields :
    (knowledgeOfPurpose.interestFrom conditionalPurpose purposeBasis 80).guard.established ∧
    (knowledgeOfPurpose.interestFrom conditionalPurpose purposeBasis 80).eventAt = some 74 ∧
    ({knowledgeOfPurpose with learned.atTime := 62}.interestFrom conditionalPurpose purposeBasis 80).guard.established false ∧
    openIssue ({knowledgeOfPurpose with outcome := .legalGround originalGround.title}.interestFrom conditionalPurpose purposeBasis 80).guard ∧
    (knowledgeOfPurpose.yieldLimit conditionalPurpose purposeBasis earned remainingAtKnowledge value 80).established ∧
    openIssue (knowledgeOfPurpose.yieldLimit conditionalPurpose purposeBasis earned {remainingAtKnowledge with determinedAt := 80} value 80) ∧
    (knowledgeOfPurpose.yieldLimit conditionalPurpose purposeBasis {earned with acquired.received.atTime := 77} remainingAtKnowledge value 80).established false := by decide

theorem the_initial_absence_of_a_title_cannot_support_the_contingent_loss_branch :
    (direct.established 80).established ∧
    (claim.initial.effective claim.benefit performanceSource).established false ∧
    (later.initial.effective later.benefit basisLostSource).established ∧
    openIssue (conditionalGround.applies direct 80) ∧
    (conditionalGround.applies basis 80).established := by decide

#print axioms contractual_uncertainty_is_assessed_on_the_documented_performance_and_its_specific_outcome
#print axioms later_knowledge_of_the_actual_outcome_governs_interest_and_preexisting_yields
#print axioms the_initial_absence_of_a_title_cannot_support_the_contingent_loss_branch

end GermanLegalLean.Verification.IndependentContingentRestitution
