import GermanLegalLean.Statutes.BGB.EnrichmentLiability

namespace GermanLegalLean.Verification.IndependentEnrichmentLiability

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

open EnrichmentScope EnrichmentLiability
open ProhibitedRestitution (ViolationReview)

private def checkedLoss : RecoveryReview := {recovery with enrichment := later}
private def basis : RestitutionBasis := .enrichment checkedLoss .subsequentLoss
private def receivedKey := ReceiptKey.fromBenefit result
private def pending : ActualPendency := ⟨receivedKey,"Genaue Klageschrift T24",⟨"Gerichtlicher Zustellungsnachweis K16",76,.yes⟩,73,.yes⟩
private def deficiency : DefectEvidence := ⟨receivedKey,originalGround.title,66,.yes⟩
private def laterInformed : DefectKnowledge := ⟨receivedKey,originalGround.title,payee,⟨"Zugeordnete Kenntnis vom Wegfall",70,.yes⟩,.yes,.unknown,.yes,.unknown⟩
private def pretendedEarly := {laterInformed with knew := ⟨"Kenntnis angeblich schon bei Empfang",45,.yes⟩}
private def taken : Occurrence := ⟨"Tatsächliche Annahme durch den Empfänger A14",45,.yes⟩
private def aim := "Gesetzlich überprüfte Zweckbestimmung bei tatsächlicher Annahme"
private def violated : ViolationReview :=
  ⟨⟨key,aim,payee,taken.name,45,"Fallprämisse gesetzliches Verbot",.yes⟩,
    ⟨key,aim,payee,taken.name,45,"Fallprämisse Einhaltung der guten Sitten",.no⟩⟩
private def actAgainstLaw : ViolationByAcceptance := ⟨receivedKey,taken,aim,.yes,violated⟩
private def direct : RestitutionBasis := .enrichment recovery .initialPerformance
private def initialDefect : DefectEvidence := {deficiency with grounds := "Ursprünglich tatsächlich fehlender Kaufgrund",missingFrom := 45}
private def learnedAroundReceipt : DefectKnowledge := {pretendedEarly with grounds := initialDefect.grounds}

theorem real_proceeding_and_later_knowledge_have_different_proved_starting_times :
    (basis.established 80).established ∧
    ((pending.finding basis 80).guard).established ∧
    (pending.finding basis 80).eventAt = some 73 ∧
    ((laterInformed.finding deficiency .learnedLater basis 80).guard).established ∧
    (laterInformed.finding deficiency .learnedLater basis 80).eventAt = some 70 ∧
    (laterInformed.applies deficiency .atReceipt basis 80).established false ∧
    openIssue ({pending with item.benefit.subject := "Unabhängige Forderung"}.applies basis 80) ∧
    openIssue ({laterInformed with person := "Nicht der Empfänger"}.applies deficiency .learnedLater basis 80) ∧
    ({laterInformed with positiveKnowledgeOfThatDefect := .no}.applies deficiency .learnedLater basis 80).established false := by decide

theorem the_acceptance_violation_uses_the_concrete_receiving_party_and_has_a_fictional_receipt_start :
    (actAgainstLaw.applies .statutoryProhibition direct 80).established ∧
    (actAgainstLaw.finding .statutoryProhibition direct 80).eventAt = some 45 ∧
    (actAgainstLaw.applies .goodMorals direct 80).established false ∧
    ({actAgainstLaw with thisReceiptWasByThisActualAcceptance := .no}.applies .statutoryProhibition direct 80).established false ∧
    openIssue ({actAgainstLaw with recipient.statutoryProhibition.byPerson := "Nur außenstehender Dritter"}.applies .statutoryProhibition direct 80) := by decide

theorem a_known_later_title_loss_cannot_be_replaced_by_knowledge_of_original_absence :
    (later.initial.effective result basisLostSource).established ∧
    (courtRemoved.titleEnded later.initial result 80).established ∧
    hasDispute (pretendedEarly.applies {deficiency with missingFrom := 45} .atReceipt basis 80) ∧
    (pretendedEarly.applies deficiency .atReceipt basis 80).established false := by decide

theorem knowledge_within_a_single_time_mark_requires_the_order_relevant_to_that_branch :
    openIssue (learnedAroundReceipt.applies initialDefect .atReceipt direct 80) ∧
    openIssue (learnedAroundReceipt.applies initialDefect .learnedLater direct 80) ∧
    ({learnedAroundReceipt with alreadyKnownOnReceiptWhenEventsShareTheSameTime := .yes}.applies initialDefect .atReceipt direct 80).established ∧
    ({learnedAroundReceipt with alreadyKnownOnReceiptWhenEventsShareTheSameTime := .no}.applies initialDefect .learnedLater direct 80).established ∧
    ({actAgainstLaw with accepted.atTime := 43,recipient.statutoryProhibition.atTime := 43}.applies .statutoryProhibition direct 80).established false := by decide

#print axioms real_proceeding_and_later_knowledge_have_different_proved_starting_times
#print axioms the_acceptance_violation_uses_the_concrete_receiving_party_and_has_a_fictional_receipt_start
#print axioms a_known_later_title_loss_cannot_be_replaced_by_knowledge_of_original_absence
#print axioms knowledge_within_a_single_time_mark_requires_the_order_relevant_to_that_branch

end GermanLegalLean.Verification.IndependentEnrichmentLiability
