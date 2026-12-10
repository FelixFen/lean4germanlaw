import GermanLegalLean.Statutes.BGB.EnrichmentReleaseAndGift

namespace GermanLegalLean.Verification.IndependentEnrichmentRelease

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

open EnrichmentScope EnrichmentReleaseAndGift

private def boundLoan : UndertakingScope := ⟨debt,acknowledgmentKey,48,.yes⟩
private def undertaking : UndertakingWithoutBasis := ⟨acknowledged,debt,acknowledgmentAct,boundLoan,.yes⟩
private def limitationFrame : ClaimToBeFreed :=
  ⟨debt,⟨"Anspruch auf Freistellung von genau R19","Freistellungsakte U72",person,payee⟩,80,.yes,.yes⟩
private def otherDebt : PrincipalKey := {debt with obligation := "Andere in derselben Urkunde übernommene Schuld R20"}
private def otherAcknowledgmentKey : BenefitKey := {acknowledgmentKey with subject := "Eigenständige Rechtsposition R20 aus derselben Urkunde"}
private def otherResult : Benefit := {acknowledgmentResult with key := otherAcknowledgmentKey}
private def otherRecognition : Acknowledgment := {recognition with key := otherAcknowledgmentKey, acknowledgedDebt := otherDebt}
private def supportedBasis : InitialGround := ⟨otherAcknowledgmentKey,"Belegter selbständiger Rechtsgrund R20",48,.yes⟩
private def legallySupported : Review := ⟨otherResult,.contractualAcknowledgment otherRecognition,supportedBasis,none,none⟩
private def otherUndertaking : UndertakingWithoutBasis :=
  ⟨legallySupported,otherDebt,acknowledgmentAct,⟨otherDebt,otherAcknowledgmentKey,48,.yes⟩,.yes⟩
private def donee := "Berta Maten"
private def actualGift : Occurrence := ⟨"Unentgeltliche Überweisung Z42 an eine weitere Person",54,.yes⟩
private def gifted : Benefit := ⟨⟨actualGift.name,"Gutschrift der Schenkung Z42",person,donee⟩,.money "EUR" (.found 8000),
  ⟨"Tatsächlich erlangte Gutschrift der Schenkung",56,.yes⟩,.yes,.yes⟩
private def transferredToDonee : GratuitousGift := ⟨key,actualGift,gifted,.yes,.yes,.unknown⟩
private def basis : RestitutionBasis := .enrichment recovery .initialPerformance
private def fullAtAssessment : BalanceAtReview := ⟨key,80,.yes,.yes,.full⟩
private def afterAtAssessment : BalanceAtReview := {fullAtAssessment with remains := .amount "EUR" 21500}
private def releaseAfterGift : GiftRelief :=
  ⟨key,actualGift.name,gifted.key,80,fullAtAssessment,afterAtAssessment,.yes⟩
private def amountAtAssessment : Valuation := ⟨key,"EUR",⟨"Vollwert des tatsächlich erlangten Geldes",80,.yes⟩,80,.found 27500,.yes⟩
private def equalAmount (d : Obligations.Datum Nat) (amount : Nat) : Bool :=
  match d with | .found number => number == amount | _ => false

theorem the_refusal_is_separate_from_limitation_of_the_exact_release_obligation :
    (undertaking.refusal 80).established ∧
    (limitationFrame.refusalDespiteLimitation undertaking 80).established ∧
    ({limitationFrame with claimIsTimeBarred := .no}.refusalDespiteLimitation undertaking 80).established false ∧
    openIssue ({limitationFrame with fromObligation := otherDebt}.refusalDespiteLimitation undertaking 80) ∧
    ({undertaking with incurredThisSpecificUndertaking := .no}.refusal 80).established false ∧
    openIssue ({undertaking with undertaking.name := "Ein nicht zugeordneter Akt"}.refusal 80) := by decide

theorem the_baseless_item_of_the_joint_act_cannot_license_the_other_independently_based_obligation :
    (legallySupported.initial.effective legallySupported.benefit refusalSource).established ∧
    (otherUndertaking.refusal 80).established false ∧
    openIssue ({undertaking with obligation := otherDebt}.refusal 80) ∧
    openIssue ({undertaking with bound.atTime := 47}.refusal 80) := by decide

theorem the_gifted_sum_and_only_the_causally_displaced_part_limit_the_comparative_measure :
    equalAmount (releaseAfterGift.monetaryExtent transferredToDonee basis amountAtAssessment 80) 6000 ∧
    equalAmount ({releaseAfterGift with afterThisGift := fullAtAssessment}.monetaryExtent transferredToDonee basis amountAtAssessment 80) 0 ∧
    (releaseAfterGift.applies {transferredToDonee with gratuitous := .no} basis 80).established false ∧
    openIssue ({releaseAfterGift with gifted.subject := "Fremde Gutschrift"}.applies transferredToDonee basis 80) ∧
    (releaseAfterGift.applies {transferredToDonee with made.atTime := 42} basis 80).established false ∧
    (releaseAfterGift.asFromClaimant transferredToDonee basis amountAtAssessment 80 .unknown).any (fun finding =>
      finding.guard.established && finding.outcome.actualDonor == payee &&
      finding.outcome.claimantAsHypotheticalProviderWithoutLegalGround == person &&
      finding.outcome.giftRecipient == donee && finding.outcome.scopeBeforeRecipientDefences == .monetaryCeiling 6000) := by decide

private def recipientAtReview : BalanceAtReview := ⟨gifted.key,80,.yes,.yes,.full⟩
private def recipientExtent (balance : BalanceAtReview) : Obligations.Datum Nat :=
  releaseAfterGift.recipientMonetaryExtent transferredToDonee basis amountAtAssessment balance 80
private def amountOpen (balance : Obligations.Datum Nat) : Bool :=
  match balance with | .unknown => true | _ => false

theorem recipients_own_residual_enrichment_is_independent_of_the_comparative_ceiling :
    equalAmount (recipientExtent recipientAtReview) 6000 ∧
    equalAmount (recipientExtent {recipientAtReview with remains := .amount "EUR" 3400}) 3400 ∧
    equalAmount (recipientExtent {recipientAtReview with remains := .exhausted}) 0 ∧
    amountOpen (recipientExtent {recipientAtReview with item := key}) ∧
    amountOpen (recipientExtent {recipientAtReview with determinedAt := 56}) ∧
    amountOpen (recipientExtent {recipientAtReview with entireRelevantBalanceAccountedFor := .unknown}) :=
  by decide

#print axioms the_refusal_is_separate_from_limitation_of_the_exact_release_obligation
#print axioms the_baseless_item_of_the_joint_act_cannot_license_the_other_independently_based_obligation
#print axioms the_gifted_sum_and_only_the_causally_displaced_part_limit_the_comparative_measure
#print axioms recipients_own_residual_enrichment_is_independent_of_the_comparative_ceiling

end GermanLegalLean.Verification.IndependentEnrichmentRelease
