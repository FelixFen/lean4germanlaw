import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.Verification.IndependentTortRestitution

open GermanLegalLean.BGB

open TortFoundations TortSpecialGrounds TortAccountability TortEquitableCompensation
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def at150 : Tick := 150
private def conducted : Occurrence := ⟨"Tatsächlich geprüfter Eigentumseingriff E35",102,.yes⟩
private def key : IncidentKey :=
  ⟨"Ersatzprüfung P72",conducted.name,"Rudolf Heilmann","Inga Winter","Betroffenes Stück K14"⟩
private def harm : Harm :=
  ⟨key,conducted,⟨"Kausal zugeordneter Schaden S14",108,.yes⟩,.yes,.yes,.yes⟩
private def injury : RightInjury := ⟨key,.property,⟨"Rechtswidrige Schädigung am Stück K14",105,.yes⟩,.yes,.yes,.yes,.yes,.yes⟩
private def ground : TortGround := .right harm injury ⟨key,.right .property,102,.no,.no⟩
private def responsibility : Accountability :=
  ⟨⟨key,102,.no,.no,.no⟩,.disproved .yes,⟨key,102,.found 6,.unknown,.unknown⟩⟩

open TortMultipleDebtors TortPropertyDamage TortRestitutionAfterLimitation
open TortOrganizationalLiability
open EnrichmentClaims (Benefit BenefitKey)

private def adult := {responsibility with minor.completedYearsOfAge := .found 45}
private def tort : TortGround := .right harm injury ⟨key,.right .property,102,.no,.yes⟩
private def establishedTort : LiabilityPosition := .ordinary tort adult at150

private def moneyGain : Benefit :=
  ⟨⟨key.incident,"Die aus der unerlaubten Handlung konkret gezogenen 3.800 Cent",key.injured,key.responsible⟩,
   .money "EUR" (.found 3800),⟨"Tatsächlicher Zufluss des Vorteils",109,.yes⟩,.yes,.yes⟩
private def gain : TortGain := ⟨.ordinary tort adult,moneyGain,.yes,.yes⟩
private def originalExpired : DamageClaimLimitation := ⟨.fromHarm harm,conducted.name,key.responsible,at150,.yes⟩
private def fromAccrual : RestitutionDeadline :=
  ⟨moneyGain.key,.accrual ⟨"Rechtlich feststehende Entstehung",112,.yes⟩ .yes,.found 165,.yes⟩
private def ultimate : RestitutionDeadline := ⟨moneyGain.key,.wrong,.found 191,.yes⟩
private def deadlineReview : SurvivingRestitution := ⟨gain,originalExpired,fromAccrual,ultimate⟩
private def unknownIssue (g : Guard) : Bool := !g.established && !g.established false

theorem properly_determined_ten_and_thirty_year_limitation_guards_are_independent :
    (deadlineReview.current at150).established ∧
    ({deadlineReview with ordinaryPeriod.firstBarredAt := .found 150}.current at150).established false ∧
    ({deadlineReview with absolutePeriod.firstBarredAt := .found 150, ordinaryPeriod.firstBarredAt := .unknown}.current at150).established false ∧
    unknownIssue ({deadlineReview with ordinaryPeriod.firstBarredAt := .unknown}.current at150) ∧
    unknownIssue ({deadlineReview with damageLimitation.cause := "Fremde unerlaubte Handlung"}.current at150) ∧
    ({deadlineReview with gain.gainWasAtThisInjuredPersonsExpense := .no}.current at150).established false := by decide

private def uncertainBoundaries : SurvivingRestitution where
  gain := gain
  damageLimitation := originalExpired
  ordinaryPeriod := {fromAccrual with firstBarredAt := .found 141, legallyDeterminedForThisTrigger := .no}
  absolutePeriod := {ultimate with firstBarredAt := .found 148, legallyDeterminedForThisTrigger := .no}

theorem two_rejected_boundaries_leave_the_after_limitation_claim_open :
    unknownIssue (uncertainBoundaries.ordinaryPeriod.expired gain at150 true) ∧
    unknownIssue (uncertainBoundaries.absolutePeriod.expired gain at150 false) ∧
    unknownIssue (uncertainBoundaries.current at150) ∧
    (uncertainBoundaries.afterDamageLimitation at150).established := by decide

private def employer := "Rhein-Venn Anlageverwaltung"
private def duty : DutyKey := ⟨key,employer,"Bearbeitung von Beschädigungsakten im Auftrag",conducted.atTime⟩
private def task : AssignedTask := ⟨duty,duty.assignedDuty,⟨"Vorherige Bestellung zur Durchführung",93,.yes⟩,.yes,.yes,.yes⟩
private def assignmentCare : AssignmentCare := ⟨duty,.no,⟨.no,.unknown⟩,⟨.no,.unknown⟩⟩
private def vicarious : LiabilityPosition := .assignedTask task assignmentCare ⟨duty,.no⟩ harm at150
private def legalGain : Benefit :=
  ⟨⟨key.incident,"Als Rechtsposition erlangte Forderung L21",key.injured,employer⟩,
   .legalPosition,⟨"Tatsächlich erworbene Forderung",110,.yes⟩,.yes,.yes⟩
private def employerHeldDemand : AcquiredDemand :=
  ⟨⟨.independentlyAssessed vicarious conducted .yes,legalGain,.yes,.yes⟩,legalGain.key.subject,employer,key.injured,.yes,.yes,.actedPersonally⟩
private def underlyingRemoval : RemovalLimitation :=
  ⟨legalGain.key.subject,key.injured,employer,at150,.yes⟩

private def ownLegalGain : Benefit := {legalGain with key.recipient := key.responsible}
private def personallyAcquired : AcquiredDemand :=
  ⟨⟨.ordinary tort adult,ownLegalGain,.yes,.yes⟩,ownLegalGain.key.subject,key.responsible,key.injured,.yes,.yes,.actedPersonally⟩
private def ownRemoval := {underlyingRemoval with defendant := key.responsible}

theorem vicarious_liability_does_not_prove_the_acquirers_own_act_but_bound_participation_can :
    vicarious.harmCausedBy ≠ employer ∧ vicarious.responsibility.established ∧
    (employerHeldDemand.mayWithholdDespiteLimitation underlyingRemoval at150).established false ∧
    unknownIssue ({employerHeldDemand with acquirerConduct := .unknown}.mayWithhold at150) ∧
    ({employerHeldDemand with acquirerConduct := .legallyParticipated employer conducted .yes}.mayWithhold at150).established ∧
    ({employerHeldDemand with acquirerConduct := .legallyParticipated "Fremde Person" conducted .yes}.mayWithhold at150).established false ∧
    (personallyAcquired.mayWithhold at150).established ∧
    (personallyAcquired.mayWithholdDespiteLimitation ownRemoval at150).established ∧
    (personallyAcquired.mayWithholdDespiteLimitation {ownRemoval with rightToRemovalOfThisDemandIsTimeBarred := .no} at150).established false ∧
    unknownIssue (personallyAcquired.mayWithholdDespiteLimitation {ownRemoval with demand := "Fremde Forderung"} at150) := by decide

open EnrichmentScope

private def physicalGain : Benefit where
  key := {moneyGain.key with subject := "Das durch die Tat erlangte Original einer Radierung"}
  kind := .physicalThing
  received := ⟨"Zufluss der Radierung aus Vermögensverlust",109,.yes⟩
  actuallyGainedTheIdentifiedBenefit := .yes
  pinnedLawApplies := .yes

private def physicalRecovery : SurvivingRestitution where
  gain := {gain with gained := physicalGain}
  damageLimitation := originalExpired
  ordinaryPeriod := {fromAccrual with benefit := physicalGain.key}
  absolutePeriod := {ultimate with benefit := physicalGain.key}

private def scopeItem : RestitutionItem := .original (.survivingTortRestitution physicalRecovery)
private def cannotRestore : AbilityAtReview :=
  ⟨physicalGain.key,at150,.no,.no,.yes,"Veräußerte Sache kann von der dritten Partei nicht zurückerlangt werden"⟩
private def measured : Valuation := ⟨physicalGain.key,"EUR",⟨"Bewertung der verlorenen Originalradierung",142,.yes⟩,108,.found 3800,.yes⟩
private def stillEnriched : BalanceAtReview := ⟨physicalGain.key,at150,.yes,.yes,.amount "EUR" 1250⟩
private def monetaryDatum (d : Datum Nat) (amount : Nat) : Bool := match d with
  | .found n => n == amount
  | _ => false

private def openDatum (d : Datum Nat) : Bool := match d with
  | .unknown => true
  | _ => false

private def obtainedUse : Benefit :=
  ⟨⟨key.incident,"Gezahltes Entgelt für die Ausstellung der erlangten Radierung",key.injured,key.responsible⟩,
    .money "EUR" (.found 156),⟨"Tatsächlicher Zufluss des Ausstellungsentgelts",126,.yes⟩,.yes,.yes⟩
private def derivative : FurtherBenefit := ⟨physicalGain.key,obtainedUse,.yield "Ausstellungsentgelt" .yes⟩

private def absoluteBar := {physicalRecovery with absolutePeriod.firstBarredAt := .found 150}
private def barredItem : RestitutionItem := .original (.survivingTortRestitution absoluteBar)

theorem checked_rest_enrichment_uses_the_actual_gain_valuation_and_validated_surviving_tort :
    (scopeItem.established at150).established ∧
    (derivative.included (.survivingTortRestitution physicalRecovery) at150).established ∧
    (stillEnriched.limitsRestitution scopeItem measured at150).established ∧
    monetaryDatum (stillEnriched.replacementAmount cannotRestore scopeItem measured at150) 1250 ∧
    monetaryDatum ({stillEnriched with remains := .exhausted}.replacementAmount cannotRestore scopeItem measured at150) 0 ∧
    openDatum (stillEnriched.replacementAmount cannotRestore barredItem measured at150) ∧
    openDatum ({stillEnriched with item.subject := "Völlig anderes Erlangtes"}.replacementAmount cannotRestore scopeItem measured at150) ∧
    openDatum (stillEnriched.replacementAmount {cannotRestore with capableOfReturn := .yes} scopeItem measured at150) := by decide

#print axioms checked_rest_enrichment_uses_the_actual_gain_valuation_and_validated_surviving_tort
#print axioms properly_determined_ten_and_thirty_year_limitation_guards_are_independent
#print axioms two_rejected_boundaries_leave_the_after_limitation_claim_open
#print axioms vicarious_liability_does_not_prove_the_acquirers_own_act_but_bound_participation_can

end GermanLegalLean.Verification.IndependentTortRestitution
