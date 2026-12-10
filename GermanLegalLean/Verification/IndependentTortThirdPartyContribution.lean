import GermanLegalLean.Statutes.BGB.TortThirdPartyContribution

namespace GermanLegalLean.Verification.IndependentTortThirdPartyContribution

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
private def third : SupervisionRecovery := ⟨key,at150,"EUR",.found 2100,.yes,.unknown⟩
private def equitableAmount : EquityAssessment := ⟨key,at150,"EUR",.found 4500,.yes⟩
private def budget : MaintenanceProtection :=
  ⟨key,at150,"EUR",.found 16000,.found 8000,.found 5000,.yes⟩
private def equitable : EquitableClaim := ⟨ground,responsibility,.yes,.found 10000,"EUR",third,equitableAmount,budget⟩

open TortPersonalDamage TortMultipleDebtors

private def bodyViolation : RightInjury := {injury with
  interest := .body
  violation := ⟨"Belegte Verletzung der rechten Schulter HB44",104,.yes⟩}
private def bodyTort : TortGround := .right harm bodyViolation ⟨key,.right .body,102,.no,.yes⟩
private def decisiveCapacity := {responsibility with minor.completedYearsOfAge := .found 45}
private def personalLiability : LiabilityPosition := .ordinary bodyTort decisiveCapacity at150
private def vulnerable := {equitable with ground := bodyTort}
private def cappedPersonal : LiabilityPosition := .equitable vulnerable at150
private def bodyKey : InjuryKey := ⟨.fromHarm harm,bodyViolation.violation.name,key.injured,key.responsible⟩
private def bodily : TortInjury := TortInjury.fromOrdinary bodyKey bodyViolation.violation .body bodyTort decisiveCapacity at150 .yes .yes
private def employmentLoss : CareerLoss := ⟨bodyKey,"Festgestellte Erwerbsdifferenz EK2",.lossOfEarnings,
  ⟨"Belegte Erwerbseinbuße EV55",115,.yes⟩,.yes,.yes,.found 10000,"EUR"⟩
private def needs : InjuryPension := ⟨bodyKey,"Eigenständiger monatlicher Bedarf PG3",.needsIncreased,
  ⟨"Unfallbedingte Erhöhung des Unterstützungsbedarfs",115,.yes⟩,.yes,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def exactAmount (amt : Datum Nat) (target : Nat) : Bool :=
  match amt with | .found value => value == target | _ => false


open TortThirdPartyDamage
open AnnuityPeriods (Period LifeEvidence)

private def ends : DeathRecord := ⟨bodyKey,⟨"Später eingetretener Tod",125,.yes⟩,.yes⟩
private def alice := "Vorgeburtlich exakt zugeordnete Unterhaltsberechtigte AC8"
private def bob := "Ein anderes Kind K85"
private def entitled := ThirdPartyKey.mk bodyKey alice "Gesetzliche Unterhaltsposition L52"
private def correctlyUnborn : BeneficiaryAtInjury := .conceivedUnborn alice ⟨"Zugeordneter Zeitpunkt der Zeugung AC8",101,.yes⟩ .unknown .yes
private def maint : LostMaintenance := ⟨entitled,"Unterhalt aus rechtlich geklärter Kindesbeziehung",104,
  correctlyUnborn,.yes,.no,.yes,.yes,.yes,.found 129⟩
private def suppPeriod : Period := ⟨entitled.asAnnuity,"Geprüfter Drei-Monats-Zeitraum X12",130,188,.money "EUR" .yes,.unknown⟩
private def projection : MaintenanceProjection := ⟨entitled,suppPeriod.interval,130,188,150,.found 170,.found 1200,.found 2,.yes⟩
private def qualifiedLife : LifeEvidence := .observedAtStart alice suppPeriod.interval 130 .yes
private def veryEarlyPeriod := {suppPeriod with startingAt := 116}
private def whoseDeathCosts : ThirdPartyKey := ⟨bodyKey,"Tatsächlich erbrechtlich zur Kostentragung verpflichteter K99", "Beerdigungskosten N32"⟩
private def cost : FuneralCost := ⟨whoseDeathCosts,"Konkrete Bestattungsrechnung V17",.yes,.heir .yes,.unknown⟩
private def partnered : ThirdPartyKey := ⟨bodyKey,"Person mit enger bestehender Ehe WI6", "Immaterielles Hinterbliebenengeld"⟩
private def familyPresumption : PersonalRelation := ⟨partnered,104,.spouse,.yes,.unknown,.no⟩
private def bereavement : BereavementCompensation := ⟨partnered,familyPresumption,.yes,.found 28500,.yes⟩
private def parent : ThirdPartyKey := ⟨bodyKey,"Die früheren Dienste beanspruchende Mutter E13", "Tatsächlich entgangener Dienst S51"⟩
private def parental : FamilyServiceDuty := ⟨parent,104,.yes,.yes,.no,.yes,.yes⟩
private def services : LostServices := ⟨parent,"Konkret geschuldete Dienste im zugeordneten elterlichen Geschäft",.family parental,
  .business,104,.nonfatal,⟨"Belegter Fortfall der Tätigkeit",119,.yes⟩,.yes,.yes⟩
private def amountUnknown (datum : Datum Nat) : Bool := match datum with | .unknown => true | _ => false
private def amountDisputed (datum : Datum Nat) : Bool := match datum with | .disputed => true | _ => false

open TortThirdPartyContribution
open DamageCompensation (Mitigation)
open Std.Internal (Rat mkRat)

private def funeral : ThirdPartyClaim := .funeral {cost with amount := .found 3000} ends
private def survivors : ThirdPartyClaim := .bereavement bereavement ends
private def parentalCausation : Mitigation := {
  victimRole := key.injured
  personalFaultInConduct := .yes
  noAttributableThirdPartyFault := .yes
  contributedToOriginOfDamage := .yes
  justifiedPayableShare := .found (mkRat 1 2)
  originalSum := .found 3000
}
private def costReview : ContributionReview := ⟨whoseDeathCosts,⟨"Gestellte Bestattungsrechnung",138,.yes⟩, .yes,.yes,parentalCausation,.unknown⟩
private def tooEarlySuffering : ContributionReview := ⟨partnered,⟨"Vor dem festgestellten Tod verortetes Leid",110,.yes⟩, .yes,.yes,parentalCausation,.unknown⟩
private def exactPayment (position : Option Rat) (target : Nat) : Bool := position == some (mkRat target 1)

theorem the_primary_victim_fault_and_the_known_third_party_claim_are_checked_separately :
    (costReview.applies funeral bodily at150).established ∧
    exactPayment (costReview.adjustedPayment funeral bodily at150) 1500 ∧
    ({costReview with assessment.victimRole := whoseDeathCosts.claimant}.applies funeral bodily at150).established false ∧
    (costReview.applies (.funeral {cost with legallyRequiredToBearCosts := .heir .no} ends) bodily at150).established false := by decide

theorem the_recognized_death_loss_cannot_precede_the_death_or_loss_of_services :
    bodily.injury.atTime = 104 ∧ ends.death.atTime = 125 ∧ tooEarlySuffering.lossOccurrence.atTime = 110 ∧
    (tooEarlySuffering.applies survivors bodily at150).established false ∧
    ({tooEarlySuffering with lossOccurrence.atTime := 128}.applies survivors bodily at150).established ∧
    ({tooEarlySuffering with key := services.key,lossOccurrence.atTime := 118}.applies (.lostServices services) bodily at150).established false := by decide

theorem verified_principal_mismatch_does_not_erase_the_ground_or_give_a_number :
    exactAmount (match funeral with | .funeral item _ => item.amount | _ => .unknown) 3000 ∧
    ({costReview with assessment.originalSum := .found 10000}.applies funeral bodily at150).established ∧
    ({costReview with assessment.originalSum := .found 10000}.adjustedPayment funeral bodily at150).isNone ∧
    amountDisputed ({costReview with assessment.originalSum := .found 10000}.principal funeral) ∧
    exactPayment ({costReview with assessment.originalSum := .unknown}.adjustedPayment funeral bodily at150) 1500 := by decide

theorem an_unquantified_maintenance_ground_uses_only_a_separately_reviewed_loss_amount :
    let reviewed := {costReview with key := maint.key,assessment.originalSum := .found 2400}
    let assertion := ThirdPartyClaim.lostMaintenance maint ends
    (reviewed.applies assertion bodily at150).established ∧
    (reviewed.adjustedPayment assertion bodily at150).isNone ∧
    exactPayment ({reviewed with principalAmountReviewedForThisLoss := .yes}.adjustedPayment assertion bodily at150) 1200 := by decide

#print axioms an_unquantified_maintenance_ground_uses_only_a_separately_reviewed_loss_amount

#print axioms the_primary_victim_fault_and_the_known_third_party_claim_are_checked_separately
#print axioms the_recognized_death_loss_cannot_precede_the_death_or_loss_of_services
#print axioms verified_principal_mismatch_does_not_erase_the_ground_or_give_a_number

end GermanLegalLean.Verification.IndependentTortThirdPartyContribution
