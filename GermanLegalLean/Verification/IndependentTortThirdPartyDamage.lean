import GermanLegalLean.Statutes.BGB.TortThirdPartyDamage

namespace GermanLegalLean.Verification.IndependentTortThirdPartyDamage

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

theorem statutory_future_support_compares_the_injury_date_and_the_right_person :
    (maint.basis bodily ends at150).established ∧
    openIssue ({maint with relationAt := 125}.basis bodily ends at150) ∧
    openIssue ({maint with key.claimant := bob}.basis bodily ends at150) ∧
    ({maint with lifeStatus := .conceivedUnborn alice ⟨"Zeugung erst nach Verletzung",110,.yes⟩ .unknown .yes}.basis bodily ends at150).established false ∧
    openIssue ({maint with lifeStatus := .alreadyBorn alice ⟨"Belegte Geburt am Verletzungstag",104,.yes⟩ .unknown}.basis bodily ends at150) ∧
    ({maint with lifeStatus := .alreadyBorn alice ⟨"Belegte Geburt am Verletzungstag",104,.yes⟩ .yes}.basis bodily ends at150).established := by decide

theorem the_hypothetical_duration_yields_two_months_within_the_actual_enforceable_period :
    exactAmount (maint.moneyForPeriod bodily ends suppPeriod projection qualifiedLife at150) 2400 ∧
    amountDisputed (maint.moneyForPeriod bodily ends suppPeriod {projection with wholeMonthsWithStatutorySupport := .found 3} qualifiedLife at150) ∧
    amountUnknown (maint.moneyForPeriod bodily ends suppPeriod {projection with claim.claimant := bob} qualifiedLife at150) ∧
    ((maint.position bodily ends at150).cashPeriod veryEarlyPeriod at150 supportTermsSource).established false := by decide

theorem the_funeral_cost_right_and_bereavement_compensation_require_different_positive_facts :
    (cost.compensation bodily ends at150).established ∧
    ({cost with legallyRequiredToBearCosts := .heir .no}.compensation bodily ends at150).established false ∧
    (bereavement.basis bodily ends at150).established ∧
    exactAmount (bereavement.appropriateAmount bodily ends at150) 28500 ∧
    ({bereavement with relationship.legalPresumptionRebutted := .yes}.basis bodily ends at150).established false ∧
    ({bereavement with relationship.kind := .other, relationship.independentProofOfParticularCloseness := .yes}.basis bodily ends at150).established ∧
    ({bereavement with actualMentalSufferingFromThisDeath := .no}.basis bodily ends at150).established false := by decide

theorem the_household_duty_is_statutory_and_the_sustained_loss_is_needed :
    (services.basis bodily at150).established ∧
    (services.basis {bodily with kind := .property} at150).established false ∧
    ({services with duties := .agreementOnly}.basis bodily at150).established false ∧
    ({services with duties := .voluntary}.basis bodily at150).established false ∧
    openIssue ({services with servicesLostBecauseOfThisInjury := .unknown}.basis bodily at150) ∧
    ({services with cause := .fatal ends}.basis bodily at150).established false := by decide

#print axioms statutory_future_support_compares_the_injury_date_and_the_right_person
#print axioms the_hypothetical_duration_yields_two_months_within_the_actual_enforceable_period
#print axioms the_funeral_cost_right_and_bereavement_compensation_require_different_positive_facts
#print axioms the_household_duty_is_statutory_and_the_sustained_loss_is_needed

end GermanLegalLean.Verification.IndependentTortThirdPartyDamage
