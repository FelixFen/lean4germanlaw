import GermanLegalLean.Statutes.BGB.TortPersonalDamage

namespace GermanLegalLean.Verification.IndependentTortPersonalDamage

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

open AnnuityPeriods (Period LifeEvidence)

private def normalPension := needs.position bodily at150
private def establishedQuarter : Period := ⟨normalPension.key,"Abschnitt Q16",120,170,.money "EUR" .yes,.found 7300⟩
private def tooEarly := {establishedQuarter with interval := "Ein vor der Verletzung beginnender Abschnitt",startingAt := 99,endingAt := 140}
private def afterStart : LifeEvidence := .establishedDeath key.injured ⟨"Belegter Tod der Rentenberechtigten nach Abschnittsbeginn",140,.yes⟩ .unknown
private def beforeStart : LifeEvidence := .establishedDeath key.injured ⟨"Belegter Tod der Rentenberechtigten vor Abschnittsbeginn",119,.yes⟩ .unknown
private def coinciding (order : Evidence) : LifeEvidence := .establishedDeath key.injured ⟨"Belegter Tod am Abschnittsbeginn",120,.yes⟩ order
private def amountUnknown (datum : Datum Nat) : Bool := match datum with | .unknown => true | _ => false

theorem after_the_interval_begins_later_death_does_not_reduce_the_confirmed_section_amount :
    (normalPension.cashPeriod establishedQuarter at150).established ∧
    exactAmount (normalPension.moneyForPeriod establishedQuarter afterStart at150) 7300 ∧
    amountUnknown (normalPension.moneyForPeriod establishedQuarter beforeStart at150) ∧
    amountUnknown (normalPension.moneyForPeriod establishedQuarter (coinciding .unknown) at150) ∧
    exactAmount (normalPension.moneyForPeriod establishedQuarter (coinciding .yes) at150) 7300 ∧
    amountUnknown (normalPension.moneyForPeriod establishedQuarter
      (.establishedDeath "Fremde Person neben der Berechtigten" ⟨"Ihr später Tod",147,.yes⟩ .yes) at150) := by decide

private def cappedBodily := TortInjury.fromEquity bodyKey bodyViolation.violation .body vulnerable at150 .yes .yes
private def cappedPension := needs.position cappedBodily at150
private def balance : LiabilityLimitReview := ⟨cappedPersonal.loss,key.responsible,"EUR",150,establishedQuarter.interval,120,.found 1000,.yes⟩
private def amountDisputed (datum : Datum Nat) : Bool := match datum with | .disputed => true | _ => false
private def disputedFacts (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def requiredSecurity : SecurityReview := ⟨normalPension.key,150,.yes,"Gebundene Barsicherheit",.yes,.unknown,.yes⟩
private def buyOut : CapitalReview := ⟨normalPension.key,150,.yes⟩
private def support : OtherMaintenance := ⟨normalPension.key,"Eigenständig Unterhaltspflichtiger Peter Urban",150,.yes⟩

theorem a_confirmation_of_the_wrong_sequence_of_the_actual_injury_is_disputed :
    (employmentLoss.compensation bodily at150).established ∧
    (employmentLoss.compensation {bodily with kind := .property} at150).established false ∧
    ({employmentLoss with kind := .lostAdvancement}.compensation bodily at150).established ∧
    openIssue ({employmentLoss with legallyCausedByThisTort := .unknown}.compensation bodily at150) ∧
    (needs.basis bodily at150).established ∧
    (needs.basis {bodily with kind := .deprivationOfLiberty} at150).established false ∧
    disputedFacts (employmentLoss.compensation {bodily with injury.atTime := 90} at150) ∧
    disputedFacts (needs.basis {bodily with injury.atTime := 90} at150) := by decide

theorem the_actual_earning_and_period_amounts_respect_the_identified_equity_limit :
    exactAmount (vulnerable.amount at150) 3000 ∧
    exactAmount (employmentLoss.compensableAmount cappedBodily at150) 3000 ∧
    amountUnknown ({employmentLoss with currency := "CHF"}.compensableAmount cappedBodily at150) ∧
    exactAmount (cappedPension.moneyForPeriod establishedQuarter afterStart at150 (some balance)) 2000 ∧
    exactAmount (cappedPension.moneyForPeriod establishedQuarter afterStart at150
      (some {balance with alreadyAllocatedFromThisLimit := .found 3000})) 0 ∧
    amountDisputed (cappedPension.moneyForPeriod establishedQuarter afterStart at150
      (some {balance with alreadyAllocatedFromThisLimit := .found 3001})) ∧
    amountUnknown (cappedPension.moneyForPeriod establishedQuarter afterStart at150
      (some {balance with interval := "Andere eigenständige Periode Q17"})) := by decide

theorem a_period_before_the_injury_requires_no_advance_and_its_full_amount_is_unsupported :
    bodily.injury.atTime = 104 ∧ needs.consequence.atTime = 115 ∧ tooEarly.startingAt = 99 ∧
    (normalPension.cashPeriod tooEarly at150).established false ∧
    amountUnknown (normalPension.moneyForPeriod tooEarly afterStart at150) := by decide

theorem security_reason_and_amount_capital_option_and_outside_support_are_distinct :
    (requiredSecurity.required normalPension at150).established ∧
    openIssue (requiredSecurity.specificSecurity normalPension at150) ∧
    ({requiredSecurity with amountRequired := .found 1250}.specificSecurity normalPension at150).established ∧
    (buyOut.mayDemandInstead normalPension at150).established ∧
    ({buyOut with importantReason := .no}.mayDemandInstead normalPension at150).established false ∧
    (support.coexists normalPension at150).established ∧
    exactAmount (normalPension.moneyForPeriod establishedQuarter afterStart at150) 7300 := by decide

#print axioms after_the_interval_begins_later_death_does_not_reduce_the_confirmed_section_amount
#print axioms a_confirmation_of_the_wrong_sequence_of_the_actual_injury_is_disputed
#print axioms the_actual_earning_and_period_amounts_respect_the_identified_equity_limit
#print axioms a_period_before_the_injury_requires_no_advance_and_its_full_amount_is_unsupported
#print axioms security_reason_and_amount_capital_option_and_outside_support_are_distinct

end GermanLegalLean.Verification.IndependentTortPersonalDamage
