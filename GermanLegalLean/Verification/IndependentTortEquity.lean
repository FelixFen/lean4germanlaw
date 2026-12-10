import GermanLegalLean.Statutes.BGB.TortEquitableCompensation

namespace GermanLegalLean.Verification.IndependentTortEquity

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
private def exhaustedByOwnSupport : MaintenanceProtection :=
  {budget with availableResources := .found 5000,needsForAdequateOwnSupport := .found 6500,statutoryMaintenanceDuties := .unknown}
private def unknownDuty : MaintenanceProtection := {budget with statutoryMaintenanceDuties := .unknown}
private def exhaustedByStatutorySupport : MaintenanceProtection :=
  {budget with availableResources := .found 5000,needsForAdequateOwnSupport := .unknown,statutoryMaintenanceDuties := .found 6500}
private def amountsTo (datum : Datum Nat) (expected : Nat) : Bool :=
  match datum with | .found amount => amount == expected | _ => false
private def amountOpen (datum : Datum Nat) : Bool :=
  match datum with | .unknown => true | _ => false

theorem the_equity_amount_uses_this_damages_remaining_debt_equity_and_protected_funds :
    (equitable.qualifiesByKind at150).established ∧
    amountsTo (equitable.afterSupervision at150) 7900 ∧
    amountsTo (equitable.spareFunds at150) 3000 ∧
    amountsTo (equitable.amount at150) 3000 ∧
    (equitable.consequence at150).guard.established ∧
    amountsTo ({equitable with supervision.obtainableForThisDamage := .found 10000}.amount at150) 0 ∧
    amountOpen ({equitable with supervision.assessedAt := 149}.amount at150) ∧
    amountOpen ({equitable with resources := unknownDuty}.amount at150) ∧
    ({equitable with accountability.minor.completedYearsOfAge := .found 18}.qualifiesByKind at150).established false :=
  by decide

theorem either_known_support_reserve_and_proven_supervisor_coverage_force_zero_independently :
    amountsTo (exhaustedByOwnSupport.unreserved) 0 ∧
    amountsTo (exhaustedByStatutorySupport.unreserved) 0 ∧
    amountsTo ({equitable with resources := exhaustedByOwnSupport}.amount at150) 0 ∧
    amountsTo ({equitable with assessedDamage := .unknown, supervision.recoverableInFull := .yes}.amount at150) 0 ∧
    (({equitable with assessedDamage := .unknown, supervision.recoverableInFull := .yes}.consequence at150).guard).established false ∧
    (match {equitable with supervision.recoverableInFull := .yes}.afterSupervision at150 with
     | .disputed => true | _ => false) = true :=
  by decide

theorem every_nonnegative_completion_of_the_additional_duty_uses_up_the_same_budget (amount : Nat) :
    ({exhaustedByOwnSupport with statutoryMaintenanceDuties := .found amount}.unreserved) = .found 0 := by
  unfold MaintenanceProtection.unreserved exhaustedByOwnSupport budget
  have necessary : 5000 ≤ 6500 + amount := by omega
  exact congrArg Datum.found (Nat.sub_eq_zero_of_le necessary)

#print axioms the_equity_amount_uses_this_damages_remaining_debt_equity_and_protected_funds
#print axioms either_known_support_reserve_and_proven_supervisor_coverage_force_zero_independently
#print axioms every_nonnegative_completion_of_the_additional_duty_uses_up_the_same_budget

end GermanLegalLean.Verification.IndependentTortEquity
