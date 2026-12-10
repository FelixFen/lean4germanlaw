import GermanLegalLean.Statutes.BGB.ServiceProtection
import GermanLegalLean.Statutes.BGB.EmployeeDamageLiability

open GermanLegalLean GermanLegalLean.BGB
open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef ServiceAgreement)
open ServiceIllnessCare ServiceProtection EmployeeDamageLiability
open EmploymentContracts (EmploymentAssessment WorkReview DependenceAssessment OverallAssessment)
open Std.Time

namespace GermanLegalLean.Verification.ServiceProtectionCases

private def day (month : Month.Ordinal) (date : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2028 month date,sec⟩
private def ref : ServiceRef := ⟨"Dienstvertrag U81","Amadou","Frau Reis","Arbeit in der Wohnküche"⟩
private def a : ServiceAgreement := ⟨ref,day 4 2,.occurred (day 1 5),.yes,.yes,.yes⟩
private def episode : IllnessKey := ⟨ref,"Erkrankung K81"⟩
private def onsite := day 2 1 36000
private def hourOfNeed := day 3 14 54000
private def noCoverage (t : Moment) := CareCoverage.absentAfterExamination episode t .yes
private def fullCoverage (t : Moment) := CareCoverage.documented episode t .publicMedicalCare "Öffentliche Pflege E1" .yes .yes
private def illness : IllnessCare := ⟨a,episode,.occurred (day 1 12),.occurred onsite,hourOfNeed,
  ⟨ref,.occurred onsite,.yes⟩,.yes,.principal,.no,.no,.yes,.yes,.illnessAsTriggeringEvent .yes,
  .ongoing .yes,noCoverage hourOfNeed⟩
private def requestAt (t : Moment) : IllnessCare :=
  {illness with needAt := t,coverage := noCoverage t}
private def endOfService := day 2 18
private def dismissal : DismissalReview := ⟨episode,ref.recipient,ref.provider,
  .occurred (day 2 18),endOfService,.yes,.yes⟩
private def withDismissal (n : DismissalReview) (otherEnd : OtherEnd) : IllnessCare :=
  {illness with serviceEnd := .ended endOfService .yes (.dismissal626 n otherEnd)}

private def hospital : HospitalAdmission :=
  ⟨episode,ref.provider,"Krankenanstalt K82",.occurred (day 2 22),.yes,.yes⟩
private def invoice : CareCostCredit := ⟨episode,ref.recipient,"Rechnung F81",hourOfNeed,38040,14790,.yes,.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

theorem six_weeks_are_calendrical_and_other_end_matters_independently :
    (illness.owed true).established = true ∧
    ((requestAt (day 3 15)).owed true).established false = true ∧
    ({illness with serviceEnd := .ended endOfService .yes .otherEffectiveEnd}.owed true).established false = true ∧
    ((withDismissal dismissal (.noOtherBeforeAssessment .yes)).owed true).established = true ∧
    ((withDismissal dismissal (.at (day 2 21) .yes)).owed true).established false = true ∧
    ((withDismissal {dismissal with becauseOfThisIllness := .no} (.noOtherBeforeAssessment .yes)).owed true).established false = true := by decide

theorem actual_hospital_provision_cost_credit_and_fault_have_different_triggers :
    (hospital.provides illness).established = true ∧
    ({hospital with admitting := .occurred (day 3 15)}.provides illness).established false = true ∧
    (invoice.permitted illness).established = true ∧ invoice.amount = 14790 ∧
    ({invoice with remunerationLegallyOwedForTheSameIllnessPeriod := .no}.permitted illness).established false = true ∧
    ({illness with causeByGrossNegligence := .yes}.owed false).established false = true ∧
    ({illness with extent := .secondary}.owed true).established false = true := by decide

theorem full_coverage_and_unrecorded_coverage_do_not_mean_the_same :
    ({illness with coverage := fullCoverage hourOfNeed}.owed true).established false = true ∧
    openBy ({illness with coverage := .unknown}.owed false) = true ∧
    ({illness with coverage := noCoverage hourOfNeed}.owed false).established = true ∧
    openBy ({illness with coverage := fullCoverage (day 3 12)}.owed false) = true := by decide

theorem partial_single_policy_does_not_settle_coverage_but_a_complete_review_can :
    openBy ({illness with coverage := .documented episode hourOfNeed .insurance "Police P12" .no .yes}.owed true) = true ∧
    openBy ({illness with coverage := .documented episode hourOfNeed .insurance "Police P12" .no .yes}.owed false) = true ∧
    ({illness with coverage := .completeReview episode hourOfNeed .no .yes .yes}.owed true).established = true ∧
    ({illness with coverage := .completeReview episode hourOfNeed .yes .yes .yes}.owed false).established false = true ∧
    openBy ({illness with coverage := .completeReview episode hourOfNeed .no .yes .unknown}.owed true) = true := by decide

private def dutyAt : Observation := .occurred (day 1 20 59600)
private def duty : DutyTime := ⟨a,⟨ref,"Anordnungen zum Schutz gegen Reinigungsdämpfe"⟩,dutyAt,.yes⟩
private def work : WorkplaceProtection := ⟨duty,.services .no .yes,.no,.yes,.yes,.no⟩
private def household : HouseholdProtection := ⟨duty,⟨ref,dutyAt,.yes⟩,.restHours,.religion,.yes,.no⟩
private def injuryKey : InjuryRef := ⟨duty.key,"Verletzung B82"⟩
private def injury : InjuryFile := ⟨.workplace work,injuryKey,.occurred (day 1 22),.bodilyOrHealth,.yes,.yes⟩
private def damaged : DamageClaim := ⟨injuryKey,ref.provider,ref.recipient,.earningOrAdvancement .yes⟩
private def thirdPersonClaim : DamageClaim := ⟨injuryKey,"Adilah",ref.recipient,.funeralCosts .yes⟩
private def laterDeath := {injury with kind := .fatal (.occurred (day 2 27)) .yes}
private def clause : CareClause := ⟨ref,.occurred (day 1 5),.household618,.limitation,.yes⟩

theorem household_interest_unrelated_to_health_does_not_trigger_injury_rules :
    work.owed.established = true ∧
    ({work with protectionFeasibleByNatureOfWork := .no}.owed).established false = true ∧
    household.owed.established = true ∧
    (damaged.owed injury).established = true ∧
    (damaged.owed {injury with duty := .household household}).established false = true ∧
    (damaged.owed {injury with injuryAt := .occurred (day 1 15)}).established false = true := by decide

theorem third_party_death_compensation_and_advance_limitation_are_separate :
    (thirdPersonClaim.owed laterDeath).established = true ∧ (thirdPersonClaim.owed injury).established false = true ∧
    (ContributingFault.applies ⟨injuryKey,"Adilah",.yes,.yes⟩ thirdPersonClaim laterDeath).established = true ∧
    (ContributingFault.applies ⟨injuryKey,ref.provider,.yes,.yes⟩ damaged injury).established false = true ∧
    (clause.precluded a).established = true ∧
    ({clause with agreedInAdvanceForThisDuty := .no}.precluded a).established false = true ∧
    ({clause with target := .other}.precluded a).established false = true := by decide

private def review : WorkReview := ⟨a,"Gutachten C81",.observedWork "Tatsächliche Organisation" (.occurred (day 1 14)) .yes,
  "Angeordnete Wohnküchenarbeit",.yes,.yes,.no,.no⟩
private def dependence : DependenceAssessment := ⟨ref,review.file,"Dienstort","Weisungsgebundene Vorgaben",.yes,.yes⟩
private def overall : OverallAssessment := ⟨ref,review.file,["Aufsicht","Eingliederung","Zeitvorgaben"],.yes,.yes⟩
private def lossKey : LiabilityRef := ⟨ref,"Arbeitsbezogene Reinigungspflicht","Konkreter Gerätedefekt"⟩
private def loss : EmployeeLoss := ⟨⟨review,dependence,overall⟩,lossKey,ref.recipient,ref.provider,
  .occurred (day 1 22),.occurred (day 1 25),.yes,.yes⟩
private def proof : EmployerProof := ⟨lossKey,ref.recipient,ref.provider,a.asOf,
  .established .intent "Ausgewertete zuverlässige Akte V84" .yes⟩

theorem responsibility_proof_is_bound_to_this_breach_and_failed_proof_is_final_only :
    (loss.compensation proof).established = true ∧
    openBy (loss.compensation {proof with status := .unknown}) = true ∧
    (loss.compensation {proof with status := .employerFailedToProve .yes}).established false = true ∧
    openBy (loss.compensation {proof with status := .employerFailedToProve .unknown}) = true ∧
    openBy (loss.compensation {proof with key := {lossKey with loss := "Nicht derselbe Schadensposten"}}) = true ∧
    ({loss with lossCausedByTheSpecificBreach := .no}.compensation proof).established false = true := by decide


end GermanLegalLean.Verification.ServiceProtectionCases
