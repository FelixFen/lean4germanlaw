import GermanLegalLean.Statutes.BGB.ServiceRemuneration

namespace GermanLegalLean.Verification.ServiceRemunerationCases

open GermanLegalLean.BGB
open ServiceRemuneration
open AvoidanceGrounds (Moment)

private def moment (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 month day, second⟩

private def service : ServiceContracts.ServiceRef :=
  ⟨"M81-inventory-2028", "Noor Freitag", "Kranhaus Lagerbetrieb", "Lagerinventur"⟩

private def context (part : String) (starts firstAfter asOf : Moment) (gross : Nat) : PayContext := {
  agreement := ⟨service, asOf, .occurred (moment 1 10), .yes, .yes, .yes⟩
  promised := ⟨service, service.provider, service.recipient, service.service, .yes, .yes⟩
  part := ⟨⟨service, part⟩, starts, firstAfter, .yes⟩
  fee := {
    ref := service, payer := service.recipient, payee := service.provider,
    term := .express "Inventurhonorar" (.agreed (.found gross) .yes) .yes }
}

private def inventoryReview (asOf : Moment) (complete : Evidence) : MaturityReview :=
  let c := context "Gesamtinventur-April" (moment 4 3 28800) (moment 4 3 61200) asOf 48370
  ⟨c, .wholePerformance .yes, .yes, some ⟨c.part.ref, .occurred (moment 4 3 50400), complete⟩⟩

theorem inventory_awaits_complete_service :
    ((inventoryReview (moment 4 3 50399) .yes).whenPerformed.established false = true) ∧
    ((inventoryReview (moment 4 3 50400) .yes).whenPerformed.established = true) ∧
    ((inventoryReview (moment 4 4) .no).whenPerformed.established false = true) := by decide

private def monthlyReview (asOf : Moment) : MaturityReview :=
  let c := context "Februar 2028" (moment 2 1) (moment 3 1) asOf 279600
  ⟨c, .timePeriods .yes, .yes, none⟩

theorem leap_month_requires_legal_boundary :
    ((monthlyReview (moment 2 29 86399)).whenPeriodEnds.established false = true) ∧
    ((monthlyReview (moment 3 1)).whenPeriodEnds.established = true) ∧
    ((monthlyReview (moment 3 1)).whenPerformed.established false = true) := by decide

private def shiftMoment := moment 3 14 32400
private def laterMoment := moment 3 14 36000

private def shift : PayContext :=
  context "Schicht-14-März" shiftMoment (moment 3 14 61200) (moment 3 15) 102357

private def shiftGross : PayAllocation := ⟨shift.part.ref, .found 102357, .yes⟩

private def shiftKey : CreditorDefault.Performance :=
  ⟨service.agreement, service.service, shift.part.ref.part, service.provider, service.recipient⟩

private def defaultAt (key : CreditorDefault.Performance) (time : Moment)
    (ability : Evidence := .yes) : CreditorDefault.Facts :=
  let tick := time.tick?.getD 0
  {
    key, asOf := (moment 3 15).tick?.getD 0, time := tick
    obligationExamined := .yes
    actualOffer := ⟨some ⟨key, ⟨"Inventur gehörig angeboten", tick, .yes⟩, .yes⟩, .yes⟩
    acceptance := .notAccepted
    tenderTime := .fixedTimeReached
    ability := some ⟨key, tick, ability⟩
    ended := ⟨none, .yes⟩
  }

private def defaultReview : RiskReview := {
  context := shift
  missed := ⟨shift.part.ref, .occurred shiftMoment, .yes⟩
  lawAppliesToThisPayIssue := .yes
  defaultEvidence := some (defaultAt shiftKey shiftMoment)
  defaultCausedTheNonperformance := .yes
}

theorem default_same_service_and_time_removes_makeup :
    defaultReview.inDefault.established = true ∧
    defaultReview.entitlement.established = true ∧
    defaultReview.noMakeupRequired.established = true := by decide

theorem foreign_and_later_tenders_do_not_establish_entitlement :
    let foreignReview := { defaultReview with
      defaultEvidence := some (defaultAt { shiftKey with subject := "Schicht-15-März" } shiftMoment) }
    let laterReview := { defaultReview with defaultEvidence := some (defaultAt shiftKey laterMoment) }
    foreignReview.inDefault.established = false ∧
    foreignReview.entitlement.established = false ∧
    laterReview.inDefault.established false = true ∧
    laterReview.entitlement.established = false := by decide

theorem inability_prevents_default_even_on_the_right_shift :
    let review := { defaultReview with defaultEvidence := some (defaultAt shiftKey shiftMoment .no) }
    review.inDefault.established false = true ∧ review.noMakeupRequired.established = false := by decide

theorem default_terminated_before_due_shift_does_not_apply :
    let point := (moment 3 14 31500).tick?.getD 0
    let f := defaultAt shiftKey (moment 3 14 30600)
    let ended := { f with ended := ⟨some ⟨shiftKey, ⟨"Annahmestörung behoben", point, .yes⟩, .yes⟩, .yes⟩ }
    let review := { defaultReview with defaultEvidence := some ended }
    review.inDefault.established false = true := by decide

private def riskReview : RiskReview := {
  defaultReview with
  defaultEvidence := none
  defaultCausedTheNonperformance := .no
  risk := some ⟨shift.part.ref, .yes, "Zutritt wegen Ausfall des betrieblichen Steuerungssystems gesperrt", .yes, .yes⟩
}

private def offsets : Offsets :=
  ⟨shift.part.ref,
    ⟨shift.part.ref, .savings, .found 2500, .yes⟩,
    ⟨shift.part.ref, .actualOtherEarnings, .found 14600, .yes⟩,
    ⟨shift.part.ref, .maliciouslyForegoneEarnings, .found 4700, .yes⟩, .yes⟩

theorem employer_risk_independently_preserves_pay_with_offsets :
    riskReview.inDefault.established false = true ∧
    riskReview.dueToEmployerRisk.established = true ∧ riskReview.noMakeupRequired.established = true ∧
    offsets.amountAfter defaultReview shiftGross = some 80557 ∧
    offsets.amountAfter riskReview shiftGross = some 80557 := by decide

theorem unrelated_or_unallocated_employer_risk_does_not_establish_entitlement :
    let risk := riskReview.risk.getD ⟨shift.part.ref, .unknown, "", .unknown, .unknown⟩
    let unrelated := { riskReview with risk := some { risk with part := ⟨service, "andere Schicht"⟩ } }
    let bearing := { riskReview with risk := some { risk with employerBearsTheRiskOfThisCause := .no } }
    unrelated.entitlement.established = false ∧ bearing.entitlement.established false = true := by decide

theorem duplicate_offsets_or_unresolved_malice_do_not_subtract :
    let overlap := { offsets with noSameCentsCountedTwice := .no }
    let unresolved := { offsets with forgone := { offsets.forgone with legallyAttributableToThisCategory := .disputed } }
    (overlap.totalGuard defaultReview).established false = true ∧
    overlap.amountAfter defaultReview shiftGross = none ∧
    unresolved.amountAfter defaultReview shiftGross = none := by decide

private def personalShift : PayContext :=
  context "Schicht-23-März" (moment 3 23 25200) (moment 3 23 39600) (moment 3 24) 12703

private def personalGross : PayAllocation := ⟨personalShift.part.ref, .found 12703, .yes⟩

private def prevention : PersonalPrevention := {
  context := personalShift
  missed := ⟨personalShift.part.ref, .occurred (moment 3 23 25200), .yes⟩
  illnessOrOtherCause := "Umgehend erforderliche Versorgung einer akuten Verletzung"
  started := moment 3 23 21600
  firstAfter := moment 3 23 43200
  arisesFromThisPerson := .yes
  thisCausePreventedTheServices := .yes
  relativelyInsignificantDuration := .yes
  responsibleForPrevention := .no
  statuteApplicableToThisPayIssue := .yes
}

private def compulsory : InsuranceBenefit :=
  ⟨personalShift.part.ref, "gesetzliche Fallleistung U-97", .accident, .yes, .yes, .found 1432⟩

theorem short_faultless_personal_cause_with_statutory_insurance_retains_net_pay :
    prevention.retainsPay.established = true ∧
    (InsuranceReview.total personalShift.part.ref [compulsory] .yes).netPay prevention personalGross = some 11271 ∧
    (InsuranceReview.total personalShift.part.ref [{ compulsory with kind := .health }] .yes).netPay prevention personalGross = some 11271 := by decide

theorem voluntary_policy_is_excluded_from_the_complete_eligible_list :
    let voluntary := { compulsory with identifiedPolicy := "freiwillig privat P-82", existsByLegalObligation := .no }
    (voluntary.creditable prevention).established false = true ∧
    (InsuranceReview.total personalShift.part.ref [] .yes).netPay prevention personalGross = some 12703 ∧
    (InsuranceReview.total personalShift.part.ref [voluntary] .yes).netPay prevention personalGross = none := by decide

theorem insurance_wrong_period_and_personal_fault_or_unreviewed_duration_do_not_qualify :
    let wrongPeriod := { compulsory with owedForThisPreventionPeriod := .no }
    let fault := { prevention with responsibleForPrevention := .yes }
    let durationOpen := { prevention with relativelyInsignificantDuration := .unknown }
    let outside := { prevention with started := moment 3 23 25201 }
    (wrongPeriod.creditable prevention).established false = true ∧
    fault.retainsPay.established false = true ∧
    outside.retainsPay.established false = true ∧
    durationOpen.retainsPay.established = false ∧ durationOpen.retainsPay.established false = false := by decide


end GermanLegalLean.Verification.ServiceRemunerationCases
