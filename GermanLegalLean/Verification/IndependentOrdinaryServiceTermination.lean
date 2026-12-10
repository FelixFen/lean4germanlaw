import GermanLegalLean.Statutes.BGB.EmploymentNoticePeriods

namespace GermanLegalLean.BGB.IndependentOrdinaryServiceTermination

open AvoidanceGrounds (Moment)
open EmploymentNoticePeriods ServiceNoticePeriods
open LeaseNoticeEvidence (Access)
open ServiceContractDuration (Review RelationshipKind Notice)
open ServiceContracts (ServiceRef)
open Std.Time

set_option maxHeartbeats 24000000
set_option maxRecDepth 16000

private def civil (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,seconds⟩

private def tick (m : Moment) : Tick := m.tick?.getD 0
private def at29 (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400) := civil 2029 m d second
private def at31 (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400) := civil 2031 m d second
private def archive : ServiceRef := ⟨"C81", "Ansel Kolb", "Archiv Ufer", "Selbstständige Farbkontrolle"⟩
private def employment : ServiceRef := ⟨"E43", "Ria Benali", "Atlas Scan", "Digitalisierung"⟩
private def begins := civil 2023 3 3
private def asOf := civil 2031 12 15

private def relationship (ref : ServiceRef) (kind : RelationshipKind) : Review :=
  ⟨⟨ref,asOf,.occurred begins,.yes,.yes,.yes⟩,kind⟩

private def declared (ref : ServiceRef) (fromEmployer : Bool) (access : Moment) : Notice :=
  let (sender,recipient) := if fromEmployer then (ref.recipient,ref.provider) else (ref.provider,ref.recipient)
  let id := "Ordentliche Kündigung " ++ ref.agreement
  ⟨ref,id,sender,recipient,.occurred access,
    some (.assessed ⟨id,recipient,⟨tick access,tick access,.yes,.yes⟩,.yes⟩),.termination,{},.yes⟩

private def nonEmployment (pay : PayPeriod) (access endTime : Moment) (week : Option WorkingWeek := none) :
    NonEmploymentReview :=
  let n := declared archive false access
  ⟨relationship archive (.otherService .yes),n,⟨archive,n.id,access,endTime⟩,pay,.yes,week⟩

private def weeklyCalendar : WorkingWeek :=
  ⟨archive,"Bremen",.yes,⟨(at29 1 1 0).day,"Bremen",.yes⟩ :: [⟨(at29 1 2 0).day,"Bremen",.no⟩]⟩

theorem daily_weekly_and_monthly_access_boundaries :
    ((nonEmployment .daily (at29 2 8 28400) (at29 2 10 0)).daily).established ∧
    ((nonEmployment .daily (at29 2 8 28400) (at29 2 9 0)).daily).established false ∧
    ((nonEmployment .weekly (at29 1 2 86399) (at29 1 7 0) (some weeklyCalendar)).weekly).established ∧
    ((nonEmployment .weekly (at29 1 3 0) (at29 1 7 0) (some weeklyCalendar)).weekly).established false ∧
    ((nonEmployment .monthly (at29 2 15 86399) (at29 3 1 0)).monthly).established ∧
    ((nonEmployment .monthly (at29 2 16 0) (at29 3 1 0)).monthly).established false := by decide

theorem six_week_quarter_limit_and_distinct_main_occupation :
    let quarter := civil 2030 10 1
    let given := at29 6 9 41400
    let ordinary := nonEmployment (.notByTimePeriod .no) given given
    let main := nonEmployment (.notByTimePeriod .yes) given (at29 6 24 0)
    ((nonEmployment .quarterlyOrLonger (civil 2030 8 19) quarter).quarterEnd).established ∧
    ((nonEmployment .quarterlyOrLonger (civil 2030 8 20) quarter).quarterEnd).established false ∧
    ((nonEmployment .quarterlyOrLonger (civil 2030 8 19) (civil 2030 9 29)).quarterEnd).established false ∧
    ordinary.independentOfPeriods.established ∧ main.twoWeeks.established ∧ main.independentOfPeriods.established false ∧
    ({ordinary with pay := .notByTimePeriod .unknown}.independentOfPeriods.established = false) := by decide

private def employmentNotice (fromEmployer : Bool) (access endTime : Moment) (years : Nat)
    (probation : Probation := .noAgreement .yes) : StatutoryNotice :=
  let n := declared employment fromEmployer access
  ⟨relationship employment (.employment .yes),n,⟨employment,n.id,access,endTime⟩,probation,
    some ⟨employment,n.id,employment.recipient,access,.found years,.yes⟩,.yes⟩

theorem employer_seniority_changes_end_month_at_eighth_anniversary :
    let before := employmentNotice true (at31 3 2 0) (at31 6 1 0) 7
    let anniversary := employmentNotice true (at31 3 3 0) (at31 6 1 0) 8
    let later := employmentNotice true (at31 3 3 0) (at31 7 1 0) 8
    let employee := employmentNotice false (at31 3 3 0) (at31 4 16 0) 8
    (before.forSeniority .five).established ∧
    (anniversary.forSeniority .five).established false ∧
    (anniversary.forSeniority .eight).established false ∧
    (later.forSeniority .eight).established ∧ employee.regular.established ∧
    (employee.forSeniority .eight).established false := by decide

private def proportionateTrial : Probation :=
  .trial ⟨employment,at29 3 8 0,at29 9 15 0,.dayStart,.yes,.yes⟩

theorem probation_has_a_six_month_limit_even_for_a_longer_agreement :
    let previous := employmentNotice true (at29 9 7 86399) (at29 9 22 0) 0 proportionateTrial
    let trialContract := {previous.employment with agreement := {previous.employment.agreement with concluded := .occurred (at29 3 8 0)}}
    let last := {previous with employment := trialContract}
    let following := employmentNotice true (at29 9 8 0) (at29 9 23 0) 0 proportionateTrial
    let subsequent := {following with employment := trialContract}
    last.duringProbation.established ∧ subsequent.duringProbation.established false ∧
    ({last with probation := .noAgreement .yes}.duringProbation.established false) := by decide

private def flexible : StatutoryNotice :=
  employmentNotice true (civil 2023 5 3) (civil 2023 5 11) 0

private def tariff : TariffReview :=
  ⟨employment,"TV Fotoarchiv Ziff. 13",⟨.weeks 1,.anyDay⟩,.yes,.yes,.yes,.yes,.yes,.yes⟩

theorem normative_tariff_or_valid_agreed_adoption_controls_timing :
    let adopted := {tariff with ruleAppliesNormativelyForBothParties := .no,employeeBound := .no,employerBound := .no}
    (tariff.timing flexible).established ∧
    (adopted.timing flexible).established ∧
    ({adopted with applicationAgreedBetweenTheseParties := .no}.timing flexible).established false ∧
    ({adopted with employmentWithinTerritorialAndPersonalScope := .no}.timing flexible).established false := by decide

private def roster : EmployerSize :=
  let fullTime := (List.range 18).map fun i => StaffEntry.mk s!"Vollkraft {i}" (.worker 2400)
  ⟨employment,fullTime ++ [⟨"Vera",.worker 1500⟩,⟨"Ines",.worker 1800⟩,⟨"Uta",.worker 1200⟩,⟨"Ahmed",.training⟩],.yes⟩

private def aboveTwenty : EmployerSize :=
  {roster with ordinaryRoster := roster.ordinaryRoster.map fun a =>
    if a.employee == "Ines" then {a with role := .worker 1801} else a}

private def smallAgreement : IndividualAgreement := {
  ref := employment
  clause := "Vier Wochen ohne Bindung an Monatsmitte oder Monatsschluss"
  schedule := ⟨.weeks 4,.anyDay⟩
  personallyAgreedForThisEmployment := .yes
  shortensSection622Paragraph1 := .yes
  offersAtLeastFourWeeksUnderClause := .yes
  employeePeriodIsLongerForSameSituation := .no
  temporary := some ⟨employment,.no,.yes⟩
  staff := some roster
}

theorem weighted_workforce_and_minimum_term_are_independent :
    let boundary := employmentNotice true (civil 2023 6 3) (civil 2023 7 2) 0
    roster.quarters boundary = some 80 ∧ aboveTwenty.quarters boundary = some 81 ∧
    (smallAgreement.shorter boundary).established ∧
    ({smallAgreement with staff := some aboveTwenty}.shorter boundary).established false ∧
    (smallAgreement.shorter flexible).established false := by decide

theorem temporary_work_and_symmetry_match_the_pinned_conditions :
    let temporary := {smallAgreement with
      schedule := ⟨.weeks 1,.anyDay⟩
      offersAtLeastFourWeeksUnderClause := .no
      temporary := some ⟨employment,.yes,.no⟩}
    let continued := {temporary with temporary := some ⟨employment,.yes,.yes⟩}
    let longer := {smallAgreement with schedule := ⟨.weeks 6,.anyDay⟩,longerThanApplicableStatutoryPeriods := .yes}
    let extended := employmentNotice false (civil 2023 6 3) (civil 2023 7 16) 0
    (temporary.shorter flexible).established ∧ (continued.shorter flexible).established false ∧
    (longer.longer extended).established ∧
    ({longer with employeePeriodIsLongerForSameSituation := .yes}.longer extended).established false := by decide

theorem small_employer_clause_respects_seniority :
    let senior := employmentNotice true (at31 3 3 0) (at31 4 3 0) 8
    let employerUnknown := {senior with seniority := none}
    let employee := employmentNotice false (at31 3 3 0) (at31 4 3 0) 8
    (senior.forSeniority .eight).established false ∧
    (smallAgreement.shorter senior).established false ∧
    !(smallAgreement.shorter employerUnknown).established ∧ !(smallAgreement.shorter employerUnknown).established false ∧
    (smallAgreement.shorter employee).established := by decide

theorem conflicting_short_clause_leaves_four_week_floor_open :
    let fourWeeksGiven := employmentNotice true (civil 2023 6 3) (civil 2023 7 2) 0
    let actualClause := {smallAgreement with schedule := ⟨.weeks 3,.anyDay⟩}
    let smallResult := actualClause.smallAllows fourWeeksGiven
    let shorterResult := actualClause.shorter fourWeeksGiven
    !smallResult.established ∧ !smallResult.established false ∧
    !shorterResult.established ∧ !shorterResult.established false ∧
    smallResult.premises.any (fun p => p.evidence == .disputed) := by decide

private def paper : Form.DeclarationFacts := {actualDocument := .yes,handwrittenNameSignature := .yes}
private def qualified : Form.DeclarationFacts := {
  actualDocument := .no
  actualElectronicDocument := .yes
  addedName := .yes
  ownQualifiedSignature := .yes
  certifiedQualifiedSignature := .no
  certifiedHandwrittenElectronicSignature := .no
  certifiedHandwrittenElectronicMark := .no
}
private def noSubstitution : Form.Facts := {
  jointNotarialRecording := .no
  recordedOffer := .no
  judicialSettlement := .no
}
private def form (writing : Form.Facts) (kind : ServiceContractDuration.ExitForm) : EmploymentFormReview :=
  ⟨flexible.employment,{flexible.notice with form := kind,documents := writing}⟩

theorem employment_ending_requires_paper_or_applicable_written_substitute :
    let written := {noSubstitution with declarations := .single paper}
    let qes := {noSubstitution with declarations := .single qualified}
    let bilateral := {noSubstitution with declarations := .bilateral paper paper,samePaperDocument := .yes}
    (form written .termination).writingObserved.established ∧
    (Form.electronicForm qes).established ∧
    (form qes .termination).electronicExcluded.established ∧
    (form qes .termination).writingObserved.established false ∧
    (form bilateral .mutualAgreement).writingObserved.established ∧
    (form written .mutualAgreement).writingObserved.established false := by decide


end GermanLegalLean.BGB.IndependentOrdinaryServiceTermination
