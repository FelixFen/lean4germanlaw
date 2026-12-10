import GermanLegalLean.Statutes.BGB.TestamentaryExecutorAssumption

namespace GermanLegalLean.BGB.IndependentExecutorAssumption

open InheritanceAcceptance (Observed)
open TestamentaryExecutorAssumption

private def init : Appointment :=
  ⟨⟨⟨⟨"Nachlass B54", "Unabhängige Gegenprobe", 210, .yes⟩,
       "Testament vom 4. März", "Gerrit Seifert", Observed.at 12⟩,
      "Nachlass N83", "Vollstreckungsanordnung E15", 44, Observed.at 44,
      .yes, "Nachlassgericht Wiesenau", .yes⟩,
    "Heike Jovanović", "Ernennung E374", Observed.at 48, .yes⟩

private def awake : PersonFacts :=
  {completedAge := some 51,pathologicalDisorder := .no,unconscious := .no,temporaryDisturbance := .no}
private def eligibility (t : Tick) (assetCare : Evidence := .no) : Suitability :=
  ⟨init.ref,t,t,.yes,awake,assetCare⟩
private def election (choice : Choice) (id : String) (issued accessible : Tick) : Election :=
  ⟨init.ref,id,init.context.probateCourt,choice,Observed.at issued,Observed.at accessible,.yes,.no,.no,
    some ⟨init.ref,id,issued,awake⟩⟩
private def acceptEarly := election .acceptance "Annahme 112" 102 120
private def acceptLater := election .acceptance "Annahme 128" 138 146
private def decline := election .refusal "Ablehnung 273" 134 149
private def deadline : CourtDeadline := ⟨init.ref,init.context.probateCourt,
  "Vermächtnisnehmerin Teodora", "Antrag H88", "Beschluss R20",
  Observed.at 74,Observed.at 76,Observed.at 82,.yes,.yes,160⟩
private def proceeding (qualification : Suitability) (elections : List Election)
    (term : DeadlineReview := .noneVerified) : Proceedings :=
  ⟨init,[qualification],elections,.yes,term⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem office_assumption_uses_exact_capacity_date_and_only_asset_care :
    let healthOnly := eligibility 120
    let assets := eligibility 120 .yes
    let oldAssets := {assets with findingAt := 102}
    let temporaryAbstention := {healthOnly with relevantTimeVerified := .unknown}
    let limited := {healthOnly with capacity := {awake with completedAge := some 16}}
    let incapacitated := {healthOnly with capacity := {awake with completedAge := some 6}}
    let wrongAppointment := {assets with appointment := {assets.appointment with person := "Andere betreute Person"}}
    ((proceeding healthOnly [acceptEarly]).officeBegins acceptEarly).established = true ∧
    ((proceeding assets [acceptEarly]).officeBegins acceptEarly).established false = true ∧
    openBy ((proceeding oldAssets [acceptEarly]).officeBegins acceptEarly) = true ∧
    openBy ((proceeding temporaryAbstention [acceptEarly]).officeBegins acceptEarly) = true ∧
    openBy ((proceeding wrongAppointment [acceptEarly]).officeBegins acceptEarly) = true ∧
    (limited.capacity.limited 120).established = true ∧ (limited.eligible init).established false = true ∧
    (incapacitated.capacity.incapable 120).established = true ∧ (incapacitated.eligible init).established false = true := by decide

theorem court_receipt_comes_after_death_and_election_cannot_be_conditional_or_timed :
    let p := proceeding (eligibility 120) [acceptEarly]
    let condition := {acceptEarly with conditional := .yes}
    let fixedDate := {decline with timeDetermined := .yes}
    let wrongCourt := {decline with court := "Betreuungsgericht Wiesenau"}
    let beforeDeath := {acceptEarly with made := Observed.at 39}
    let sameTime := {acceptEarly with made := Observed.at init.context.fall}
    (p.acceptance acceptEarly |>.bind (·.accepted.time)) = some 120 ∧
    (decline.formallyValid init).established = true ∧
    (condition.formallyValid init).established false = true ∧ (fixedDate.formallyValid init).established false = true ∧
    (beforeDeath.formallyValid init).established false = true ∧ (wrongCourt.formallyValid init).established false = true ∧
    openBy (sameTime.formallyValid init) = true := by decide

theorem earlier_election_is_independent_of_later_distinct_choices_but_same_identity_conflicts :
    let earlierRefusal := election .refusal "Ablehnung 106" 97 112
    let conflictingFoundTime := {acceptEarly with received := Observed.at 122}
    let firstAccepted := proceeding (eligibility 120) [decline,acceptEarly]
    let firstDeclined := proceeding (eligibility 120) [acceptEarly,earlierRefusal]
    let bothSameId := proceeding (eligibility 120) [conflictingFoundTime,acceptEarly]
    let futureLater := {firstAccepted with appointment := {init with context := {init.context with
      will := {init.context.will with review := {init.context.will.review with asOf := 124}}}}}
    (firstAccepted.officeBegins acceptEarly).established = true ∧ (firstAccepted.effective decline).established false = true ∧
    (firstDeclined.effective earlierRefusal).established = true ∧ (firstDeclined.officeBegins acceptEarly).established false = true ∧
    (futureLater.officeBegins acceptEarly).established = true ∧
    openBy (bothSameId.officeBegins acceptEarly) = true := by decide

theorem judicial_expiry_is_separate_from_the_time_of_the_writing_and_depends_on_lack_of_timely_acceptance :
    let last := election .acceptance "Annahme am letzten Tag" 143 159
    let tooLate := {last with received := Observed.at 160}
    let soon := proceeding (eligibility 159) [last] (.reviewed deadline)
    let late := proceeding (eligibility 160) [tooLate] (.reviewed deadline)
    let missing := {(proceeding (eligibility 160) [] (.reviewed deadline)) with decisionHistoryComplete := .unknown}
    let unauthorized := {late with term := .reviewed {deadline with applicantIsInterestedPerson := .no}}
    let before := {missing with appointment := {init with context := {init.context with
      will := {init.context.will with review := {init.context.will.review with asOf := 159}}}}}
    (deadline.applies init).established = true ∧
    (soon.officeBegins last).established = true ∧ soon.deemedRefusal.established false = true ∧
    (late.officeBegins tooLate).established false = true ∧ late.deemedRefusal.established = true ∧
    openBy missing.deemedRefusal = true ∧ before.deemedRefusal.established false = true ∧
    (unauthorized.officeBegins tooLate).established = true ∧ unauthorized.deemedRefusal.established false = true := by decide

theorem the_canonical_file_resolves_timing_and_no_unrecorded_approval_creates_the_office :
    let empty := proceeding (eligibility 120) [] (.reviewed deadline)
    let incomplete := {empty with decisionHistoryComplete := .unknown}
    let recorded := proceeding (eligibility 120) [acceptEarly] (.reviewed deadline)
    let withCondition := {acceptEarly with conditional := .yes}
    let conditioned := {recorded with elections := [withCondition]}
    let outsideEvidence := {acceptEarly with conditional := .yes,submission := none}
    (empty.officeBegins acceptEarly).established false = true ∧
    (empty.acceptance acceptEarly).isNone = true ∧ empty.deemedRefusal.established = true ∧
    openBy (incomplete.officeBegins acceptEarly) = true ∧ openBy incomplete.deemedRefusal = true ∧
    (recorded.officeBegins outsideEvidence).established = true ∧ recorded.deemedRefusal.established false = true ∧
    (conditioned.officeBegins acceptEarly).established false = true ∧ conditioned.deemedRefusal.established = true := by decide

theorem effects_of_incapacity_at_issue_and_when_taking_office_depend_on_separate_events :
    let direct := election .acceptance "Unmittelbar bei Gericht" 120 120
    let disordered := {awake with temporaryDisturbance := .yes}
    let affected := {direct with submission := some ⟨init.ref,direct.id,120,disordered⟩}
    let s := {eligibility 120 with capacity := disordered}
    let procedure := proceeding s [affected]
    let unconscious := {affected with submission := some ⟨init.ref,direct.id,120,{awake with unconscious := .yes}⟩}
    let badTime := {direct with submission := some ⟨init.ref,direct.id,119,awake⟩}
    let deteriorated := {awake with pathologicalDisorder := .yes,freeChoiceExcluded := .yes,transientByNature := .no}
    let officeIncapacity := proceeding {eligibility 120 with capacity := deteriorated} [acceptEarly]
    let effectiveRefusal := {officeIncapacity with elections := [decline],suitabilityRecords := []}
    (s.eligible init).established = true ∧ (affected.validWhenMade).established false = true ∧
    (procedure.officeBegins affected).established false = true ∧
    (unconscious.validWhenMade).established false = true ∧
    openBy (badTime.formallyValid init) = true ∧ (acceptEarly.formallyValid init).established = true ∧
    (officeIncapacity.officeBegins acceptEarly).established false = true ∧
    (effectiveRefusal.effective decline).established = true := by decide

theorem independently_dated_eligibility_resolves_the_first_effective_acceptance :
    let earlier := proceeding (eligibility 120) [acceptEarly]
    let later := proceeding (eligibility 146) [acceptLater]
    let combined := {later with elections := [acceptLater,acceptEarly],suitabilityRecords := [eligibility 146,eligibility 120]}
    let contradicted := {combined with suitabilityRecords := [eligibility 120 .yes,eligibility 146,eligibility 120]}
    let tainted := {combined with elections := [{acceptEarly with conditional := .yes},acceptLater]}
    (earlier.officeBegins acceptEarly).established = true ∧
    (later.officeBegins acceptLater).established = true ∧
    (combined.officeBegins acceptEarly).established = true ∧ (combined.officeBegins acceptLater).established false = true ∧
    openBy (contradicted.officeBegins acceptEarly) = true ∧ openBy (contradicted.officeBegins acceptLater) = true ∧
    (tainted.officeBegins acceptLater).established = true := by decide

#print axioms office_assumption_uses_exact_capacity_date_and_only_asset_care
#print axioms court_receipt_comes_after_death_and_election_cannot_be_conditional_or_timed
#print axioms earlier_election_is_independent_of_later_distinct_choices_but_same_identity_conflicts
#print axioms judicial_expiry_is_separate_from_the_time_of_the_writing_and_depends_on_lack_of_timely_acceptance
#print axioms the_canonical_file_resolves_timing_and_no_unrecorded_approval_creates_the_office
#print axioms effects_of_incapacity_at_issue_and_when_taking_office_depend_on_separate_events
#print axioms independently_dated_eligibility_resolves_the_first_effective_acceptance

end GermanLegalLean.BGB.IndependentExecutorAssumption
