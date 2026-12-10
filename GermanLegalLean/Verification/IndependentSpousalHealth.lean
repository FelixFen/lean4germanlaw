import GermanLegalLean.Statutes.BGB.SpousalHealthProcedure
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.Independent.SpousalHealth2026

open GermanLegalLean
open GermanLegalLean.BGB
open SpousalHealthAuthority SpousalHealthProcedure
open KinshipAndParentage (Event)
open MarriageImpediments (Key)
open AvoidanceGrounds (Moment)
open Std.Time

set_option maxRecDepth 16000
set_option maxHeartbeats 38000000

private def date (y : Int) (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  (⟨PlainDate.ofYearMonthDayClip y m d, second⟩ : Moment).tick?.getD 0

private def key : Key := ⟨"Ehe B71", "Christa Rohde", "Benjamin Rohde"⟩
private def episode : EpisodeId := ⟨key, "Krankheitsvorgang H73", key.first, key.second⟩
private def dayOfOnset : Tick := date 2028 2 29 38700
private def certificateDate : Tick := date 2028 3 1 41000
private def last : Tick := date 2028 8 29 86399
private def primary : HealthPeriod :=
  ⟨episode, "Dr. Hedda König", "Bescheinigung K73", dayOfOnset, certificateDate, last, .yes, .yes⟩

private def firstReference := "Erste Inanspruchnahme I14"

private def firstExercise (d : HealthPeriod) (id : String := firstReference) : InitialExercise :=
  ⟨episode, id, d.doctor, Event.known d.certifiedLatestOnset, .yes, .yes,
    some ⟨d.record,d.certifiedAt,d.certifiedLatestOnset⟩⟩

private def hearing (time : Tick) (doc : String := primary.doctor) : TreatingPhysician :=
  ⟨episode, doc, time, .yes⟩

private def review (q : Tick) (act : SpousalHealthAuthority.Subject := .medical .treatment .consent primary.doctor) : Review :=
  ⟨⟨episode, q, date 2020 1 5, .yes, .yes, .unconsciousness, .yes, .yes, .no, some (firstExercise primary)⟩,
    ⟨episode, "Behandlungsangelegenheit B34", q, act⟩,
    hearing q, .absent .yes, .absent .yes, .absent .yes, some primary⟩

private def base : Review := review (date 2028 4 15)
private def proved (r : Review) (val : Bool := true) : Bool := r.scopeRule.guard.established val
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def finding (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun row => row.id == id && row.guard.established polarity

theorem physical_condition_and_current_marital_status_cannot_be_substituted_for_legal_incapacity :
    proved base &&
    proved {base with episode.legalInabilityDueToCauseAtReview := .no} false &&
    openGuard {base with episode.legalInabilityDueToCauseAtReview := .unknown}.scopeRule.guard &&
    proved {base with episode.cause := .other} false &&
    proved {base with episode.spousesLiveApart := .yes} false &&
    proved {base with episode.marriageLegallyExistsAtReview := .no} false &&
    finding ({base with episode.legalInabilityDueToCauseAtReview := .no}.exclusionRules)
      "recovery-excludes-spousal-health-authority" := by decide

theorem the_documented_six_calendar_months_run_from_onset_and_include_only_the_certified_last_tick :
    let border := review last
    let after := review (last + 1)
    proved border && proved after false &&
    finding after.exclusionRules "expiry-excludes-spousal-health-authority" &&
    openGuard {after with period := none}.scopeRule.guard &&
    openGuard {border with period := some {primary with endMatchesApplicableSixCalendarMonths := .unknown}}.scopeRule.guard := by decide

theorem the_institutional_measure_needs_an_independent_duration_and_the_specific_approval_referral :
    let boundary := {base with item.request := .institutional .yes .yes}
    let exceeds := {base with item.request := .institutional .yes .no}
    let ownSort := {base with item.request := .institutional .no .yes}
    let unmeasured := {base with item.request := .institutional .yes .unknown}
    proved boundary && proved exceeds false && proved ownSort false &&
    openGuard unmeasured.scopeRule.guard &&
    (CorrespondingRule.institutionalApproval.applies boundary).established &&
    (CorrespondingRule.medicalApproval.applies boundary).established false &&
    (CorrespondingRule.institutionalApproval.applies base).established false := by decide

private def objection (r : Review) (kind : PrivateBarrier) (spouseKnows doctorKnows : Evidence) :
    PrivateBarrierFinding :=
  let recorded := if kind == .proxy then "Vollmacht W17" else "Ablehnung L14"
  ⟨episode, episode.patient, recorded, r.item.matter, kind,
    Event.known (date 2028 3 19), .yes,
    ⟨episode, recorded, r.item.matter, r.item.atTime, episode.spouse, r.physician.doctor,
      spouseKnows, doctorKnows⟩⟩

theorem the_same_matter_changes_when_either_participant_actually_learns_the_proxy :
    let early := {base with proxy := .entry (objection base .proxy .no .no) .yes}
    let later := review (date 2028 4 16)
    let reachedByDoctor := {later with proxy := .entry (objection later .proxy .unknown .yes) .yes}
    let reachedBySpouse := {later with proxy := .entry (objection later .proxy .yes .unknown) .yes}
    let unknownAtDifferentTime := {later with proxy := early.proxy}
    proved early &&
    proved reachedByDoctor false && proved reachedBySpouse false &&
    finding reachedByDoctor.exclusionRules "known-proxy-excludes-spousal-health-authority" &&
    openGuard unknownAtDifferentTime.scopeRule.guard &&
    proved {later with rejection := .entry (objection later .rejection .yes .no) .yes} false := by decide

theorem a_different_physicians_knowledge_or_a_different_matter_does_not_establish_this_bar :
    let details := objection base .proxy .no .yes
    let wrong := {details with knowledge.doctor := "Anderer Arzt"}
    let unknownCorner := {base with proxy := .entry wrong .yes}
    let elsewhere := {base with proxy := .entry {details with matter := "Andere Angelegenheit"} .yes}
    let specificDenied := {base with proxy := .entry {details with legallyCoversThisSpouseOrMatter := .no} .yes}
    openGuard unknownCorner.scopeRule.guard &&
    openGuard elsewhere.scopeRule.guard && proved specificDenied &&
    !(finding unknownCorner.exclusionRules "known-proxy-excludes-spousal-health-authority") := by decide

private def appointment (when : Tick) (current : Evidence := .yes) : CareAppointment :=
  ⟨episode, "Bestellung T424", "Ralf Hoffmann", "Betreuungsgericht Nordufer",
    base.item.matter, Event.known when, current, .yes⟩

theorem later_appointment_blocks_exercise_only_from_its_effective_time_and_matching_scope :
    let appointed := date 2028 4 17
    let before := {base with appointment := .entry (appointment appointed) .yes}
    let exact := review appointed
    let still := {exact with appointment := .entry (appointment appointed) .yes}
    let endedForSameEpisode := {exact with appointment := .entry (appointment appointed .no) .yes}
    let unrelated := {exact with appointment := .entry {appointment appointed with coversThisMatter := .no} .yes}
    proved before && proved still false && proved unrelated &&
    finding still.exclusionRules "appointed-carer-excludes-spousal-health-authority" &&
    finding endedForSameEpisode.exclusionRules "exercise-barred-from-the-relevant-carers-appointment" &&
    finding endedForSameEpisode.exclusionRules "appointed-carer-excludes-spousal-health-authority" false := by decide

private def contract : ProviderContract :=
  ⟨episode, "Vertrag R51", "Klinik Kienfurt", .urgentRehabilitation, .yes⟩

theorem assignments_to_benefit_only_the_linked_provider_and_health_episode :
    let assertClaim := {base with item.request := .claim .assert "Versicherung K75" .yes}
    let assignment := {base with item.request := .claim (.assign contract) "Versicherung K75" .yes}
    let unqualified := {base with item.request := .claim (.demandPayment
      {contract with legallyQualifiesUnderNumberTwo := .no}) "Versicherung K75" .yes}
    let unsupported := {base with item.request := .claim (.assign contract) "Versicherung K75" .unknown}
    proved assertClaim && proved assignment && proved unqualified false &&
    openGuard unsupported.scopeRule.guard &&
    proved {base with item.request := .service .enforce {contract with caseId.episode := "Andere Krankheit"}} false := by decide

private def disclosure : RecordsRequest :=
  ⟨episode, base.item.matter, "Unterlagen A50", episode.spouse, base.physician.doctor,
    .authorizeTransfer, .yes, some "Ergotherapiepraxis S8"⟩

theorem only_the_similarly_linked_records_and_recipient_count_for_disclosure :
    (disclosure.rule base).guard.established &&
    ({disclosure with thirdParty := none}.rule base).guard.established false &&
    ({disclosure with requester := episode.patient}.rule base).guard.established false &&
    openGuard ({disclosure with relatesToReviewedHandlingMatter := .unknown}.rule base).guard &&
    ({disclosure with provider := "Fremder Arzt"}.rule base).guard.established false := by decide

private def file (d : HealthPeriod) (which : String) (r : Review) : ProceduralFile :=
  let f : PhysicianInvocation :=
    ⟨episode, which, r.item.matter, d.doctor, episode.spouse, Event.known d.certifiedLatestOnset,
      .yes, .yes, .yes, .yes⟩
  let c : WrittenCertificate :=
    ⟨f.id, d.record, d.doctor, Event.known d.certifiedAt, some d.certifiedLatestOnset, .yes, .yes⟩
  let p : Presentation :=
    ⟨f.id, c.record, f.spouse, Event.known (d.certifiedAt + 1), .yes⟩
  let a : WrittenAssurance :=
    ⟨f.id, episode, "Versicherung zu " ++ d.record, f.spouse, f.doctor, Event.known (d.certifiedAt + 5),
      .yes, .yes⟩
  let h : DocumentHandover :=
    ⟨f.id, c.record, a.record, f.spouse, Event.known (d.certifiedAt + 6)⟩
  ⟨f, some c, some p, some a, some h⟩

private def completed (d : ProceduralFile) (r : Review) : Bool :=
  finding (d.rules r) "physician-handed-over-document-containing-certificate-and-assurances"

theorem genuinely_further_exercise_does_not_reset_the_documentation_duties :
    let initial := file primary firstReference base
    let justFurther := {initial with invocation.initialDocumentationForThisEpisode := .no}
    completed initial base && proved base &&
    finding (initial.rules base) "physician-must-obtain-written-assurance-of-no-prior-exercise" &&
    finding (justFurther.rules base) "physician-must-obtain-written-assurance-of-no-prior-exercise" false &&
    finding ({initial with assurances := none}.rules base)
      "physician-handed-over-document-containing-certificate-and-assurances" false == false &&
    !(completed {initial with handover := some ⟨initial.invocation.id, primary.record,
      "Andere Versicherung", episode.spouse, Event.known (certificateDate + 20)⟩} base) := by decide

theorem an_invocation_before_the_wedding_cannot_support_initial_medical_documentation :
    let r := {base with episode.weddingAt := date 2028 3 12}
    let early := file primary firstReference r
    dayOfOnset < r.episode.weddingAt ∧
    finding (early.rules r) "physician-owes-written-certification" false ∧
    finding (early.rules r) "physician-handed-over-document-containing-certificate-and-assurances" false := by decide

theorem use_of_a_second_certification_cannot_reset_the_deadline_of_the_same_episode :
    let second : HealthPeriod := ⟨episode, "Dr. Moritz Wilke", "Zweitbescheinigung K98",
      date 2028 8 1, date 2028 8 2, date 2029 2 1 86399, .yes, .yes⟩
    let after := review (date 2028 8 30)
    let firstFile := file primary firstReference after
    let secondFile := file second "Erneute Inanspruchnahme I15" after
    let overwritten := {after with period := some second}
    let skipped := {after with episode.initialExercise := none}
    completed firstFile after ∧
    finding (secondFile.rules overwritten) "physician-handed-over-document-containing-certificate-and-assurances" false ∧
    finding (secondFile.rules overwritten) "physician-must-obtain-written-assurance-of-no-prior-exercise" false ∧
    proved after false ∧ openGuard overwritten.scopeRule.guard ∧ openGuard skipped.scopeRule.guard := by decide

theorem treatment_consent_is_linked_to_the_patient_will_and_court_compatibility_rules :
    let consent := base
    let prohibit := {base with item.request := .medical .intervention .prohibit base.physician.doctor}
    let receive := {base with item.request := .medical .treatment .receiveInformation base.physician.doctor}
    (CorrespondingRule.patientDirective.applies consent).established &&
    (CorrespondingRule.discussion.applies prohibit).established &&
    (CorrespondingRule.medicalApproval.applies prohibit).established &&
    (CorrespondingRule.medicalApproval.applies receive).established false &&
    (CorrespondingRule.wishes.applies receive).established := by decide

#print axioms physical_condition_and_current_marital_status_cannot_be_substituted_for_legal_incapacity
#print axioms the_documented_six_calendar_months_run_from_onset_and_include_only_the_certified_last_tick
#print axioms the_institutional_measure_needs_an_independent_duration_and_the_specific_approval_referral
#print axioms the_same_matter_changes_when_either_participant_actually_learns_the_proxy
#print axioms a_different_physicians_knowledge_or_a_different_matter_does_not_establish_this_bar
#print axioms later_appointment_blocks_exercise_only_from_its_effective_time_and_matching_scope
#print axioms assignments_to_benefit_only_the_linked_provider_and_health_episode
#print axioms only_the_similarly_linked_records_and_recipient_count_for_disclosure
#print axioms genuinely_further_exercise_does_not_reset_the_documentation_duties
#print axioms an_invocation_before_the_wedding_cannot_support_initial_medical_documentation
#print axioms use_of_a_second_certification_cannot_reset_the_deadline_of_the_same_episode
#print axioms treatment_consent_is_linked_to_the_patient_will_and_court_compatibility_rules

theorem later_divorce_closes_current_authority_while_earlier_handover_remains_proven :
    let during := base
    let archived := file primary firstReference during
    let afterDivorce := {review (date 2028 5 1) with episode.marriageLegallyExistsAtReview := .no}
    completed archived during &&
    proved afterDivorce false &&
    completed archived afterDivorce := by decide

#print axioms later_divorce_closes_current_authority_while_earlier_handover_remains_proven

end GermanLegalLean.Independent.SpousalHealth2026
