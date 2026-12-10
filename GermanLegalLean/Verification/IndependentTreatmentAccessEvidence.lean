import GermanLegalLean.Statutes.BGB.TreatmentRecordAccess
import GermanLegalLean.Statutes.BGB.TreatmentEvidence

namespace GermanLegalLean.BGB.IndependentTreatmentAccessEvidence

open AvoidanceGrounds (Moment)
open KinshipAndParentage (Event)
open Std.Time
open TreatmentContracts (TreatmentContract TreatmentRef TreatmentEvent MeasureRef)
open TreatmentDocumentation (FileKey)
open TreatmentRecordAccess (RequestKey RequestKind Request Claimant AccessReview AccessDelivery CopyHistory PreviousCopy
  Postmortem Refusal PrivacyReview Presentation Restriction)
open TreatmentEvidence
open TreatmentConsent (Intervention CapacityReview Withdrawal ConsentFile)
open TreatmentDisclosure (DecisionKey Decision Disclosure Content Topic Dialogue)

private def day (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2029 m d,sec⟩

private def time (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Tick :=
  (day m d sec).tick?.getD 0

private def ev (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Event :=
  .known (time m d sec)

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def course : TreatmentRef :=
  ⟨"Behandlungsvertrag K712","Tagesklinik Lohmann","Nadja Mühl","Behandlung Herbst M88"⟩

private def c : TreatmentContract := ⟨course,time 10 15,ev 1 9,.yes,.yes,.yes⟩

private def act (id subject person addressee : String) (mark : Event) : TreatmentEvent :=
  ⟨course,id,subject,person,addressee,mark⟩

private def dossier : FileKey := ⟨course,"Behandlungsakte M88"⟩

private def accessKey (who : String) (kind : RequestKind) : RequestKey :=
  ⟨dossier,"Verlangen V41",who,kind,.entire⟩

private def request (key : RequestKey) (claimant : Claimant) : Request :=
  ⟨key,act "Eingang V41" (key.file.id ++ " · " ++ key.id) key.requester course.provider (ev 2 11 43200),
    claimant,.yes⟩

private def actual (kind : RequestKind) : AccessReview :=
  let key := accessKey course.patient kind
  ⟨request key (.patient .yes),⟨key,[],.yes⟩⟩

private def copied : AccessReview := actual .electronicCopy
private def inspection : AccessReview := actual .inspect

private def storedCopy (receiver : String) (date : Event) : PreviousCopy :=
  ⟨dossier,receiver,.entire,act "Früherer Aktenexport P49" dossier.id course.provider receiver date,.yes⟩

private def history : CopyHistory := ⟨copied.request.key,[],.yes⟩

private def shown : AccessDelivery :=
  let k := inspection.request.key
  ⟨k,act "Tatsächliche Vorlegung Z79" (k.file.id ++ " · " ++ k.id) course.provider k.requester (ev 2 12),.yes,.yes⟩

theorem access_and_first_copy_use_matching_object_recipient_and_before_request :
    (inspection.right c).established ∧ (shown.fulfilled inspection c).established ∧
    ({shown with withoutCulpableDelay := .no}.fulfilled inspection c).established false ∧
    (history.freeFirst copied c).established ∧
    ({history with previous := [storedCopy course.patient (ev 2 10)]}.freeFirst copied c).established false ∧
    ({history with previous := [storedCopy course.patient (ev 2 28)]}.freeFirst copied c).established ∧
    ({history with previous := [storedCopy "Andere Person" (ev 2 10)]}.freeFirst copied c).established ∧
    ({history with previous := [{storedCopy course.patient (ev 2 10) with file := {dossier with id := "Andere Akte"}}]}.freeFirst
      copied c).established ∧
    openGuard ({history with previous := [storedCopy course.patient (ev 2 11 43200)]}.freeFirst copied c) := by decide

private def post (who : String) : Postmortem :=
  ⟨accessKey who .copy,course.patient,ev 2 8,.no,.no⟩

private def afterDeath (who : String) (claimant : Claimant) : AccessReview :=
  let key := accessKey who .copy
  ⟨request key claimant,⟨key,[],.yes⟩⟩

theorem estates_and_relatives_have_distinct_roles_and_follow_the_patients_will :
    let heir := afterDeath "Li Mühl" (.heir (post "Li Mühl") .yes .yes)
    let kin := afterDeath "Caro Mühl" (.closestRelative (post "Caro Mühl") .yes .yes)
    let disallowed := afterDeath "Li Mühl" (.heir {post "Li Mühl" with expressWillOpposesThisAccess := .yes} .yes .yes)
    let wrongInterest := afterDeath "Li Mühl" (.heir (post "Li Mühl") .yes .no)
    let laterDeath := afterDeath "Li Mühl" (.heir {post "Li Mühl" with death := ev 2 28} .yes .yes)
    (heir.right c).established ∧ (heir.reimbursementAfterDeath c (some 2750)).established ∧
    (kin.right c).established ∧ (kin.reimbursementAfterDeath c (some 940)).established ∧
    (disallowed.request.willBlocks c).established ∧ (disallowed.right c).established false ∧
    (wrongInterest.right c).established false ∧ (laterDeath.right c).established false := by decide

private def limited : AccessReview :=
  let k := inspection.request.key
  {inspection with limits := ⟨k,[⟨k,.section "Geschützter Drittbrief D83",.no,.yes⟩],.yes⟩}

private def remainder : AccessReview :=
  let k := {inspection.request.key with portion := .section "Eigene Befunde"}
  ⟨request k (.patient .yes),⟨k,[⟨k,.section "Geschützter Drittbrief D83",.no,.yes⟩],.yes⟩⟩

private def refusal (reasonWhen : Event) : Refusal :=
  let k := inspection.request.key
  let subject := k.file.id ++ " · " ++ k.id
  ⟨k,act "Ablehnung A65" subject course.provider k.requester (ev 2 13),
    some (act "Mitteilung der Gründe B91" subject course.provider k.requester reasonWhen),.yes⟩

private def data : PrivacyReview :=
  ⟨inspection.request.key,course.patient,course.provider,.access,.yes,.yes,.yes⟩

theorem material_partial_restriction_data_law_and_independent_duty_to_explain :
    (limited.right c).established false ∧ (remainder.right c).established ∧
    ((refusal (ev 2 13)).mustGiveReasons limited c).established ∧
    ((refusal (ev 2 13)).reasonsGiven limited c).established ∧
    (data.barred limited c).established ∧ (data.preserved limited c).established false ∧
    ({data with interest := .otherRight}.preserved limited c).established ∧
    (data.barsInspectionFee inspection c).established ∧
    openGuard ({data with nationalRestrictionEffectiveInThisRelationship := .unknown}.preserved limited c) := by decide

-- Gegenbeleg: Mitteilung vom 20. Januar kann die Ablehnung des erst am 11. Februar
-- gestellten Antrags vom 13. Februar nicht schon erfüllen.
theorem reasons_given_before_the_request_cannot_satisfy_later_refusal :
    ((refusal (ev 1 20)).reasonsGiven limited c).established false ∧
    ((refusal (ev 2 14)).reasonsGiven limited c).established := by decide

-- Gegenbeleg: Die gesetzliche Datenschutzinformation ohne Antrag wird selbst
-- bei anerkanntem Anwendungsbereich und demselben Behandlungskontext abgelehnt.
theorem independent_information_without_a_patient_request_respects_the_scope_of_the_bar :
    let noRequest := {limited with request.received.event := {occurred := .no}}
    let information := {data with interest := .notice}
    let noBarrier := {noRequest with limits := inspection.limits}
    (information.preserved noRequest c).established false ∧
    (information.barred noRequest c).established ∧
    (information.preserved noBarrier c).established ∧
    (information.barred noBarrier c).established false ∧
    (information.barsInspectionFee noBarrier c).established false := by decide

private def intervention : Intervention :=
  ⟨⟨course,"Maßnahme M83"⟩,"Untersuchung und Behandlung einer Schulterverletzung",.medicalIntervention,time 2 23 43200,""⟩

private def undertaking : TreatmentEvent :=
  act "Durchführung M83" intervention.position.measure "Ärztin Lale Kar" course.patient (ev 2 23 43200)

private def litigation : LiabilityCase := ⟨intervention,"Aktenzeichen F67",undertaking,undertaking.actor,.yes,.yes⟩

private def injury : Injury := ⟨intervention.position,"Gesundheitsverletzung G64",.health,course.patient,ev 2 24⟩

private def risk : ControlledRisk := ⟨undertaking.id,injury.id,"Gerätekeim R78",.yes,.yes,.yes,.yes⟩

private def novice : Proficiency := ⟨undertaking.id,undertaking.actor,injury.id,.yes,.yes⟩

private def gross : GrossError := ⟨undertaking.id,injury.id,"Grobfehler VF4",.yes,.yes⟩

private def omitted : FindingOmission := ⟨undertaking.id,injury.id,"Befundsicherung BS5",.securing,.yes,.yes,.yes,.yes,.yes,.yes⟩

private def doc : DocumentationProof :=
  ⟨litigation.proceeding,dossier,⟨course,"Gebotene Befundungsmaßnahme 66"⟩,"Gebotener Eintrag DE7",.yes,.yes,.yes,
    .missingEntry dossier .yes⟩

private def contrary : ContraryProof := ⟨litigation.proceeding,intervention,.grossTreatmentErrorCausal gross.errorId injury.id,.yes⟩

theorem risk_and_injury_are_bound_and_causation_is_not_supplied_by_the_risk_presumption :
    (risk.errorPresumed injury litigation c).established ∧
    ({risk with realizedRiskCausedThisInjury := .no}.errorPresumed injury litigation c).established false ∧
    openGuard ({risk with fullyControllableByThisProvider := .unknown}.errorPresumed injury litigation c) ∧
    (risk.errorPresumed {injury with kind := .financialOnly} litigation c).established false ∧
    (risk.errorPresumed {injury with event := ev 2 22} litigation c).established false ∧
    ({risk with procedure := "Anderer Vorgang"}.errorPresumed injury litigation c).established false := by decide

theorem prerequisites_and_contrary_proof_remain_specific_to_type_and_subject :
    (novice.causationPresumed injury litigation c).established ∧
    (novice.causationPresumed {injury with affectedPatient := "Anderer Patient"} litigation c).established false ∧
    openGuard ({novice with treatmentBroughtAboutTheInjury := .unknown}.causationPresumed injury litigation c) ∧
    (gross.causationPresumed injury litigation c).established ∧
    ({gross with fundamentallyCapableOfCausingThisKindOfInjury := .no}.causationPresumed injury litigation c).established false ∧
    (contrary.rebutted litigation (.grossTreatmentErrorCausal gross.errorId injury.id) grossSource).established ∧
    openGuard (contrary.rebutted litigation (.grossTreatmentErrorCausal gross.errorId "Andere Verletzung") grossSource) ∧
    openGuard (contrary.rebutted litigation (.findingOmissionCausal omitted.finding injury.id) findingSource) := by decide

theorem record_and_reaction_duties_are_independent_material_conditions :
    (doc.measurePresumedOmitted litigation c).established ∧
    ({doc with measureIsClinicallyEssential := .no}.measurePresumedOmitted litigation c).established false ∧
    ({doc with problem := .missingEntry {dossier with id := "Fremde Akte"} .yes}.measurePresumedOmitted litigation c).established false ∧
    (omitted.causationPresumed injury litigation c).established ∧
    ({omitted with reactiveResultSufficientlyProbable := .no}.causationPresumed injury litigation c).established false ∧
    ({omitted with omittingSuchActionWouldBeGrosslyWrong := .no}.causationPresumed injury litigation c).established false := by decide

-- Gegenbeleg: Einschlägiges Behandlungsverhältnis und geschuldeter, unterlassener
-- erster Befund. Eine tatsächlich ausgeführte Basismaßnahme gibt es im Beispiel nicht.
theorem complete_omission_does_not_need_positive_performance_but_risk_and_proficiency_do :
    let onlyOmission := {litigation with undertaking.event := {occurred := .no}}
    let sameMeasure := {doc with requiredMeasure := intervention.position}
    (omitted.causationPresumed injury onlyOmission c).established ∧
    (sameMeasure.measurePresumedOmitted onlyOmission c).established ∧
    (risk.errorPresumed injury onlyOmission c).established false ∧
    (novice.causationPresumed injury onlyOmission c).established false := by decide

private def capacity (mark : Tick) : CapacityReview := ⟨intervention,mark,.yes⟩

private def decision : Decision :=
  ⟨⟨intervention,"Einwilligung E67",time 2 21,course.patient,.patient⟩,capacity (time 2 21),none⟩

private def dialogue : Dialogue :=
  ⟨act "Aufklärung A08" intervention.position.measure "Ärztin Lale Kar" course.patient (ev 2 20),
    .inPerson,.trainedPerson .yes,.yes,.yes⟩

private def fullDisclosure : Disclosure :=
  ⟨decision,dialogue,⟨Topic.all.map (⟨·,.yes,.yes⟩),.yes⟩,.noneQualify .yes,
    ⟨decision.key,[],[.whole,.alternatives] ++ Topic.all.map .circumstance⟩⟩

private def insufficient : Disclosure :=
  {fullDisclosure with content := ⟨Topic.all.map (fun t => ⟨t,.yes,if t == .risks then .no else .yes⟩),.yes⟩}

private def backout : Withdrawal :=
  ⟨decision.key.declaration,act "Widerruf W44" intervention.position.measure course.patient course.provider (ev 2 22),.yes,.yes⟩

private def consentFile : ConsentFile :=
  ⟨intervention,act decision.key.declaration intervention.position.measure course.patient course.provider (ev 2 21),
    capacity (time 2 21),.yes,.yes,fullDisclosure.forConsent c,[],.yes⟩

private def consent : TreatmentConsent.Review :=
  ⟨intervention,capacity intervention.boundary,⟨intervention,[],.yes⟩,⟨intervention,.noneAfterAssessment .yes⟩,
    ⟨intervention,.no,.no,.no,.no⟩,some consentFile,.unknown,.no⟩

private def proof : ConsentProof := ⟨litigation.proceeding,consent,fullDisclosure,.yes⟩
private def incompleteProof : ConsentProof := {proof with disclosure := insufficient}
private def hypothetical : HypotheticalConsent := ⟨litigation.proceeding,intervention,.yes,.yes,.no,.yes⟩

theorem consent_burden_and_defective_disclosure_are_distinct_from_individual_counterfactual :
    (proof.burden litigation c).established ∧ (proof.proved litigation c).established ∧
    (incompleteProof.burden litigation c).established ∧ (incompleteProof.proved litigation c).established false ∧
    (hypothetical.proved incompleteProof litigation c).established ∧
    ({hypothetical with plausibleSeriousDecisionConflict := .yes}.proved incompleteProof litigation c).established false ∧
    ({hypothetical with actualAssentApartFromDisclosureEstablished := .no}.canInvoke incompleteProof litigation c).established false := by decide

-- Gegenbeleg: Der geprüfte Widerruf erreicht die Behandelnde vor Durchführung,
-- während die allgemeine Eingabe zur tatsächlichen Zustimmung weiterhin positiv ist.
theorem hypothetical_consent_cannot_set_aside_proven_withdrawal_of_the_same_procedure :
    let withdrawn := {incompleteProof with consent.ordinaryConsent := some {consentFile with withdrawals := [backout]}}
    (consentFile.recordedRefusal intervention c).established false ∧
    ({consentFile with withdrawals := [backout]}.recordedRefusal intervention c).established ∧
    (hypothetical.canInvoke withdrawn litigation c).established false ∧
    (hypothetical.proved withdrawn litigation c).established false ∧
    (hypothetical.proved incompleteProof litigation c).established := by decide

#print axioms access_and_first_copy_use_matching_object_recipient_and_before_request
#print axioms estates_and_relatives_have_distinct_roles_and_follow_the_patients_will
#print axioms material_partial_restriction_data_law_and_independent_duty_to_explain
#print axioms reasons_given_before_the_request_cannot_satisfy_later_refusal
#print axioms independent_information_without_a_patient_request_respects_the_scope_of_the_bar
#print axioms risk_and_injury_are_bound_and_causation_is_not_supplied_by_the_risk_presumption
#print axioms prerequisites_and_contrary_proof_remain_specific_to_type_and_subject
#print axioms record_and_reaction_duties_are_independent_material_conditions
#print axioms complete_omission_does_not_need_positive_performance_but_risk_and_proficiency_do
#print axioms consent_burden_and_defective_disclosure_are_distinct_from_individual_counterfactual
#print axioms hypothetical_consent_cannot_set_aside_proven_withdrawal_of_the_same_procedure

end GermanLegalLean.BGB.IndependentTreatmentAccessEvidence
