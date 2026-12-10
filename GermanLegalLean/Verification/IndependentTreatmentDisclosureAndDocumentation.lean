import GermanLegalLean.Statutes.BGB.TreatmentDisclosure
import GermanLegalLean.Statutes.BGB.TreatmentDocumentation

namespace GermanLegalLean.BGB.IndependentTreatmentDisclosureAndDocumentation

open TreatmentContracts
open TreatmentConsent (Intervention CapacityReview Review Directives AdditionalReview UrgentReview)
open TreatmentDisclosure (DecisionKey Decision Topic Part ExceptionReview Content Disclosure SignedCopy Supplement PatientExplanation)
open TreatmentDocumentation (TreatmentFile EntryKey EntryReview Revision Retention RecordLoss)
open AvoidanceGrounds (Moment)
open KinshipAndParentage (Event)
open Std.Time

private def r : TreatmentRef := ⟨"Kontrakt H28","Gemeinschaftspraxis Landau","Dario Pfeiffer","Knieeingriff K8"⟩
private def c : TreatmentContract := ⟨r,9000000,Event.known 80,.yes,.yes,.yes⟩
private def m : MeasureRef := ⟨r,"Arthroskopie rechts"⟩
private def intervention : Intervention := ⟨m,"Geplanter Eingriff am 12. März",.medicalIntervention,230,""⟩
private def key : DecisionKey := ⟨intervention,"Einwilligung K78",210,r.patient,.patient⟩
private def decision : Decision := ⟨key,⟨intervention,210,.yes⟩,none⟩
private def event (id topic actor recipient : String) (time : Tick) : TreatmentEvent :=
  ⟨r,id,topic,actor,recipient,Event.known time⟩
private def reviewed (k : DecisionKey) : ExceptionReview :=
  ⟨k,[],[.whole,.alternatives,.patientExplanation] ++ Topic.all.map Part.circumstance⟩
private def topics : Content := ⟨Topic.all.map fun t => ⟨t,.yes,.yes⟩,.yes⟩
private def full : Disclosure := ⟨decision,
  ⟨event "Erörterung A9" m.measure "Ärztin Greta Manz" r.patient 182,.inPerson,.trainedPerson .yes,.yes,.yes⟩,
   topics,.compared ["Offene Operation","Arthroskopischer Eingriff"] .yes .yes .yes,reviewed key⟩
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def handout : Supplement := ⟨key,event "Merkblatt M8" m.measure r.provider r.patient 182,⟨event "Merkblatt M8" m.measure r.provider r.patient 182,text⟩,.yes⟩
private def signature : Tick := 205
private def signedCopy : SignedCopy := ⟨key,"Einwilligungsbogen B15",
  event "Unterschrift B15" "Einwilligungsbogen B15" r.patient r.provider signature,.yes,
  event "Abschrift B15" "Einwilligungsbogen B15" r.provider r.patient (signature+1),.yes⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 23000000
set_option maxRecDepth 8192

theorem oral_training_actual_recipient_timing_and_supplement_are_separate :
    let textOnly := {full with dialogue := {full.dialogue with medium := .documentsOnly}}
    let unqualified := {full with dialogue := {full.dialogue with speaker := .trainedPerson .no}}
    let telephone := {full with dialogue := {full.dialogue with medium := .remoteOral .yes}}
    let noDeliberation := {full with dialogue := {full.dialogue with sufficientTimeForDeliberation := .no}}
    let later := {full with dialogue := {full.dialogue with act := event "Verspätetes Gespräch" m.measure r.provider r.patient 214}}
    let incomprehensible := {full with dialogue := {full.dialogue with understandableToThisRecipient := .no}}
    (full.performed c).established = true ∧
    (textOnly.performed c).established false = true ∧ (unqualified.performed c).established false = true ∧
    (telephone.performed c).established = true ∧ (noDeliberation.performed c).established false = true ∧
    (later.performed c).established false = true ∧ (incomprehensible.performed c).established false = true ∧
    (handout.provided full.dialogue key c).established = true ∧
    (handout.provided textOnly.dialogue key c).established false = true := by decide

theorem urgency_alone_or_an_unproved_waiver_does_not_dispense_with_disclosure :
    let withoutConversation := {full with dialogue := {full.dialogue with medium := .documentsOnly}}
    let urgentButPossible := {withoutConversation with exceptions := {reviewed key with findings := [⟨key,.whole,.urgent .yes .no⟩]}}
    let validUrgency := {withoutConversation with exceptions := {reviewed key with findings := [⟨key,.whole,.urgent .yes .yes⟩]}}
    let why := key.declaration ++ " · " ++ Part.whole.label
    let preDecision := event "Ausdrücklicher Verzicht" why r.patient r.provider 151
    let lateWaiver := {withoutConversation with exceptions := {reviewed key with findings :=
      [⟨key,.whole,.expressWaiver {preDecision with event := Event.known 220} .yes .yes⟩]}}
    let openWaiver := {withoutConversation with exceptions := {reviewed key with findings :=
      [⟨key,.whole,.expressWaiver preDecision .yes .unknown⟩]}}
    (urgentButPossible.satisfies c).established false = true ∧
    (validUrgency.owed c).established false = true ∧ (validUrgency.satisfies c).established = true ∧
    (lateWaiver.satisfies c).established false = true ∧ openBy (openWaiver.satisfies c) = true := by decide

theorem copies_belong_to_the_signed_document_and_have_no_timeliness_distinction_in_the_current_model :
    let unrelated := {signedCopy with release := {signedCopy.release with topic := "Anderer Bogen"}}
    let beforeSigning := {signedCopy with release := {signedCopy.release with event := Event.known (signature-1)}}
    let manyWeeksLater := {signedCopy with release := {signedCopy.release with event := Event.known (signature+8*7*86400)}}
    (signedCopy.owed decision c).established = true ∧ (signedCopy.provided decision c).established = true ∧
    (unrelated.provided decision c).established false = true ∧ (beforeSigning.provided decision c).established false = true ∧
    (manyWeeksLater.provided decision c).established = true := by decide

theorem own_discussion_cannot_satisfy_the_providers_duty :
    let selfExplanation := {full with dialogue := {full.dialogue with
      act := event "Patient spricht nur selbst" m.measure r.patient r.patient 182}}
    (selfExplanation.dialogue.speakerQualified c).established false = true ∧
    (selfExplanation.performed c).established false = true := by decide

theorem a_single_unclassified_alternative_leaves_completeness_open :
    let oneListed := {full with alternatives := .compared ["Arthroskopie"] .yes .yes .no}
    let explicitNone := {full with alternatives := .noneQualify .yes}
    let omittedKnown := {full with alternatives := .compared ["Arthroskopie","Offener Eingriff"] .yes .yes .no}
    openBy (oneListed.alternatives.addressed) = true ∧ openBy (oneListed.performed c) = true ∧
    (explicitNone.performed c).established = true ∧ (omittedKnown.performed c).established false = true := by decide

private def authority := "Gesundheitsbevollmächtigte Iris Falk"
private def representedKey : DecisionKey := ⟨intervention,"Entscheidung V19",210,authority,.authorizedRepresentative⟩
private def capacityReview : Review := ⟨intervention,⟨intervention,230,.no⟩,
  ⟨intervention,[],.yes⟩,⟨intervention,.noneAfterAssessment .yes⟩,⟨intervention,.no,.no,.unknown,.unknown⟩,
  none,.otherAuthority ⟨authority,"Gesundheitsvollmacht V19",intervention,210,.yes⟩,.yes⟩
private def representedDecision : Decision := ⟨representedKey,⟨intervention,210,.no⟩,some capacityReview⟩
private def repFull : Disclosure := ⟨representedDecision,{full.dialogue with
  act := event "Erörterung V23" m.measure "Ärztin Greta Manz" authority 182},topics,full.alternatives,reviewed representedKey⟩
private def adapted : PatientExplanation := ⟨representedDecision,.yes,.yes,
  event "Patientenverständliche Erklärung P35" m.measure "Ärztin Greta Manz" r.patient 185,.yes,.yes,reviewed representedKey⟩

theorem a_proper_representative_does_not_replace_explanation_to_a_patient_who_can_receive_it :
    let justForRepresentative := {adapted with act := repFull.dialogue.act}
    let potentialHarm := {adapted with consistentWithPatientWelfare := .no}
    let unclearHarm := {adapted with consistentWithPatientWelfare := .unknown}
    let incapableOfUnderstanding := {adapted with abilityToReceiveInViewOfDevelopmentAndComprehension := .no}
    (repFull.performed c).established = true ∧ (adapted.provided c).established = true ∧
    (justForRepresentative.provided c).established false = true ∧ (potentialHarm.owed c).established false = true ∧
    openBy (unclearHarm.owed c) = true ∧ (incapableOfUnderstanding.owed c).established false = true := by decide

theorem additional_explanation_under_paragraph_five_does_not_apply_to_the_capable_patient :
    let selfCapable := {representedDecision with capacityAtChoice := ⟨intervention,210,.yes⟩}
    let explained := {adapted with decision := selfCapable}
    (selfCapable.properRecipient c).established false = true ∧ (explained.owed c).established false = true := by decide

private def civil (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private def tick (m : Moment) := m.tick?.getD 0
private def archival : TreatmentContract := ⟨r,tick (civil 2055 1 1),Event.known (tick (civil 2028 1 9)),.yes,.yes,.yes⟩
private def dated (ref : TreatmentRef) (id topic actor person : String) (when : Moment) : TreatmentEvent :=
  ⟨ref,id,topic,actor,person,Event.known (tick when)⟩
private def record : TreatmentFile := ⟨⟨r,"Patientenakte K8-A"⟩,.electronic,.yes,.yes⟩
private def entry : EntryKey := ⟨record.key,m,"Arthroskopie Ergebnis 3",.interventionEffect⟩
private def note : EntryReview := ⟨entry,
  dated r "Befund im Eingriffsraum" m.measure "Ärztin Greta Manz" r.patient (civil 2028 2 24),.yes,
  dated r "Arzt protokolliert Befund" entry.id "Ärztin Greta Manz" r.provider (civil 2028 2 25),.yes,.yes,.yes⟩
private def edit : Revision := ⟨entry,note.document,
  dated r "Nachtrag zum Befund" entry.id r.provider r.provider (civil 2028 3 12),.yes,.yes,.yes⟩
private def finished : Retention := ⟨record.key,.occurred (civil 2028 2 29),.yes,.statutoryDefault .yes⟩
private def otherCourse : TreatmentRef := {r with course := "Unverbundene Fußbehandlung F8"}
private def laterFile : TreatmentFile := {record with key := ⟨otherCourse,"Patientenakte F8-B"⟩}
private def laterContract : TreatmentContract := {archival with ref := otherCourse,conclusion := Event.known (tick (civil 2030 1 13))}
private def laterRetention : Retention := ⟨laterFile.key,.occurred (civil 2031 9 17),.yes,.statutoryDefault .yes⟩

theorem document_revisions_preserve_original_and_time_and_entries_belong_to_the_exact_case_file :
    let otherFile := {record with key := ⟨r,"Patientenakte K8-Kopie"⟩}
    let letter := {note with key := {entry with kind := .medicalLetter},clinicallyMaterialForPresentOrFutureTreatment := .no}
    let ordinaryIrrelevant := {note with clinicallyMaterialForPresentOrFutureTreatment := .no}
    let withNoAudit := {record with revisionsSafeguardedElectronically := .no}
    let backdated := {edit with amendment := {edit.amendment with event := Event.known (tick (civil 2028 2 22))}}
    (note.documented record archival).established = true ∧ (note.documented otherFile archival).established false = true ∧
    (letter.owed record archival).established = true ∧ (ordinaryIrrelevant.owed record archival).established false = true ∧
    (edit.permitted record archival).established = true ∧ (edit.permitted otherFile archival).established false = true ∧
    ({edit with originalContentStillRecognizable := .no}.permitted record archival).established false = true ∧
    ({edit with actualAmendmentTimeStillRecognizable := .no}.permitted record archival).established false = true ∧
    (backdated.permitted record archival).established false = true ∧
    (withNoAudit.electronicSafeguards archival).established false = true := by decide

theorem separate_courses_and_alternate_legal_retention_have_separate_ends :
    let afterFirst := civil 2039 1 1
    let alternate := {finished with period := .anotherRule "Konkret einschlägige Sondervorschrift" (civil 2050 1 1) .yes}
    let shorter := {finished with period := .anotherRule "Rechtlich bestätigte kürzere Sonderfrist" (civil 2033 1 1) .yes}
    let unclear := {finished with period := .statutoryDefault .unknown}
    (finished.requiredAt record archival (civil 2038 2 28)).established = true ∧
    (finished.requiredAt record archival (civil 2038 3 1)).established false = true ∧
    (finished.requiredAt record archival afterFirst).established false = true ∧
    (laterRetention.requiredAt laterFile laterContract afterFirst).established = true ∧
    (finished.requiredAt laterFile laterContract afterFirst).established false = true ∧
    (alternate.requiredAt record archival afterFirst).established = true ∧
    (shorter.requiredAt record archival (civil 2033 1 1)).established false = true ∧
    (shorter.requiredAt record archival (civil 2032 12 31)).established = true ∧
    openBy (unclear.requiredAt record archival afterFirst) = true := by decide

theorem a_prior_intervention_and_its_note_do_not_belong_to_the_treatment :
    let beforeTreatment := {note with
      underlyingEvent := dated r "Anderer Eingriff längst vor Behandlungsvertrag" m.measure r.provider r.patient (civil 2027 6 2)
      document := dated r "Notiz vor dem Behandlungsvertrag" entry.id r.provider r.provider (civil 2027 6 3)}
    (beforeTreatment.documented record archival).established false = true := by decide

#print axioms oral_training_actual_recipient_timing_and_supplement_are_separate
#print axioms urgency_alone_or_an_unproved_waiver_does_not_dispense_with_disclosure
#print axioms copies_belong_to_the_signed_document_and_have_no_timeliness_distinction_in_the_current_model
#print axioms own_discussion_cannot_satisfy_the_providers_duty
#print axioms a_single_unclassified_alternative_leaves_completeness_open
#print axioms a_proper_representative_does_not_replace_explanation_to_a_patient_who_can_receive_it
#print axioms additional_explanation_under_paragraph_five_does_not_apply_to_the_capable_patient
#print axioms document_revisions_preserve_original_and_time_and_entries_belong_to_the_exact_case_file
#print axioms separate_courses_and_alternate_legal_retention_have_separate_ends
#print axioms a_prior_intervention_and_its_note_do_not_belong_to_the_treatment

end GermanLegalLean.BGB.IndependentTreatmentDisclosureAndDocumentation
