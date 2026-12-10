import GermanLegalLean.Statutes.BGB.EmergencyWitnessTestament

namespace GermanLegalLean.Independent.EmergencyTestamentForms

open GermanLegalLean.BGB
open EmergencyMayoralTestament EmergencyWitnessTestament
open InheritanceAcceptance (Observed)
open TestamentaryCapacity (Assessment)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)

set_option maxRecDepth 21000
set_option maxHeartbeats 30000000

private def w : Will :=
  ⟨⟨"Notfallakte Z30","Formfragen einer Nottestamentserrichtung",1000,.yes⟩,
    "Testament Z30","Jana Adams",Observed.at 610⟩
private def declaration : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def capable : Assessment := ⟨w.id,w.testator,610,some 54,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def official : MayorAuthority := ⟨"Bürgermeisterin Lea Horn","Gemeinde B",.yes,.incumbent .yes⟩
private def observer (who : String) : Witness := ⟨w.id,who,610,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def first := observer "Petra Wege"
private def second := observer "Britta Klar"
private def third := observer "Cem Wolf"
private def two : WitnessGroup := ⟨[first,second],.yes⟩
private def three : WitnessGroup := ⟨[first,second,third],.yes⟩
private def minutes : Record :=
  ⟨w.id,"Protokoll P4",610,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def beforeMayor : MayoralAttempt :=
  ⟨declaration,capable,official,two,minutes,.declarationToMayor .yes,
    .no,.no,.yes,.unknown,.no,.no,.no,.yes⟩
private def beforeWitnesses : WitnessAttempt :=
  ⟨declaration,capable,three,minutes,.yes,.yes,.no,.unknown,"Radvermächtnis an T. Moor",.yes,.yes⟩
private def paired (atTime : Tick) : PresentationOfLastWill :=
  .delivered "Umschlag F" w.testator official.person (Observed.at atTime) .closedWriting .yes .yes
private def isolated : Isolation :=
  ⟨w.id,w.testator,"Gemeinschaftshaus an abgerissener Zufahrt","Gemeinde B",610,.yes,.yes,.no,.yes⟩
private def peril : DangerOfDeath := ⟨w.id,w.testator,610,.yes,.excludedAfterReview⟩
private def sailing : SeaVoyage := ⟨w.id,w.testator,"Deutsche Reederei: Fährschiff L3","Fahrt L6",610,.yes,.yes,.yes⟩
private def cure : ProtocolRepair :=
  .limitedRecordingError "Fehler bei der Aufnahme des gebilligten Wortlauts in die Niederschrift" [.officialDetails] .yes .yes
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem public_office_local_jurisdiction_and_actual_distinct_witnesses_are_independent :
    beforeMayor.emergency.established ∧
    ({beforeMayor with mayor.testatorWasInThatMunicipality := .no}.emergency).established false ∧
    ({beforeMayor with mayor.legalRole := .incumbent .no}.emergency).established false ∧
    ({beforeMayor with mayor.legalRole := .representative .yes "Vertretungsbefugnis nach Gemeinderecht" .no}.emergency).established ∧
    ({beforeMayor with mayor.legalRole := .representative .no "Vertretungsbefugnis nach Gemeinderecht" .yes}.emergency).established false ∧
    ({beforeMayor with witnesses.members := [first,first]}.emergency).established false ∧
    ({beforeMayor with witnesses.members := [first,{second with person := official.person}]}.emergency).established false ∧
    ({beforeMayor with witnesses.members := [first,{second with appointedExecutorInThisWill := .yes}]}.emergency).established false := by
  decide

theorem mayoral_concern_does_not_follow_from_after_the_fact_justification_and_warning_is_separate :
    ({beforeMayor with concernWasObjectivelyJustified := .no}.emergency).established ∧
    ({beforeMayor with concernWasObjectivelyJustified := .no}.validDespiteUnfoundedConcern).established ∧
    ({beforeMayor with concreteConcernOfDeathBeforeNotary := .no, concernWasObjectivelyJustified := .yes}.emergency).established false ∧
    openGuard ({beforeMayor with concreteConcernOfDeathBeforeNotary := .unknown}.emergency) ∧
    (beforeMayor.findings.any (fun row => row.id == "2249-mayor-has-given-the-specific-statutory-sunset-warning" && row.guard.established false)) := by
  decide

theorem signing_inability_formal_modes_and_personal_execution_are_separately_checked :
    ({beforeMayor with record.testatorSignature := .replaced .yes .yes}.emergency).established ∧
    ({beforeMayor with record.testatorSignature := .replaced .no .yes}.emergency).established false ∧
    ({beforeMayor with presentation := paired 610}.emergency).established ∧
    ({beforeMayor with presentation := paired 610,capacity.completedAge := some 16}.emergency).established false ∧
    ({beforeMayor with presentation := paired 610,testatorStatesUnableToRead := .yes}.emergency).established false ∧
    ({beforeMayor with declaration.mode := .representative "Angehöriger" .yes}.emergency).established false := by
  decide

theorem exceptional_isolation_creates_both_forms_while_still_requiring_a_qualified_concrete_place :
    let noConcern := {beforeMayor with concreteConcernOfDeathBeforeNotary := .no}
    (isolated.beforeMayor noConcern).established ∧
    (isolated.beforeWitnesses beforeWitnesses).established ∧
    noConcern.emergency.established false ∧
    ({isolated with municipality := "Fremde Gemeinde"}.beforeMayor noConcern).established false ∧
    ({isolated with atHearing := 609}.beforeWitnesses beforeWitnesses).established false ∧
    ({isolated with notarialExecutionConsiderablyHindered := .no}.beforeWitnesses beforeWitnesses).established false ∧
    ({isolated with extraordinaryCircumstancesCutOffLocation := .no}.beforeWitnesses beforeWitnesses).established false := by
  decide

theorem actual_three_witnesses_and_predicted_inaccessibility_of_mayoral_form_matter :
    (peril.beforeWitnesses beforeWitnesses).established ∧
    ({peril with deathIsSoImminentMayoralExecutionLikelyImpossible := .no}.beforeWitnesses beforeWitnesses).established false ∧
    ({peril with atHearing := 620}.beforeWitnesses beforeWitnesses).established false ∧
    openGuard ({peril with deathIsSoImminentMayoralExecutionLikelyImpossible := .unknown}.beforeWitnesses beforeWitnesses) ∧
    (peril.beforeWitnesses {beforeWitnesses with witnesses.members := [first,second,second]}).established false ∧
    (peril.beforeWitnesses {beforeWitnesses with oralLastWillBeforeAllThree := .no}).established false := by
  decide

theorem other_languages_require_known_proficiency_in_each_role_and_documentation_is_a_distinct_duty :
    let other := {beforeWitnesses with record.language := .other "Dänisch"}
    other.foreignLanguage.established ∧
    (peril.beforeWitnesses other).established ∧
    (other.findings.any (fun row => row.id == "2250-the-required-proficiency-in-the-other-language-is-documented" &&
      row.guard.established false)) ∧
    (peril.beforeWitnesses {other with witnesses.members := [first,{second with knowsLanguageOfRecordSufficiently := .no},third]}).established false ∧
    (peril.beforeWitnesses {other with testatorKnowsLanguageOfRecordSufficiently := .no}).established false := by
  decide

theorem the_german_vessel_and_outside_domestic_port_are_required_at_the_same_sea_event :
    (sailing.beforeWitnesses beforeWitnesses).established ∧
    ({sailing with shipIsGerman := .no}.beforeWitnesses beforeWitnesses).established false ∧
    ({sailing with shipOutsideDomesticPort := .no}.beforeWitnesses beforeWitnesses).established false ∧
    ({sailing with testatorAboardDuringSeaVoyage := .no}.beforeWitnesses beforeWitnesses).established false ∧
    ({sailing with testator := "Anderer Reisender"}.beforeWitnesses beforeWitnesses).established false ∧
    ({sailing with atHearing := 612}.beforeWitnesses beforeWitnesses).established false := by
  decide

theorem no_repair_by_association_for_a_second_proved_or_unverified_recording_defect :
    let correctedMayor := {beforeMayor with record.officialRecordDetailsSatisfied := .no,record.repair := cure}
    let correctedOral := {beforeWitnesses with record.officialRecordDetailsSatisfied := .no,record.repair := cure}
    let missingForMayor := {correctedMayor with witnesses.members := [first,{second with signedThisRecord := .no}]}
    let missingForOral := {correctedOral with witnesses.members := [first,second,{third with signedThisRecord := .no}]}
    correctedMayor.regularRecord.established false ∧
    correctedMayor.curedRecord.established ∧
    correctedMayor.emergency.established ∧
    (peril.beforeWitnesses correctedOral).established ∧
    missingForMayor.emergency.established false ∧
    (peril.beforeWitnesses missingForOral).established false ∧
    openGuard ({missingForOral with witnesses.members := [first,second,{third with signedThisRecord := .unknown}]}
      |> peril.beforeWitnesses) ∧
    ({correctedMayor with record.written := .no}.emergency).established false := by
  decide

theorem a_personal_written_delivery_must_be_bound_to_the_same_execution_event :
    ({beforeMayor with presentation := paired 610}.emergency).established ∧
    ({beforeMayor with presentation := paired 279}.emergency).established false ∧
    ({beforeMayor with presentation := paired 619}.emergency).established false := by
  decide

private def withDirectRoles : WitnessAttempt :=
  let assigned : Witness := {third with
    benefitsUnderThisWill := .yes
    appointedExecutorInThisWill := .yes
    directAppointments := [⟨"Unmittelbare Zuwendung C",.benefit,.yes⟩,
      ⟨"Bestellung als Vollstrecker V",.testamentaryExecution,.yes⟩]}
  {beforeWitnesses with witnesses.members := [first,second,assigned]}

theorem direct_benefit_and_executor_appointment_are_checked_per_disposition :
    (peril.beforeWitnesses withDirectRoles).established ∧
    withDirectRoles.constitutive.established ∧
    (peril.beforeWitnesses {withDirectRoles with disposition := "Unmittelbare Zuwendung C"}).established false ∧
    (peril.beforeWitnesses {withDirectRoles with disposition := "Bestellung als Vollstrecker V"}).established false ∧
    openGuard (peril.beforeWitnesses {withDirectRoles with otherIndirectBenefitsAndExclusionsClearedForThisDisposition := .unknown}) := by
  decide

theorem a_mistaken_forecast_requires_all_identified_witnesses_and_the_legal_analogy :
    let who := [first.person,second.person,third.person]
    let assumed := {peril with
      deathIsSoImminentMayoralExecutionLikelyImpossible := .no
      mistakenConcern := .jointlyHeld who .yes .yes}
    (assumed.beforeWitnesses beforeWitnesses).established ∧
    openGuard ({assumed with mistakenConcern := .jointlyHeld who .yes .unknown}.beforeWitnesses beforeWitnesses) ∧
    ({assumed with mistakenConcern := .jointlyHeld (who.take 2) .yes .yes}.beforeWitnesses beforeWitnesses).established false ∧
    ({assumed with mistakenConcern := .jointlyHeld (who.take 2 ++ ["Andere Person"]) .yes .yes}.beforeWitnesses beforeWitnesses).established false ∧
    ({assumed with mistakenConcern := .jointlyHeld who .no .yes}.beforeWitnesses beforeWitnesses).established false := by
  decide

private def disputedGuard (g : Guard) : Bool :=
  openGuard g && g.gaps.any (·.evidence == .disputed)

theorem an_inconsistent_witness_role_blocks_the_assigned_route_and_the_conflict_is_visible :
    let entry : WitnessAppointment := ⟨"Benennung als Vollstrecker Q",.testamentaryExecution,.yes⟩
    let conflicted := {second with directAppointments := [entry]}
    let acknowledged := {conflicted with appointedExecutorInThisWill := .yes}
    let actual := {conflicted with appointedExecutorInThisWill := .unknown}
    let mayorG := fun witness => ({beforeMayor with witnesses.members := [first,witness]}).emergency
    let duplicate := {actual with directAppointments := [entry,⟨entry.disposition,.testamentaryExecution,.no⟩]}
    let forClause := {beforeWitnesses with
      witnesses.members := [first,third,duplicate]
      disposition := entry.disposition}
    disputedGuard (mayorG conflicted) ∧
    (mayorG acknowledged).established false ∧
    (mayorG actual).established false ∧
    disputedGuard (peril.beforeWitnesses forClause) ∧
    (peril.beforeWitnesses {forClause with disposition := beforeWitnesses.disposition}).established := by
  decide

#print axioms public_office_local_jurisdiction_and_actual_distinct_witnesses_are_independent
#print axioms mayoral_concern_does_not_follow_from_after_the_fact_justification_and_warning_is_separate
#print axioms signing_inability_formal_modes_and_personal_execution_are_separately_checked
#print axioms exceptional_isolation_creates_both_forms_while_still_requiring_a_qualified_concrete_place
#print axioms actual_three_witnesses_and_predicted_inaccessibility_of_mayoral_form_matter
#print axioms other_languages_require_known_proficiency_in_each_role_and_documentation_is_a_distinct_duty
#print axioms the_german_vessel_and_outside_domestic_port_are_required_at_the_same_sea_event
#print axioms no_repair_by_association_for_a_second_proved_or_unverified_recording_defect
#print axioms a_personal_written_delivery_must_be_bound_to_the_same_execution_event
#print axioms direct_benefit_and_executor_appointment_are_checked_per_disposition
#print axioms a_mistaken_forecast_requires_all_identified_witnesses_and_the_legal_analogy
#print axioms an_inconsistent_witness_role_blocks_the_assigned_route_and_the_conflict_is_visible

end GermanLegalLean.Independent.EmergencyTestamentForms
