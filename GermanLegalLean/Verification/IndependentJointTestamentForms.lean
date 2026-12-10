import GermanLegalLean.Statutes.BGB.JointTestamentForms

namespace GermanLegalLean.Verification.IndependentJointTestamentForms

open GermanLegalLean.BGB
open GermanLegalLean.BGB.EmergencyMayoralTestament (MayorAuthority MayoralAttempt Witness)
open GermanLegalLean.BGB.EmergencyWitnessTestament (WitnessAttempt DangerOfDeath SeaVoyage)
open GermanLegalLean.BGB.InheritanceAcceptance (Observed)
open GermanLegalLean.BGB.JointTestamentForms
open GermanLegalLean.BGB.TestamentaryDesignations (Will)
open GermanLegalLean.BGB.TestamentaryDesignations.Execution (Facts)

private def primary : Will :=
  ⟨⟨"Nachlasssache H14","Errichtungsakte desselben Paarwillens",870,.yes⟩,
    "Gemeinschaftliche Verfügung H14-Q","Hanna Vogt",Observed.at 312⟩
private def later : Will := {primary with testator := "Saskia Vogt",executed := Observed.at 354}
private def sameHearing : Will := {later with executed := Observed.at 312}
private def minutesLater : Will := {later with executed := Observed.at 319}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def capacity (w : Will) : TestamentaryCapacity.Assessment :=
  ⟨w.id,w.testator,w.executed.time.getD 0,some 51,⟨.noCoveredCauseAfterReview,.no,.no,.no,.no⟩⟩
private def marriage : JointInstrument :=
  ⟨personal primary,personal later,"Status der eingetragenen Ehe H14",.spouses .yes,.yes⟩
private def date := Std.Time.PlainDate.ofYearMonthDayClip 2035 4 14
private def writing : HandwrittenTestament.Review :=
  ⟨personal primary,capacity primary,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.complete date,.unknown,.unknown,.unknown⟩,⟨.complete "Wesselholt",.unknown,.unknown,.unknown⟩⟩
private def signing : Countersignature :=
  ⟨personal later,capacity later,.yes,.yes,.givenAndFamilyName .yes,.yes,
    ⟨.complete date,.unknown,.unknown,.unknown⟩,⟨.complete "Wesselholt",.unknown,.unknown,.unknown⟩⟩
private def commonText : JointHandwritten := ⟨marriage,.first,writing,signing⟩

private def witness (name : String) : Witness :=
  ⟨primary.id,name,312,.yes,.no,.no,.yes,.yes,.yes,[],.yes⟩
private def minutes : EmergencyMayoralTestament.Record :=
  ⟨primary.id,"Gemeindeniederschrift H14-Q",312,.yes,.yes,.signed .yes,.noCureAfterReview,.german⟩
private def authority : MayorAuthority := ⟨"Bürgermeisterin Mara Brix","Wesselholt",.yes,.incumbent .yes⟩
private def firstParticipant : MayoralAttempt :=
  ⟨personal primary,capacity primary,authority,⟨[witness "Roman Oltmann",witness "Maike Jensen"],.yes⟩,
    minutes,.declarationToMayor .yes,.no,.no,.yes,.yes,.yes,.yes,.yes,.yes⟩
private def witnessAttempt : WitnessAttempt :=
  ⟨personal primary,capacity primary,⟨[witness "Roman Oltmann",witness "Maike Jensen",witness "Petra Gold"],.yes⟩,
    minutes,.yes,.yes,.unknown,.unknown,"Notfallanordnung für den Gemeinschaftsnachlass",.yes,.yes⟩
private def emergency (other : Will := sameHearing) : JointEmergency :=
  ⟨{marriage with second := personal other},.first,.mayor firstParticipant,
    ⟨personal other,capacity other,minutes.record,.yes,.yes⟩⟩
private def danger : DangerOfDeath := ⟨primary.id,primary.testator,312,.yes,.excludedAfterReview⟩
private def sea : SeaVoyage :=
  ⟨primary.id,primary.testator,"MS Frühlingswind","Seereise N442",312,.yes,.yes,.yes⟩

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 26000
set_option maxHeartbeats 53000000

theorem both_makers_are_personal_and_registered_partnership_has_its_own_eligibility :
    let partners := {marriage with couple := .registeredPartners .yes}
    let secondUnknown := {marriage with second.mode := .unknown}
    (marriage.qualified spousesSource).established ∧
    (partners.qualified spousesSource).established ∧ partners.married.established false ∧
    ({marriage with couple := .other}.qualified spousesSource).established false ∧
    opened ({marriage with couple := .unknown}.qualified spousesSource) ∧
    opened (secondUnknown.qualified spousesSource) :=
  by decide +kernel

theorem one_qualifying_mayoral_or_witness_emergency_does_not_replace_the_other_persons_form :
    let joined := emergency sameHearing
    let beforeWitnesses := {joined with mainEmergency := .dangerWitness danger witnessAttempt}
    let maritime := {joined with mainEmergency := .maritime sea witnessAttempt}
    let declined := {joined with additional.personallyUsedAndSatisfiedThisNotarialSubstituteForm := .no}
    let foreignRecord := {joined with additional.minutes := "Fremde Niederschrift"}
    joined.onePersonSuffices.established ∧ beforeWitnesses.onePersonSuffices.established ∧
    maritime.mainEmergency.validAtExecution.established ∧ maritime.sufficient.established false ∧
    declined.sufficient.established false ∧ foreignRecord.sufficient.established false :=
  by decide +kernel

theorem countersigning_must_be_personal_and_adopt_just_this_text_while_their_note_has_its_own_result :
    let omitted := {commonText with counter.date := ⟨.omitted,.no,.unknown,.unknown⟩}
    let earlier := {later with executed := Observed.at 300}
    let tooSoon := { commonText with
      joint.second := personal earlier
      counter.declaration := personal earlier
      counter.capacity := capacity earlier }
    commonText.sufficient.established ∧
    ({commonText with counter.signedByOwnHand := .no}.sufficient).established false ∧
    ({commonText with counter.sameStatementAdopted := .no}.sufficient).established false ∧
    tooSoon.sufficient.established false ∧ omitted.sufficient.established ∧
    omitted.findings.any (fun row =>
      row.id == "2267-countersignature-date-and-place-are-recorded" && row.guard.established false) :=
  by decide +kernel

theorem a_shared_emergency_hearing_allows_two_successive_personal_declarations :
    let sameFile := emergency minutesLater
    sameFile.mainEmergency.validAtExecution.established ∧
    (sameFile.joint.qualified emergencySource).established ∧
    (sameFile.additional.capacity.mayMakeWill sameFile.additional.declaration.will).established ∧
    sameFile.sufficient.established ∧
    (sameFile.eventTime == some 319) ∧ (emergency sameHearing).sufficient.established ∧
    ({sameFile with additional.minutes := "Andere Niederschrift"}.sufficient).established false :=
  by decide +kernel

theorem a_factually_documented_signature_note_remains_established_when_capacity_is_barred :
    let unable := { signing.capacity with cognition := ⟨.impairedConsciousness .yes,.no,.no,.yes,.yes⟩ }
    let entered := {commonText with counter.capacity := unable}
    let id := "2267-countersignature-date-and-place-are-recorded"
    (entered.counter.date.recorded "Datum" (fun _ => true)).established ∧
    (entered.counter.place.recorded "Ort" (!·.isEmpty)).established ∧
    entered.sufficient.established false ∧
    entered.findings.any (fun row => row.id == id && row.guard.established) :=
  by decide +kernel

theorem only_the_actually_qualified_second_declarant_is_named_for_the_emergency :
    let e := emergency sameHearing
    let reverse : JointEmergency := ⟨{e.joint with first := e.joint.second,second := e.joint.first},
      .second,e.mainEmergency,e.additional⟩
    reverse.onePersonSuffices.established ∧
    reverse.findings.any (fun row => row.id == "2266-statutory-emergency-condition-only-for-one-declarant-is-sufficient" &&
      row.outcome == "Die Notsituation im Sinne des geprüften Formwegs ist nur bei Hanna Vogt belegt. Beide Beteiligten haben in der einschlägigen Form erklärt." &&
      row.guard.established) :=
  by decide +kernel

#print axioms both_makers_are_personal_and_registered_partnership_has_its_own_eligibility
#print axioms one_qualifying_mayoral_or_witness_emergency_does_not_replace_the_other_persons_form
#print axioms countersigning_must_be_personal_and_adopt_just_this_text_while_their_note_has_its_own_result
#print axioms a_shared_emergency_hearing_allows_two_successive_personal_declarations
#print axioms a_factually_documented_signature_note_remains_established_when_capacity_is_barred
#print axioms only_the_actually_qualified_second_declarant_is_named_for_the_emergency

end GermanLegalLean.Verification.IndependentJointTestamentForms
