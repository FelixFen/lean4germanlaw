import GermanLegalLean.Statutes.BGB.InheritanceContractFormation

namespace GermanLegalLean.Verification.IndependentFormationOfInheritanceContract

open GermanLegalLean GermanLegalLean.BGB
open InheritanceContractFormation
open OrdinaryTestamentForms (Presentation)
open MarriageImpediments (Key)
open PerformanceBreach (Occurrence)

private def capacity (person : String) (age : Nat := 35) : CapacityAt :=
  ⟨person,510,⟨some age,.no,.no,.no,.no,.no⟩,.yes⟩
private def drafter : Party :=
  ⟨"Marta Holt",.testator,.personally "Marta Holt" .yes,.yes,capacity "Marta Holt",.yes,none⟩
private def receiver : Party :=
  ⟨"Joachim Holt",.counterpartyOnly,.personally "Joachim Holt" .yes,.yes,capacity "Joachim Holt",.yes,none⟩
private def closing : Occurrence := ⟨"Abschluss der notariellen Sitzung E16",510,.yes⟩
private def document : Contract :=
  ⟨"Erbvertrag L-82","Amtliche Akte AZ82",drafter,receiver,closing,900,.yes,.yes⟩
private def identify (p : Party) (name : String) : NotarialAppearance :=
  ⟨p.person,p.contribution.appearing,"Verhandlung in Suhl V82",⟨name,510,.yes⟩,.no,.no,.direct .yes⟩
private def commonRecord : NotarialRecord :=
  ⟨document.id,"Verhandlung in Suhl V82","Notar Elias Henke","Papierurkunde P81",
    identify drafter "Anwesenheit Marta",identify receiver "Anwesenheit Joachim",.yes⟩
private def baseline : Review := ⟨document,some commonRecord,none,.yes⟩
private def proxy (p : Party) (name : String) : Party := {p with
  contribution := .represented name .yes
  actorCapacity := capacity name
  separatelyCheckedPrincipalCapacity := some p.actorCapacity }
private def allowedProxy (p : Party) : Review :=
  let counter := proxy p "Aylin Peters"
  ⟨{document with second := counter},some {commonRecord with second := identify counter "Persönlich erschienene Vertreterin"},none,.yes⟩
private def forbiddenProxy : Review :=
  let testator := proxy drafter "Aylin Peters"
  ⟨{document with first := testator},some {commonRecord with first := identify testator "Persönlich erschienene Vertreterin"},none,.yes⟩
private def laterWriting (t : Tick) (p : Presentation) : NotarialDeclaration :=
  .handedWriting "Verschlossenes Schriftstück MZ7" ⟨"Persönliche Übergabe MZ7",t,.yes⟩ p .yes .yes
private def writtenVersion (a : NotarialAppearance) : Review :=
  {baseline with ordinary := some {commonRecord with second := a}}
private def married : Key := ⟨"Ehe der Familie Holt EM1",drafter.person,receiver.person⟩
private def actualCouple : FamilySupport.Couple := ⟨married,510,900,.yes,.yes,.no⟩
private def marital : MarriageContracts.Contract :=
  ⟨married,"Güterstandsvereinbarung M81",.known 510,900,.existing actualCouple,.yes,.yes⟩
private def related : MarriageContracts.JointRecording := ⟨
  marital.id,commonRecord.session,commonRecord.notary,commonRecord.document,
  ⟨drafter.person,drafter.person,commonRecord.session,.known 510,.yes⟩,
  ⟨receiver.person,receiver.person,commonRecord.session,.known 510,.yes⟩,.yes⟩
private def combined : CombinedRecord :=
  ⟨document.id,commonRecord.document,marital,.jointNotarial related,.spouses .yes,.yes,.unknown⟩

private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 20000
set_option maxHeartbeats 50000000

theorem only_the_disposing_party_has_to_act_in_person_and_to_have_unrestricted_capacity :
    baseline.satisfiesAllCheckedRules.established &&
    (allowedProxy receiver).satisfiesAllCheckedRules.established &&
    forbiddenProxy.satisfiesAllCheckedRules.established false &&
    (forbiddenProxy.contract.first.eligibleTestator 510).established &&
    ({baseline with contract.first.actorCapacity.findings.completedAge := some 17}.satisfiesAllCheckedRules).established false &&
    ({baseline with contract.first.actorCapacity.findings := ⟨some 40,.yes,.yes,.no,.no,.no⟩}).satisfiesAllCheckedRules.established false &&
    ({baseline with contract.first.actorCapacity.findings.unconscious := .yes}).satisfiesAllCheckedRules.established false :=
  by decide +kernel

theorem either_side_may_submit_an_established_written_statement_with_its_own_reading_conditions :
    (writtenVersion {commonRecord.second with declaration := laterWriting 510 .closedWriting}).form.established &&
    (writtenVersion {commonRecord.second with session := "Getrennter späterer Notartermin"}).form.established false &&
    (writtenVersion {commonRecord.second with
      declaration := laterWriting 510 .openWriting
      testatorStatesUnableToRead := .yes}).form.established false &&
    (writtenVersion {commonRecord.second with declaration := .direct .yes}).form.established &&
    ({writtenVersion {commonRecord.second with declaration := laterWriting 510 .closedWriting} with
      contract.second.actorCapacity.findings.completedAge := some 17}).form.established false &&
    ({writtenVersion {commonRecord.second with declaration := laterWriting 510 .openWriting} with
      contract.second.actorCapacity.findings.completedAge := some 17}).form.established :=
  by decide +kernel

theorem the_marital_exception_depends_on_this_one_deed_and_preserves_personal_capacity_requirements :
    (combined.satisfies document).established &&
    ({combined with jointDocument := "Andere notarielle Urkunde"}.satisfies document).established false &&
    ({combined with relationship := .other}.satisfies document).established false &&
    ({combined with
      relationship := .engaged .yes
      marriageContract.timing := .intended (.known 620) .yes}.satisfies document).established &&
    ({baseline with
      ordinary := none
      combined := some combined
      contract.first.actorCapacity.findings.completedAge := some 17}).satisfiesAllCheckedRules.established false :=
  by decide +kernel

theorem a_verified_earlier_handover_in_the_same_hearing_respects_the_qualifications_of_its_own_time :
    let sameHearing := {commonRecord with second.declaration := laterWriting 502 .openWriting}
    (sameHearing.together document).established &&
    let earlyAge := {receiver.actorCapacity with atConclusion := 502}
    let sealedWithCapacity : NotarialDeclaration := .handedWritingWithCapacity "Verschlossene Schrift X4" ⟨"Übergabe der Schrift X4",502,.yes⟩
      .closedWriting .yes .yes earlyAge
    let earlierUnconscious := {earlyAge with findings.unconscious := .yes}
    let openButIncapable : NotarialDeclaration := .handedWritingWithCapacity "Offene Schrift X4"
      ⟨"Persönliche zugeordnete Übergabe im Termin",502,.yes⟩ .openWriting .yes .yes earlierUnconscious
    let lateCondition := writtenVersion {commonRecord.second with declaration := openButIncapable}
    (sameHearing.second.permittedDeclaration receiver document).established &&
    opened (writtenVersion {commonRecord.second with declaration := laterWriting 502 .closedWriting}).form &&
    (writtenVersion {commonRecord.second with declaration := sealedWithCapacity}).satisfiesAllCheckedRules.established &&
    lateCondition.form.established && lateCondition.satisfiesAllCheckedRules.established false &&
    (writtenVersion {commonRecord.second with declaration := laterWriting 535 .openWriting}).form.established false := by decide +kernel

#print axioms only_the_disposing_party_has_to_act_in_person_and_to_have_unrestricted_capacity
#print axioms either_side_may_submit_an_established_written_statement_with_its_own_reading_conditions
#print axioms the_marital_exception_depends_on_this_one_deed_and_preserves_personal_capacity_requirements
#print axioms a_verified_earlier_handover_in_the_same_hearing_respects_the_qualifications_of_its_own_time

end GermanLegalLean.Verification.IndependentFormationOfInheritanceContract
