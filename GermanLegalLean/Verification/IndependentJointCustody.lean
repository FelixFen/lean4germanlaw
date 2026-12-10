import GermanLegalLean.Statutes.BGB.JointTestamentCustody

namespace GermanLegalLean.Verification.IndependentJointCustody

open GermanLegalLean GermanLegalLean.BGB
open JointTestamentForms (JointInstrument)
open JointTestamentCustody
open TestamentCustodyAndReturn (Storage ActualReturn)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open InheritanceAcceptance (Observed)

private def will (person : String) (when : Tick) : Will :=
  ⟨⟨"Aktenzeichen 6 VI 118/36", "Tatsächliche Rückgabe der Originalurkunde", 1800, .yes⟩,
    "Gemeinschaftliche Urkunde H-92", person, Observed.at when⟩

private def a := will "Esther Lind" 110
private def b := will "Torge Lind" 380
private def personal (w : Will) : Facts := ⟨w, .yes, .personal w.testator .yes⟩
private def common : JointInstrument := ⟨personal a, personal b, "Ehe Lind F11", .spouses .yes, .yes⟩
private def storage : Storage := ⟨a, "Papieroriginal A39", "Nachlassgericht Moorstadt", .notarial,
  .otherOfficialCustody, ⟨"Belegte Aufnahme D11", 480, .yes⟩, .yes, .yes, none⟩
private def matter : JointCustody := ⟨common,storage,.yes⟩
private def release (w : Will) : ActualReturn := ⟨w.review.caseId, storage.original, storage.authority,
  .testatorPersonally w.testator .yes, ⟨"Gemeinsame Entgegennahme G6", 700, .yes⟩, .yes, .yes⟩
private def jointRelease : JointReturn := ⟨matter,release a,release b,.onePersonalRelease⟩
private def holographic : JointReturn := {jointRelease with
  matter.storage.establishedForm := .holographic
  matter.storage.basis := .specialUnder2248}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

theorem the_same_original_needs_both_actual_personal_recipients_and_the_correct_form :
    jointRelease.qualifiedRelease.established &&
    jointRelease.deemedRevocation.established &&
    ({jointRelease with first.recipient := .otherPerson b.testator}).qualifiedRelease.established false &&
    ({jointRelease with second.original := "Andere Urschrift"}).qualifiedRelease.established false &&
    ({jointRelease with matter.storage.establishedForm := .witnesses}).deemedRevocation.established false &&
    ({jointRelease with matter.storage.establishedForm := .mayorEmergency}).deemedRevocation.established &&
    holographic.qualifiedRelease.established && holographic.inconsequentialReturn.established &&
    holographic.deemedRevocation.established false := by decide +kernel

theorem uncertain_or_physically_inconsistent_joint_handover_is_not_completed_and_lpartg_still_applies :
    openGuard ({jointRelease with theirActions := .unknown}.qualifiedRelease) &&
    disputed ({jointRelease with second.handedBack.atTime := 735}.qualifiedRelease) &&
    openGuard ({jointRelease with second.recipient := .unknown}.qualifiedRelease) &&
    ({jointRelease with matter.joint.couple := .registeredPartners .yes}).qualifiedRelease.established &&
    ({jointRelease with matter.joint.couple := .other}.qualifiedRelease).established false := by decide +kernel

theorem admission_of_a_joint_original_is_disputed_if_its_second_contribution_was_later :
    let premature := {matter with storage.admitted.atTime := 300}
    premature.storage.admitted.atTime < b.executed.time.getD 0 ∧
    disputed premature.bound = true ∧ openGuard premature.bound = true ∧
    disputed ({jointRelease with matter := premature}).qualifiedRelease = true ∧
    openGuard ({jointRelease with matter := premature}).qualifiedRelease = true := by decide +kernel

theorem one_original_cannot_be_completely_released_twice_from_the_same_custody :
    let secondReturn := {jointRelease.second with handedBack := ⟨"Vollständige zweite Rückgabe G12", 775, .yes⟩}
    let twice := {jointRelease with
      second := secondReturn
      theirActions := .reviewedJointProcedure .yes}
    twice.first.handedBack.atTime < twice.second.handedBack.atTime ∧
    (twice.first.effectiveRelease twice.matter.storage).established = true ∧
    (twice.second.effectiveRelease twice.matter.secondView).established = true ∧
    disputed twice.deemedRevocation = true ∧ openGuard twice.deemedRevocation = true ∧
    ({twice with second.handedBack.atTime := 700}).deemedRevocation.established = true := by decide +kernel

#print axioms the_same_original_needs_both_actual_personal_recipients_and_the_correct_form
#print axioms uncertain_or_physically_inconsistent_joint_handover_is_not_completed_and_lpartg_still_applies
#print axioms admission_of_a_joint_original_is_disputed_if_its_second_contribution_was_later
#print axioms one_original_cannot_be_completely_released_twice_from_the_same_custody

end GermanLegalLean.Verification.IndependentJointCustody
