import GermanLegalLean.Statutes.BGB.JointTestamentCustody
import GermanLegalLean.Statutes.BGB.JointTestamentWithdrawal

namespace GermanLegalLean.Verification.IndependentInteractionOfJointWillRules

open GermanLegalLean GermanLegalLean.BGB
open JointTestamentForms (JointInstrument)
open JointTestamentInterdependence (DispositionPair Interdependence Result)
open JointTestamentWithdrawal (Scope BenefitChoice Survivor LaterRoute NewWillAttempt LivingNotice)
open JointTestamentCustody (JointReturn)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentCustodyAndReturn (ActualReturn Storage)
open TestamentRevocationSequence (SubsequentRevocation)

private def a : Will := ⟨⟨"Sache H77","Sonderregel über das gemeinsame Testament",1800,.yes⟩,
  "Gemeinsames Testament H77","Anne Lüth",Observed.at 110⟩
private def b : Will := {a with testator := "Inga Lüth",executed := Observed.at 130}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def joint : JointInstrument := ⟨personal a,personal b,"Ehe H77",.spouses .yes,.yes⟩
private def pair : DispositionPair := ⟨joint,
  ⟨a.id,"Erbeinsetzung H77-1",a.testator,.heirAppointment,.yes,some ⟨b.testator,.yes⟩⟩,
  ⟨a.id,"Erbeinsetzung H77-2",b.testator,.heirAppointment,.yes,some ⟨a.testator,.yes⟩⟩⟩
private def linked : Interdependence := ⟨pair,.dependencyEstablished .yes⟩
private def scope : Scope := ⟨linked,.first,.yes⟩

private def ownNewWill : Will := {a with id := "Einseitige neue Erklärung H77-3",executed := Observed.at 440}
private def newWill : TestamentRevocation.RevocationByWill := ⟨
  ⟨a,.individualDisposition pair.first.clause .yes,a.testator,ownNewWill.id,440,.yes⟩,
  .separatelyVerified ownNewWill .yes,"Einzelaufhebung H77-4",.yes,.yes⟩
private def unilateralNewWill : NewWillAttempt :=
  ⟨newWill,⟨a.testator,b.testator,440,.yes,.yes⟩⟩
private def importedRevocation : Result := ⟨linked,.first,.revocation (.testamentary newWill)⟩

private def stored : Storage := ⟨a,"Gemeinsame Urschrift S9","Nachlassgericht Beeskow",.notarial,
  .otherOfficialCustody,⟨"Gemeinsame Aufnahme in Verwahrung C17",250,.yes⟩,.yes,.yes,none⟩
private def delivered : ActualReturn := ⟨a.review.caseId,stored.original,stored.authority,
  .testatorPersonally a.testator .yes,⟨"Abholung durch Anne M22",950,.yes⟩,.yes,.yes⟩
private def definitiveJointCheck : JointReturn := ⟨
  ⟨joint,stored,.yes⟩, delivered, {delivered with recipient := .otherPerson a.testator}, .onePersonalRelease⟩
private def afterDeath : Survivor := ⟨scope,
  ⟨b.testator,⟨"Beleg Tod Inga B45",740,.yes⟩,.yes⟩,a.testator,.yes⟩
private def disclaimer : BenefitChoice := ⟨a.id,pair.second.clause,b.testator,a.testator,
  ⟨"Ausschlagung am Gericht P17",840,.yes⟩,.disclaims,.yes,.yes⟩
private def simplyReturned : LaterRoute := .afterDisclaiming disclaimer (some (.returned stored delivered))

private def declaration : Occurrence := ⟨"Persönliche notarielle Abgabe V90",605,.yes⟩
private def arrival : Occurrence := ⟨"Rechtlicher Zugang bei Inga V91",620,.yes⟩
private def living : LivingNotice := ⟨a.testator,b.testator,a.id,pair.first.clause,declaration,
  .yes,.yes,.yes,{jointNotarialRecording := .yes,judicialSettlement := .no},
  .separatelyAssessed declaration.name b.testator arrival .yes,
  ⟨a.testator,b.testator,605,.yes,.yes⟩,⟨a.testator,b.testator,620,.yes,.yes⟩⟩
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 23000
set_option maxHeartbeats 57000000

theorem a_new_will_barred_during_both_lifetimes_cannot_pass_for_a_special_revocation :
    (unilateralNewWill.barred scope).established &&
    ((SubsequentRevocation.testamentary newWill).revokesClause a pair.first.clause "Befund").established &&
    opened importedRevocation.otherIneffective := by decide +kernel

theorem a_survivors_disclaimer_does_not_make_the_individual_release_a_joint_return :
    definitiveJointCheck.qualifiedRelease.established false &&
    (afterDeath.findings simplyReturned).any (fun row =>
      row.id == "2271-survivor-has-exercised-cancellation-after-disclaimer" &&
      row.guard.established false && row.eventAt.isNone) &&
    (afterDeath.findings simplyReturned).any (fun row =>
      row.id == "2271-exact-disclaimer-opens-a-separate-right-to-cancel" && row.supported) := by decide +kernel

theorem a_real_notarial_special_revocation_preserves_its_actual_access_time_for_the_correct_counterpart :
    (living.effective scope).established &&
    (living.coupledEffect scope).otherIneffective.established &&
    (living.coupledEffect scope).findings.any (fun row =>
      row.id == "2270-nullity-or-revocation-of-the-linked-disposition-invalidates-the-other" &&
      row.supported && row.eventAt == some 620) &&
    ({living with personallyMade := .no}.coupledEffect scope).otherIneffective.established false &&
    opened ({living with lifeAtReceipt.actingAlive := .unknown}.coupledEffect scope).otherIneffective :=
  by decide +kernel

#print axioms a_real_notarial_special_revocation_preserves_its_actual_access_time_for_the_correct_counterpart
#print axioms a_new_will_barred_during_both_lifetimes_cannot_pass_for_a_special_revocation
#print axioms a_survivors_disclaimer_does_not_make_the_individual_release_a_joint_return

end GermanLegalLean.Verification.IndependentInteractionOfJointWillRules
