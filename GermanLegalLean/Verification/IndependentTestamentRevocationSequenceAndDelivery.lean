import GermanLegalLean.Statutes.BGB.TestamentRevocationSequence
import GermanLegalLean.Statutes.BGB.TestamentDelivery

namespace GermanLegalLean.Independent.TestamentRevocationAndDelivery

open GermanLegalLean.BGB
open TestamentRevocation TestamentRevocationSequence TestamentDelivery
open TestamentaryDesignations (Will)
open InheritanceAcceptance (Observed)

set_option maxRecDepth 22000
set_option maxHeartbeats 33000000

private def earlier : Will := ⟨⟨"Nachlassakte D17","Mehrere Verfügungen",1200,.yes⟩,
  "Urkunde A","Otto Schramm",Observed.at 375⟩
private def later : Will := {earlier with id := "Urkunde B",executed := Observed.at 480}
private def revoker : RevocationByWill :=
  ⟨⟨earlier,.individualDisposition "Einsetzung A." .yes,earlier.testator,later.id,480,.yes⟩,
    .separatelyVerified later .yes,"Widerruf von Einsetzung A.",.yes,.yes⟩
private def undo (scope : TargetScope) : SeparateRevocation :=
  ⟨later,scope,later.testator,⟨"Rücknahme der bezeichneten späteren Verfügung",640,.yes⟩,.yes⟩
private def reinstate : RevokedRevocation :=
  ⟨revoker,.externallyAssessed (undo (.individualDisposition revoker.revokingClause .yes)),.legalDoubtAfterReview .yes⟩
private def appointment (will : Will) (clause successor : String) : ScopedDisposition :=
  ⟨will,clause,"Nachlass Otto Schramm","Einheitlicher Vollerbenanteil",.yes,
    .exclusiveAppointment ⟨successor,"Vollerbenposition Z9",.yes⟩⟩
private def mismatch : LaterDisposition :=
  ⟨appointment earlier "Einsetzung A." "Peter Weber",appointment later "Einsetzung K." "Karl Held",.fromExclusiveAppointments⟩
private def restored : RevokedLaterWill :=
  ⟨mismatch,.externallyAssessed (undo (.individualDisposition mismatch.later.clause .yes)),.legalDoubtAfterReview .yes⟩
private def dossier : Dossier := ⟨earlier,"Blatt mit Urschrift W5","Nachlassgericht Aue",.yes,.yes⟩
private def death : DeathReport := ⟨earlier.testator,⟨"Tod D3",710,.yes⟩,.yes⟩
private def holder : HoldingAtDeathNotice := ⟨"Renate Wolf",earlier.id,dossier.document,⟨"Todeskenntnis K4",730,.yes⟩,
  ⟨"Aufnahme des Besitzes anhand des Fundes U5",752,.yes⟩,.yes,.yes,.no⟩
private def received : DeliveredOriginal :=
  ⟨dossier.document,holder.person,dossier.probateCourt,⟨"Tatsächlicher Eingang R8",790,.yes⟩,.yes,.yes⟩
private def storage : OfficialStorage := ⟨"Amt Geyer",.administrativeAuthority .yes,earlier.id,dossier.document,
  ⟨"Amtliche Aufnahme X3",690,.yes⟩,.yes⟩
private def learns : CourtKnowledge :=
  ⟨dossier.probateCourt,earlier.id,dossier.document,⟨"Registrierte gerichtliche Kenntnis Q6",700,.yes⟩,.yes⟩
private def step : Arrangement := ⟨dossier.probateCourt,storage.institution,dossier.document,
  ⟨"Gerichtliche Veranlassung A7",769,.yes⟩,.yes⟩
private def prohibition : OpeningRestriction :=
  ⟨earlier.id,earlier.testator,"Nichteröffnungsanweisung E27",.yes,.forbidsPromptOpeningAfterDeath .yes⟩
private def row (rs : List (Branch String)) (id : String) (when : Tick) : Bool :=
  rs.any (fun x => x.id == id && x.eventAt == some when && x.supported)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputedGuard (g : Guard) : Bool := openGuard g && g.gaps.any (·.evidence == .disputed)

theorem only_revocation_of_the_specific_prior_testamentary_revocation_activates_the_doubt_rule :
    reinstate.defaultEffect.established ∧
    reinstate.finding.eventAt = some 640 ∧
    ({reinstate with undo := .externallyAssessed (undo (.individualDisposition "Unverbundene Regel" .yes))}.defaultEffect).established false ∧
    ({reinstate with first.later := .separatelyVerified later .no}.defaultEffect).established false ∧
    ({reinstate with interpretation := .contraryIntention .yes}.defaultEffect).established false ∧
    openGuard ({reinstate with interpretation := .legalDoubtAfterReview .unknown}.defaultEffect) := by
  decide

theorem later_scope_and_actual_incompatibility_are_independent_of_chronology :
    mismatch.overrides.established ∧ mismatch.finding.eventAt = some 480 ∧
    ({mismatch with later := appointment later "Andere Regel" "Peter Weber"}.overrides).established false ∧
    ({mismatch with later.testament.executed := Observed.at 340}.overrides).established false ∧
    ({mismatch with later.operativeApartFromThisRelationship := .no}.overrides).established false ∧
    openGuard ({mismatch with later.affectedExtent := "Nur Teilumfang"}.overrides) ∧
    ({mismatch with later.estate := "Fremder Nachlass"}.overrides).established false := by
  decide

theorem withdrawing_the_colliding_clause_can_restore_that_extent_with_its_own_later_time :
    restored.defaultEffect.established ∧ restored.finding.eventAt = some 640 ∧
    ({restored with undo := .externallyAssessed (undo (.individualDisposition "Vermächtnis L." .yes))}.defaultEffect).established false ∧
    ({restored with conflict.earlier.operativeApartFromThisRelationship := .no}.defaultEffect).established false ∧
    ({restored with undo := .externallyAssessed {undo .entireTestament with act.atTime := 420}}.defaultEffect).established false ∧
    openGuard ({restored with interpretation := .unknown}.defaultEffect) := by
  decide

theorem delivery_duty_waits_for_both_possession_and_knowledge_and_receipt_is_a_separate_event :
    (holder.duty dossier death).established ∧
    row (holder.findings dossier death) "2259-private-possessor-owes-prompt-delivery-after-learning-of-the-death" 752 ∧
    (holder.promptCompliance dossier death received).established ∧
    (holder.promptCompliance dossier death {received with delivered.atTime := 735}).established false ∧
    ({holder with knewOfThisTestatorsDeath := .no}.duty dossier death).established false ∧
    ({holder with inSpecialOfficialCustodyAtRelevantTime := .yes}.duty dossier death).established false ∧
    (holder.promptCompliance dossier death {received with recipient := "Anderes Gericht"}).established false ∧
    openGuard (holder.promptCompliance dossier death {received with promptlyWithoutCulpableDelay := .unknown}) := by
  decide

theorem a_non_court_custodian_duty_and_the_courts_knowledge_related_action_are_separate :
    (storage.duty dossier death).established ∧
    (learns.mustArrange dossier storage death).established ∧
    row (storage.findings dossier death learns) "2259-probate-court-must-arrange-delivery-from-the-authority" 710 ∧
    openGuard ({learns with courtKnowsAboutThisWill := .unknown}.mustArrange dossier storage death) ∧
    ({storage with custodialKind := .court}.duty dossier death).established false ∧
    (step.arranged dossier storage death learns).established ∧
    ({step with initiated.atTime := 705}.arranged dossier storage death learns).established false := by
  decide

theorem only_the_assigned_prohibition_of_prompt_opening_is_pruned :
    (prohibition.void dossier).established ∧
    ({prohibition with instruction := .neverOpen .yes}.void dossier).established ∧
    ({prohibition with instruction := .allowsPromptOpening .yes}.void dossier).established false ∧
    ({prohibition with placedByTestatorInThisWill := .no}.void dossier).established false ∧
    openGuard ({prohibition with instruction := .unknown}.void dossier) := by
  decide

theorem the_same_registered_institution_cannot_be_both_a_noncourt_custodian_and_the_probate_court :
    let duplicate := {storage with institution := dossier.probateCourt}
    let ownStep := {step with authority := dossier.probateCourt}
    disputedGuard (duplicate.duty dossier death) ∧
    disputedGuard (learns.mustArrange dossier duplicate death) ∧
    disputedGuard (ownStep.arranged dossier duplicate death learns) := by
  decide

#print axioms only_revocation_of_the_specific_prior_testamentary_revocation_activates_the_doubt_rule
#print axioms later_scope_and_actual_incompatibility_are_independent_of_chronology
#print axioms withdrawing_the_colliding_clause_can_restore_that_extent_with_its_own_later_time
#print axioms delivery_duty_waits_for_both_possession_and_knowledge_and_receipt_is_a_separate_event
#print axioms a_non_court_custodian_duty_and_the_courts_knowledge_related_action_are_separate
#print axioms only_the_assigned_prohibition_of_prompt_opening_is_pruned
#print axioms the_same_registered_institution_cannot_be_both_a_noncourt_custodian_and_the_probate_court

end GermanLegalLean.Independent.TestamentRevocationAndDelivery
