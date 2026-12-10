import GermanLegalLean.Statutes.BGB.JointTestamentWithdrawal

namespace GermanLegalLean.Verification.IndependentJointWithdrawal

open GermanLegalLean GermanLegalLean.BGB
open JointTestamentWithdrawal
open JointTestamentForms (JointInstrument)
open JointTestamentInterdependence (Disposition DispositionPair)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentRevocationSequence (SubsequentRevocation)

private def candidate (name : String) (atTime : Tick) : Will :=
  ⟨⟨"Gp. B-64", "Aufhebung einer gekoppelten Einzelverfügung", 1800, .yes⟩,
    "Notariatsurkunde B-64", name, Observed.at atTime⟩

private def w := candidate "Fiona Petersen" 90
private def p := candidate "Thilo Petersen" 300
private def personal (record : Will) : Facts := ⟨record, .yes, .personal record.testator .yes⟩
private def joint : JointInstrument := ⟨personal w, personal p, "Eheregister B-64", .spouses .yes, .yes⟩
private def first : Disposition := ⟨w.id, "B64-A", w.testator, .heirAppointment, .yes, some ⟨"Sofie Petersen", .yes⟩⟩
private def second : Disposition := ⟨w.id, "B64-B", p.testator, .legacy, .yes, some ⟨w.testator, .yes⟩⟩
private def pair : DispositionPair := ⟨joint, first, second⟩
private def scope : Scope := ⟨⟨pair, .dependencyEstablished .yes⟩, .first, .yes⟩
private def lifeAt (t : Tick) : Lifetimes := ⟨w.testator, p.testator, t, .yes, .yes⟩
private def declaration : Occurrence := ⟨"Notarieller Widerruf R-62", 500, .yes⟩

private def access : Receipt.Case := {
  id := w.review.caseId
  description := "Zugangsakte W-37"
  declaration := declaration.name
  addressee := p.testator
  madeAt := 500
  asOf := w.review.asOf
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  notariallyRecorded := .yes
  deliveries := [⟨570,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def notice : LivingNotice := ⟨
  w.testator, p.testator, w.id, first.clause, declaration, .yes, .yes, .yes,
  {jointNotarialRecording := .yes, judicialSettlement := .no},
  .useReceiptRules access, lifeAt 500, lifeAt 570⟩

private def livingBy (r : Receipt.Case) : Guard :=
  ({notice with receipt := .useReceiptRules r}).effective scope

private def later (t : Tick) : TestamentRevocation.RevocationByWill :=
  let document : Will := {w with id := "Neue Urkunde W21", executed := Observed.at t}
  ⟨⟨w, .individualDisposition first.clause .yes, w.testator, document.id, t, .yes⟩,
    .separatelyVerified document .yes, "Klausel W21-3", .yes, .yes⟩

private def purportedChange (t : Tick) : NewWillAttempt := ⟨later t, lifeAt t⟩
private def spouseDied : Occurrence := ⟨"Nachgewiesener Tod T-56", 800, .yes⟩
private def survivor : Survivor := ⟨scope, ⟨p.testator, spouseDied, .yes⟩, w.testator, .yes⟩
private def disclaims : BenefitChoice := ⟨
  w.id, second.clause, p.testator, w.testator, ⟨"Ausschlagungsakte A90",950,.yes⟩,
  .disclaims, .yes, .yes⟩
private def accepts : BenefitChoice :=
  {disclaims with chosen := ⟨"Annahmeakte A91",950,.yes⟩, response := .accepts}

private def revocationByDate (eventName : String) (t : Tick) : SubsequentRevocation :=
  .externallyAssessed ⟨w, .individualDisposition first.clause .yes, w.testator,
    ⟨eventName, t, .yes⟩, .yes⟩

private def misconduct : Misconduct := ⟨
  "Valentin Behr", "Sofie Petersen", "Geprüfter Entziehungsgrund B11",
  ⟨"Grundereignis E54", 1000, .yes⟩, .yes, .no, .unknown, .yes⟩
private def revised : JustifiedNewWill := ⟨later 1150, misconduct.specificGround, .yes⟩
private def protection : DescendantLimitation :=
  ⟨"Sofie Petersen", .first, "W21-4", .yes, .lifetimeAdministrationWithAnnualNetIncome, .yes, .yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def outcomeIn (r : LaterRoute) (id : String) : Option (Branch String) :=
  (survivor.findings r).find? (·.id == id)
private def has (r : LaterRoute) (id : String) : Bool := (outcomeIn r id).any (·.supported)
private def secondIsOpen (r : LaterRoute) (id : String) : Bool :=
  (outcomeIn r id).any (fun found => !found.supported && !found.guard.established false)
private def exercising := "2271-survivor-has-exercised-cancellation-after-disclaimer"
private def permission := "2271-exact-disclaimer-opens-a-separate-right-to-cancel"

set_option maxRecDepth 22000
set_option maxHeartbeats 52000000

theorem notarial_personal_declaration_and_correct_receipt_preserve_their_separate_conditions :
    (notice.effective scope).established &&
    ({notice with personallyMade := .no}.effective scope).established false &&
    ({notice with legallyCapableOfMakingThisDeclarationAtIssue := .no}.effective scope).established false &&
    (livingBy {access with deliveries := [⟨570,.addressee,.certifiedCopy,.yes,.yes,.yes,.yes⟩]}).established &&
    (livingBy {access with recipient := .incapable, representativeAuthorized := .yes,
                           deliveries := [⟨570,.representative,.declaration,.yes,.yes,.yes,.unknown⟩]}).established &&
    !(livingBy {access with countermands := [⟨550,.yes⟩]}).established &&
    ({notice with intendedRecipient := "Amtsleiterin Drescher"}.effective scope).established false := by decide +kernel

theorem declarations_expire_and_a_specific_disclaimer_opens_only_its_own_route :
    survivor.ordinaryRightExpired.established &&
    has (.afterDisclaiming disclaims none) permission &&
    secondIsOpen (.afterDisclaiming disclaims none) exercising &&
    has (.afterDisclaiming disclaims (some (.testamentary (later 1130)))) exercising &&
    !(has (.afterDisclaiming {disclaims with clauseOfOtherSpouse := "Andere Zuwendung"} none) permission) &&
    !(has (.afterDisclaiming {disclaims with chosen.atTime := 750} none) permission) &&
    !(has (.afterDisclaiming accepts none) permission) := by decide +kernel

theorem after_acceptance_the_correct_person_ground_and_reasoned_will_are_independent :
    (misconduct.permits survivor accepts).established &&
    (misconduct.effective survivor accepts revised).established &&
    ({misconduct with beneficiaryOfSurvivorsDisposition := "Andere Begünstigte"}.permits survivor accepts).established false &&
    ({misconduct with
      recognizedSpecialGroundUnder2333Number4 := .yes,
      committedOffenceAndIntolerabilityAtExecution := .no}.effective survivor accepts revised).established false &&
    (misconduct.effective survivor accepts {revised with causeRecorded := "Andere Gründe"}).established false &&
    ({misconduct with claimantProvedSpecificGround := .no}.effective survivor accepts revised).established false := by decide +kernel

theorem specific_descendant_protection_is_not_free_replacement_of_an_heir :
    (protection.permitted scope).established &&
    ({protection with kind := .other}.permitted scope).established false &&
    ({protection with mandatoryShareAndDescentLegallyEstablished := .no}.permitted scope).established false &&
    ({protection with statutoryFinancialGroundAndSubstantialRisk := .no}.permitted scope).established false := by decide +kernel

theorem the_explicit_authority_role_disputes_receipt_by_the_other_spouse :
    let official := {access with recipient := .agency}
    (official.recipient == .agency) && disputed (livingBy official) && openGuard (livingBy official) := by decide +kernel

theorem a_specific_death_disputes_the_conflicting_life_at_receipt_finding :
    let death := {access with changes := [⟨540,.death,.yes⟩]}
    (death.madeAt < 540) ∧ (540 < notice.lifeAtReceipt.reference) ∧
    disputed (livingBy death) = true ∧ openGuard (livingBy death) = true := by decide +kernel

theorem replicated_evidence_that_disagrees_on_notarial_recording_is_disputed :
    let contradicted := {access with notariallyRecorded := .no}
    (contradicted.notariallyRecorded == .no) &&
    (notice.deed.jointNotarialRecording == .yes) &&
    disputed (livingBy contradicted) && openGuard (livingBy contradicted) &&
    (livingBy {access with notariallyRecorded := .unknown}).established := by decide +kernel

theorem a_new_testament_has_the_specific_revocation_bar_only_after_the_pair_is_complete :
    190 < p.executed.time.getD 0 ∧
    ((purportedChange 190).barred scope).established false = true ∧
    openGuard ((purportedChange 300).barred scope) = true ∧
    ((purportedChange 720).barred scope).established = true := by decide +kernel

theorem identical_disclaimer_event_and_later_revocation_are_disputed_only_for_the_actual_act :
    950 < 1150 ∧
    let same := .afterDisclaiming disclaims (some (revocationByDate disclaims.chosen.name 1150))
    has same exercising = false ∧ has same permission = true ∧
    (outcomeIn same exercising).any (fun found => disputed found.guard) = true :=
  by decide +kernel

theorem two_different_protective_orders_keep_their_own_identified_legal_effect :
    let secondOrder := {protection with article := "W66-7", kind := .statutorySubsequentLegatees}
    let a := protection.finding scope
    let b := secondOrder.finding scope
    a.supported && b.supported &&
      (a.subject == scope.subject ++ " · Sofie Petersen · W21-4") &&
      (b.subject == scope.subject ++ " · Sofie Petersen · W66-7") &&
      (a.id == b.id) && (a.outcome != b.outcome) && (a.eventAt == b.eventAt) := by decide +kernel

#print axioms notarial_personal_declaration_and_correct_receipt_preserve_their_separate_conditions
#print axioms declarations_expire_and_a_specific_disclaimer_opens_only_its_own_route
#print axioms after_acceptance_the_correct_person_ground_and_reasoned_will_are_independent
#print axioms specific_descendant_protection_is_not_free_replacement_of_an_heir
#print axioms the_explicit_authority_role_disputes_receipt_by_the_other_spouse
#print axioms a_specific_death_disputes_the_conflicting_life_at_receipt_finding
#print axioms replicated_evidence_that_disagrees_on_notarial_recording_is_disputed
#print axioms a_new_testament_has_the_specific_revocation_bar_only_after_the_pair_is_complete
#print axioms identical_disclaimer_event_and_later_revocation_are_disputed_only_for_the_actual_act
#print axioms two_different_protective_orders_keep_their_own_identified_legal_effect

end GermanLegalLean.Verification.IndependentJointWithdrawal
