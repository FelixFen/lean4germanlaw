import GermanLegalLean.Statutes.BGB.AccruedGainsInventory
import GermanLegalLean.Statutes.BGB.AccruedGainsClaim

namespace GermanLegalLean.Independent.AccruedGainsSettlement

open GermanLegalLean GermanLegalLean.BGB
open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsInventory AccruedGainsClaim AccruedGainsAtTermination
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def key : Key := ⟨"Eheschließung W 62", "Alicia Schubert", "Sofia Demir"⟩
private def marriage : Couple := ⟨key, 150, 530, .yes, .yes, .no⟩
private def regime : Regime := ⟨marriage, 100, 150, .noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨key, "Rechtskräftiges Eheende 59", .known 420, .yes⟩
private def schedule (person : String) : Schedule :=
  ⟨⟨key, person, "Vergleichseuro"⟩, regime, ending, 100, .yes, .termination .yes⟩
private def payer := schedule key.first
private def other := schedule key.second
private def money (t n : Nat) : Amount := ⟨t, payer.scope.comparisonUnit, some n, .yes⟩

private def file (s : Schedule) (startingCash startingDebt endingCash endingDebt : Nat) : GainFile :=
  let t := s.closingAt.getD 420
  ⟨s, ⟨s.scope, "Eröffnung", [
    ⟨s.scope, "Startguthaben", .asset (.ordinary (money 100 startingCash)), .yes⟩,
    ⟨s.scope, "Startverbindlichkeit", .debt (money 100 startingDebt), .yes⟩], .yes⟩, [], .yes,
    ⟨s.scope, "Schluss", [
    ⟨s.scope, "Endguthaben", .asset (.ordinary (money t endingCash)), .yes⟩,
    ⟨s.scope, "Endverbindlichkeit", .debt (money t endingDebt), .yes⟩], .yes⟩, [], .yes, none⟩

private def lenderDebt : GainFile := file payer 0 420 450 250
private def creditor : GainFile := file other 100 0 210 0
private def largeLiquidity : GainFile := file payer 199 0 900 0
private def unpaid : GainFile := file payer 0 660 120 170
private def threshold : TenYearsReview := ⟨payer.scope, ending.docket, 420, 205, .yes⟩
private def loss : LossReview :=
  ⟨payer.scope, "Unentgeltliche Zuwendung bei t375", 375, 375, .yes, ⟨.yes,.no,.no,.no,.no,.no,.no⟩,
    money 375 80, .yes, some threshold⟩
private def corrected : GainFile := {lenderDebt with loss := [loss]}

private def claim (debit credit : GainFile) : ClaimReview :=
  ⟨"Zugewinnausgleich Z79", debit, credit, .terminationWhileBothLiving ⟨ending, .yes⟩, .clearCasesOnly⟩
private def target : InventorySubject :=
  ⟨payer.scope, "Kontoakte Alpha", "Gesamter Anfangsbestand", .yes, .yes⟩
private def part : InventorySubject :=
  ⟨payer.scope, "Kontoakte Beta", "In der Aufnahme bestimmtes Sparkonto", .yes, .no⟩
private def distinctPart : InventorySubject :=
  ⟨payer.scope, "Kontoakte Gamma", "Nicht festgestellte Darlehensschuld", .yes, .no⟩
private def joint : JointInventory := ⟨target, .known 215, .yes, .yes⟩
private def partialList := {joint with subject := part}
private def party : InventoryParty := ⟨target, key.first, key.second⟩
private def otherParty : InventoryParty := ⟨target, key.second, key.first⟩
private def certification : ServiceRequest := ⟨party, "Vorgang V2", .known 245, .certifySignatures, .yes⟩
private def recording : ServiceRequest :=
  ⟨otherParty, "Vorgang A7", .known 253, .officialRecording .authority "Stadtverwaltung" .yes, .yes⟩
private def openGuard (g : Guard) : Bool := !(g.established || g.established false)
private def proof (rows : List (Branch String)) (id : String) : Option (Branch String) :=
  rows.find? (·.id == id)
private def whenSupports (rows : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rows.any (fun row => row.id == id && row.eventAt == some t && row.guard.established)
private def missing : InventoryAvailability := .noMatchingRecord .yes

set_option maxRecDepth 28000
set_option maxHeartbeats 28000000

theorem common_factual_determination_of_composition_and_value_has_interspousal_scope :
    (joint.presumedCorrect payer key).established ∧
    (joint.presumedCorrect payer {key with second := "Außenstehende Erwerberin"}).established false ∧
    ({joint with sharedIdentificationOfTheComposition := .no}.presumedCorrect payer key).established false ∧
    openGuard ({joint with sharedDeterminationOfTheValue := .unknown}.presumedCorrect payer key) ∧
    ({joint with madeAt := .known 550}.presumedCorrect payer key).established false := by
  decide

theorem costs_and_advance_are_bound_to_each_request_and_its_own_requester :
    (party.cooperation payer).guard.established ∧ (otherParty.cooperation payer).guard.established ∧
    (certification.requested payer).established ∧ (recording.requested payer).established ∧
    whenSupports (certification.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung" 245 ∧
    whenSupports (recording.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung" 253 ∧
    ((proof (certification.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung").map (·.subject)) =
      some (target.subject ++ " / " ++ key.first ++ " / Vorgang V2") ∧
    ((proof (recording.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung").map (·.subject)) =
      some (target.subject ++ " / " ++ key.second ++ " / Vorgang A7") ∧
    ({certification with requestedInThisMatter := .no}.requested payer).established false := by
  decide

theorem current_inventory_is_not_a_finding_of_unknown_or_remaining_positions :
    let recorded := InventoryAvailability.documented joint .yes
    let remaining := InventoryAvailability.remainingUnrecordedExtent partialList .yes
    let partialRows := remaining.presumptionRules distinctPart lenderDebt
    (recorded.absent target payer).established false ∧
    openGuard (InventoryAvailability.unknown.absent target payer) ∧
    (remaining.absent distinctPart payer).established ∧
    ((proof partialRows "ende-als-vermutungsbezogener-betrag").map (fun b => openGuard b.guard)) = some true ∧
    ((proof (missing.presumptionRules target lenderDebt) "ende-als-vermutungsbezogener-betrag").map (·.supported)) =
      some true := by
  decide

theorem independent_surplus_and_cap_calculation_keeps_ordinary_and_added_end_assets_separate :
    corrected.openingBalance = some (-420) ∧ corrected.closingBalance = some 280 ∧
    corrected.gain = some 700 ∧ creditor.gain = some 110 ∧
    (claim corrected creditor).nominal = some (mkRat 295 1) ∧
    (claim corrected creditor).availableNet = some 200 ∧ (claim corrected creditor).addedBack = some 80 ∧
    (claim corrected creditor).payable = some (mkRat 280 1) ∧
    (claim lenderDebt creditor).payable = some (mkRat 200 1) ∧
    (claim creditor corrected).basis.established false := by
  decide

theorem exact_half_cent_is_available_without_a_rounding_assumption :
    largeLiquidity.gain = some 701 ∧
    (claim largeLiquidity creditor).nominal = some (mkRat 591 2) ∧
    (claim largeLiquidity creditor).payable = some (mkRat 591 2) ∧
    (claim largeLiquidity {creditor with schedule.scope.comparisonUnit := "Andere Einheit"}).payable = none := by
  decide

theorem absence_of_remaining_actual_assets_and_different_comparison_profiles_are_separate :
    (claim unpaid creditor).payable = some 0 ∧
    (claim unpaid creditor).payableGuard.established false ∧
    let ambiguous := claim {unpaid with loss := [loss]} creditor
    ambiguous.payable = none ∧
    {ambiguous with ceilingProfile := .nonnegativeBase .yes}.payable = some (mkRat 80 1) ∧
    {ambiguous with ceilingProfile := .signedAddition .yes}.payable = some (mkRat 30 1) := by
  decide

private def earlierP := file {payer with cutoff := .divorceProceeding 390 .yes} 199 0 900 0
private def earlierC := file {other with cutoff := .divorceProceeding 390 .yes} 100 0 210 0

theorem earlier_calculation_cutoff_does_not_move_the_time_of_accrual_or_transferability :
    let reviewed := claim earlierP earlierC
    let rows := reviewed.rules
    whenSupports rows "ausgleich-forderung-wertgrenze" 390 ∧
    whenSupports rows "entstehung-der-ausgleichsforderung" 420 ∧
    !whenSupports rows "entstehung-der-ausgleichsforderung" 390 ∧
    whenSupports rows "ausgleichsforderung-uebertragbar" 420 ∧
    whenSupports rows "ausgleichsforderung-vererblich" 420 ∧
    (claim {earlierP with schedule.regime.marriage.asOf := 410}
      {earlierC with schedule.regime.marriage.asOf := 410}).payable = none := by
  decide

private def agreement : DissolutionAgreement :=
  ⟨key, "Notierte Vereinbarung R", "Scheidungsverfahren V", .known 289, .known 240, .yes, .yes, .yes,
    .judicialSettlement "Notierte Vereinbarung R" "Scheidungsverfahren V" .yes .yes⟩

theorem court_protocol_tests_document_relation_procedure_and_time_separately :
    (agreement.applies payer).established ∧ agreement.form.established ∧
    ({agreement with agreementAt := .known 220}.applies payer).established false ∧
    ({agreement with proceedingStillPendingForAgreement := .no}.applies payer).established false ∧
    openGuard {agreement with record := .judicialSettlement agreement.id "Anderes Gerichtsverfahren" .yes .yes}.form ∧
    ({agreement with record := .judicialSettlement agreement.id agreement.pendingProceeding .yes .no}.form).established false ∧
    ({agreement with record := .notarized agreement.id .yes}.form).established := by
  decide

private def subscription : AdvanceDisposition :=
  ⟨key, key.first, "Künftige Abtretung", .known 310, .yes, none, .yes⟩

theorem only_specific_dissolution_agreement_is_excepted_from_prior_commitment_bar :
    (subscription.prohibited payer).established ∧
    ({subscription with attemptedAt := .known 420}.prohibited payer).established false ∧
    openGuard ({subscription with expresslyNoQualifyingDissolutionAgreement := .unknown}.prohibited payer) ∧
    let specific := {subscription with
      instrument := agreement.id
      attemptedAt := agreement.agreementAt
      reservedDissolutionAgreement := some agreement}
    (specific.prohibited payer).established false := by
  decide

theorem presumption_uses_proven_legal_end_balance_and_only_supported_additions :
    let rows := missing.presumptionRules target corrected
    corrected.closingBalance = some 280 ∧
    missing.presumptionAmount target corrected = some 280 ∧
    missing.presumptionAmount target lenderDebt = some 200 ∧
    missing.presumptionAmount target {corrected with lossFileComplete := .unknown} = none ∧
    ((proof rows "ende-als-vermutungsbezogener-betrag").map (·.outcome)) =
      some "Aus dem festgestellten Endvermögen einschließlich der gesetzlichen Hinzurechnungen ergibt sich eine Vermutungsbasis von 280 Vergleichseuro." ∧
    ((proof rows "ende-als-vermutungsbezogener-betrag").map (·.supported)) = some true := by
  decide

theorem part_and_whole_cannot_be_interchanged_when_the_recorded_and_missing_scopes_differ :
    let remaining := InventoryAvailability.remainingUnrecordedExtent partialList .yes
    let rows := remaining.presumptionRules target lenderDebt
    openGuard (remaining.absent target payer) ∧
    (remaining.absent target payer).gaps.any (·.evidence == .disputed) ∧
    missing.presumptionAmount target lenderDebt = some 200 ∧
    remaining.presumptionAmount target lenderDebt = none ∧
    ((proof rows "ende-als-vermutungsbezogener-betrag").map (·.supported)) = some false := by
  decide

theorem statutory_inventory_service_cost_cannot_predate_the_marriage :
    let early := {certification with madeAt := .known 87}
    (early.requested payer).established false ∧
    !whenSupports (early.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung" 87 ∧
    whenSupports (certification.rules payer) "kosten-und-vorschuss-der-verzeichnisleistung" 245 := by
  decide

theorem divorce_settlement_form_is_not_supported_for_a_premarital_proceeding :
    let early := {agreement with agreementAt := .known 89, proceedingPendingFrom := .known 82}
    (early.applies payer).established false ∧
    !whenSupports (early.rules payer) "aufloesungsvereinbarung-form-erfuellt" 89 ∧
    ({agreement with proceedingPendingFrom := .known 82}.applies payer).established false ∧
    whenSupports (agreement.rules payer) "aufloesungsvereinbarung-form-erfuellt" 289 := by
  decide

#print axioms common_factual_determination_of_composition_and_value_has_interspousal_scope
#print axioms costs_and_advance_are_bound_to_each_request_and_its_own_requester
#print axioms current_inventory_is_not_a_finding_of_unknown_or_remaining_positions
#print axioms independent_surplus_and_cap_calculation_keeps_ordinary_and_added_end_assets_separate
#print axioms exact_half_cent_is_available_without_a_rounding_assumption
#print axioms absence_of_remaining_actual_assets_and_different_comparison_profiles_are_separate
#print axioms earlier_calculation_cutoff_does_not_move_the_time_of_accrual_or_transferability
#print axioms court_protocol_tests_document_relation_procedure_and_time_separately
#print axioms only_specific_dissolution_agreement_is_excepted_from_prior_commitment_bar
#print axioms presumption_uses_proven_legal_end_balance_and_only_supported_additions
#print axioms part_and_whole_cannot_be_interchanged_when_the_recorded_and_missing_scopes_differ
#print axioms statutory_inventory_service_cost_cannot_predate_the_marriage
#print axioms divorce_settlement_form_is_not_supported_for_a_premarital_proceeding


theorem the_negative_end_balance_is_reported_without_a_negative_gain :
    missing.presumptionAmount target unpaid = some (-50) ∧
    ((proof (missing.presumptionRules target unpaid) "ende-als-vermutungsbezogener-betrag").map (·.outcome)) =
      some "Der maßgebliche Endbestand ist negativ. Aus der Vermutung folgt hier kein positiver Zugewinnbetrag." := by
  decide

theorem claimed_unrecorded_remainder_does_not_follow_when_the_existing_inventory_is_complete :
    let remaining := InventoryAvailability.remainingUnrecordedExtent joint .yes
    openGuard (remaining.absent distinctPart payer) ∧
    (remaining.absent distinctPart payer).gaps.any (·.evidence == .disputed) ∧
    remaining.presumptionAmount distinctPart lenderDebt = none := by
  decide

#print axioms the_negative_end_balance_is_reported_without_a_negative_gain
#print axioms claimed_unrecorded_remainder_does_not_follow_when_the_existing_inventory_is_complete


private def inheritedEstate : IntestateSuccession.Context :=
  ⟨"Nachlassprüfung D1", "Erbfall E-59", key.first, "Erfasster Nachlass", 420, 530, .yes, .yes, .yes⟩
private def death : DeathContext := ⟨regime, ending, inheritedEstate, key.first, key.second, .yes, .yes⟩
private def noSuccession : NoInheritanceAndNoLegacy :=
  ⟨key, inheritedEstate.estate, key.second, .no, .no⟩

theorem inheritance_route_requires_the_exact_survivor_and_an_absent_legacy_and_inheritance :
    let base := claim corrected creditor
    {base with route := .deathOfDebtor death noSuccession}.payable = some (mkRat 280 1) ∧
    {base with route := .deathOfDebtor death {noSuccession with heir := .yes}}.payable = none ∧
    {base with route := .deathOfDebtor death {noSuccession with legacy := .yes}}.payable = none ∧
    openGuard {base with route := .deathOfDebtor death {noSuccession with legacy := .unknown}}.basis ∧
    {base with route := .deathOfDebtor death {noSuccession with estate := "Fremder Nachlass"}}.basis.established false ∧
    {base with route := .deathOfDebtor death {noSuccession with person := key.first}}.basis.established false := by
  decide

#print axioms inheritance_route_requires_the_exact_survivor_and_an_absent_legacy_and_inheritance

end GermanLegalLean.Independent.AccruedGainsSettlement
