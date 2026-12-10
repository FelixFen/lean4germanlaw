import GermanLegalLean.Statutes.BGB.AccruedGainsDisclosure
import GermanLegalLean.Statutes.BGB.AccruedGainsCredit

namespace GermanLegalLean.Independent.AccruedGainsDisclosureCredit

open GermanLegalLean GermanLegalLean.BGB
open FamilySupport MaritalPropertyAdministration AccruedGainsValuation AccruedGainsAccounting
open AccruedGainsDisclosure AccruedGainsClaim AccruedGainsCredit
open MarriageImpediments (Key)
open Std.Internal (mkRat)

private def spouses : Key := ⟨"Ehevertrag Wiese 78", "Mila Wild", "Yara Kern"⟩
private def relation : Couple := ⟨spouses, 150, 530, .yes, .yes, .no⟩
private def regime : Regime := ⟨relation, 100, 150, .noEffectiveDifferentAgreement .yes⟩
private def ended : EndOfRegime := ⟨spouses, "Rechtskräftiges Eheende", .known 420, .yes⟩
private def schedule (person : String) : Schedule :=
  ⟨⟨spouses, person, "Vergleichseuro"⟩, regime, ended, 100, .yes, .termination .yes⟩
private def ongoing : Schedule := {schedule spouses.first with
  termination.ended := ⟨.no, none⟩
  termination.endsThisCommunityOfAccruedGains := .no
  cutoff := .unknown}
private def separate : SeparationFacts := ⟨spouses, .known 240, .yes, .yes, .yes⟩
private def filed : Application := ⟨spouses, "Verfahren R8", spouses.second, .divorce, .known 270, .yes⟩
private def separationReview : DisclosureReview :=
  ⟨ongoing, "Anforderung K5", spouses.second, spouses.first, .separation, .noneApplicable .yes, separate⟩
private def atFiling : DisclosureReview := {separationReview with
  applications := .recorded filed .yes
  subject := .calculation "Anfangs- und Endbestand einschließlich persönlicher Verbindlichkeiten" .yes}
private def evidence : EvidenceRequest :=
  ⟨atFiling.caseId, spouses.second, spouses.first, "Abrechnung des Privatdarlehens", .known 280, .yes⟩
private def assist : InventoryRights :=
  ⟨atFiling.caseId, "Verzeichnis Y4", .yes, .liability "Darlehen 26", .yes, .officer, "Zuständiger Amtsbeamter", .yes⟩

private def unit := "Vergleichseuro"
private def money (t n : Nat) : Amount := ⟨t, unit, some n, .yes⟩
private def balance (s : Schedule) (id : String) (t n : Nat) : Ledger :=
  ⟨s.scope, id, [⟨s.scope, id ++ " Guthaben", .asset (.ordinary (money t n)), .yes⟩], .yes⟩
private def account (who : String) (initial final : Nat) : GainFile :=
  let s := schedule who
  ⟨s, balance s "Anfang" 100 initial, [], .yes, balance s "Schluss" 420 final, [], .yes, none⟩
private def claim : ClaimReview :=
  ⟨"Ausgleich W89", account spouses.first 100 600, account spouses.second 100 200,
    .terminationWhileBothLiving ⟨ended, .yes⟩, .clearCasesOnly⟩
private def transfer : AdvanceTransfer :=
  ⟨spouses, claim.id, "Zuwendung 375", spouses.first, spouses.second, .known 375, "Zugewandter Geldbetrag",
    money 375 100, .yes, .express .yes⟩
private def uncertain (customary : Nat) : AdvanceTransfer := {transfer with
  designation := .doubtful .yes ⟨some customary, unit, .yes⟩}
private def credits (xs : List AdvanceTransfer) : CreditCalculation := ⟨claim, xs, .yes⟩
private def openGuard (g : Guard) : Bool := !(g.established || g.established false)

set_option maxRecDepth 25000
set_option maxHeartbeats 28000000

theorem living_apart_has_a_separate_scope_and_requires_legally_relevant_separation :
    separationReview.underSecondParagraph.established ∧
    separationReview.underFirstParagraph.established false ∧
    separationReview.assistanceBase.supported ∧
    ({atFiling with applications := .noneApplicable .yes}.canRequest).established false ∧
    openGuard {separationReview with separation.legalTimeOfSeparation := .unknown}.canRequest ∧
    ({separationReview with separation.livingApartAtReview := .no}.canRequest).established false := by
  decide

theorem each_qualifying_filing_and_the_actual_end_open_the_first_paragraph :
    atFiling.underFirstParagraph.established ∧
    ([ApplicationKind.annulment, .earlySettlementUponEarlyTermination, .earlyTermination].all
      fun k => ({atFiling with applications := .recorded {filed with kind := k} .yes}.underFirstParagraph).established) ∧
    ({atFiling with schedule := schedule spouses.first, applications := .unknown}.underFirstParagraph).established ∧
    ({atFiling with applications := .recorded {filed with applicant := "Andere Person"} .yes}.canRequest).established false ∧
    openGuard {atFiling with applications := .recorded {filed with applicant := "Andere Person"} .unknown}.canRequest := by
  decide

theorem the_requested_documents_and_particular_inventory_rights_require_the_right_matter :
    (evidence.rule atFiling).supported ∧
    ({evidence with disclosure := "Andere Auskunft"}.rule atFiling).guard.established false ∧
    ({evidence with requestsEvidenceForThisDisclosure := .no}.rule atFiling).guard.established false ∧
    (assist.bound atFiling participationSource).established ∧
    (assist.valuation atFiling).established ∧ (assist.official atFiling).established ∧
    ({assist with officeCompetent := .no}.official atFiling).established false ∧
    ({assist with officeCompetent := .no}.bound atFiling participationSource).established ∧
    ({assist with positionBelongsToInventory := .no}.valuation atFiling).established false := by
  decide

theorem express_appropriation_and_doubtful_greater_value_have_distinct_evidentiary_requirements :
    (transfer.allocated claim).established ∧
    (transfer.presumed claim).established false ∧
    ((uncertain 80).presumed claim).established ∧
    ((uncertain 100).presumed claim).established false ∧
    ((uncertain 140).presumed claim).established false ∧
    ({transfer with designation := .express .no}.allocated claim).established false ∧
    openGuard ({transfer with designation := .unknown}.allocated claim) ∧
    openGuard ({transfer with designation := .doubtful .yes ⟨none, unit, .yes⟩}.allocated claim) := by
  decide

theorem the_value_must_be_of_an_effected_inter_vivos_transfer_to_this_claimant_at_its_date :
    transfer.creditAmount claim = some 100 ∧
    {transfer with atTransferValue := money 420 100}.creditAmount claim = none ∧
    {transfer with transfer := ⟨.no, none⟩}.creditAmount claim = some 0 ∧
    {transfer with transferredByInterVivosTransaction := .no}.creditAmount claim = some 0 ∧
    ({transfer with recipient := "Unbeteiligter"}.allocated claim).established false ∧
    ({transfer with claim := "Andere Forderung"}.allocated claim).established false := by
  decide

theorem adjustment_precedes_halving_and_the_separate_credit :
    claim.debtor.gain = some 500 ∧ claim.creditor.gain = some 100 ∧
    claim.payable = some (mkRat 200 1) ∧
    (credits [transfer]).donorsGain = some 600 ∧
    (credits [transfer]).nominalAfterDonorAdjustment = some (mkRat 250 1) ∧
    (credits [transfer]).remaining = some (mkRat 150 1) ∧
    (credits [{transfer with atTransferValue := money 375 450}]).remaining = some 0 := by
  decide

theorem only_the_same_claim_and_nonduplicated_fully_attributed_transfers_enter_the_calculation :
    (credits [{transfer with claim := "Andere Forderung"}, transfer]).remaining = some (mkRat 150 1) ∧
    (credits [transfer, transfer]).remaining = none ∧
    {credits [transfer] with relevantTransfersCompletelyReviewed := .unknown}.remaining = none := by
  decide

theorem positive_credit_with_an_actually_binding_ceiling_leaves_the_combined_amount_open :
    let debtPosition : Position :=
      ⟨claim.debtor.schedule.scope, "Ursprüngliche Schuld", .debt (money 100 900), .yes⟩
    let illiquid := { claim.debtor with
      opening.positions := [debtPosition]
      closing := balance claim.debtor.schedule "Tatsächlicher Endbestand" 420 60 }
    let file := {credits [transfer] with underlying.debtor := illiquid}
    file.credits = some 100 ∧ file.underlying.ceiling = some 60 ∧
    file.nominalAfterDonorAdjustment = some (mkRat 480 1) ∧ file.remaining = none := by
  decide

theorem dates_before_marriage_do_not_open_the_stated_application_or_separation_route :
    ( {atFiling with applications := .recorded {filed with filed := .known 88} .yes}.canRequest ).established false ∧
    ( {separationReview with separation.separation := .known 86}.underSecondParagraph ).established false := by
  decide

theorem later_filing_does_not_create_a_document_duty_for_an_earlier_premature_request :
    let early := {evidence with made := .known 250}
    let owedWhileSeparated := {separationReview with caseId := evidence.disclosure}
    atFiling.underFirstParagraph.established ∧
    (early.rule atFiling).guard.established false ∧
    (early.rule atFiling).eventAt = none ∧
    (early.rule owedWhileSeparated).supported ∧
    (early.rule owedWhileSeparated).eventAt = some 250 := by
  decide

theorem post_accrual_payment_does_not_recalculate_the_gain_and_same_time_is_open :
    let late := {transfer with transfer := .known 481, atTransferValue := money 481 100}
    let simultaneous := {transfer with transfer := .known 420, atTransferValue := money 420 100}
    (late.allocated claim).established false ∧
    (credits [late]).donorsGain = some 500 ∧
    (credits [late]).remaining = some (mkRat 200 1) ∧
    openGuard (simultaneous.allocated claim) ∧
    (credits [simultaneous]).remaining = none := by
  decide

private def sameOutflow : LossReview :=
  ⟨claim.debtor.schedule.scope, transfer.id, 375, 375, .yes, ⟨.no,.unknown,.unknown,.no,.yes,.unknown,.unknown⟩,
    money 375 100, .yes, some ⟨claim.debtor.schedule.scope, ended.docket, 420, 210, .yes⟩⟩

theorem overlapping_amount_adjustments_are_open_and_a_different_loss_is_added_separately :
    let overlapping := {credits [transfer] with underlying.debtor.loss := [sameOutflow]}
    let separateLoss := {overlapping with underlying.debtor.loss := [{sameOutflow with id := "Eigenständiger anderer Verlust"}]}
    overlapping.underlying.debtor.gain = some 600 ∧
    overlapping.credits = some 100 ∧
    openGuard overlapping.distinctAdjustments ∧
    overlapping.donorsGain = none ∧ overlapping.remaining = none ∧
    separateLoss.donorsGain = some 700 ∧ separateLoss.remaining = some (mkRat 200 1) := by
  decide

theorem transfer_after_divorce_cutoff_before_accrual_preserves_the_open_combined_consequence :
    let payer := {claim.debtor with
      schedule.cutoff := .divorceProceeding 370 .yes,
      closing := balance claim.debtor.schedule "Ende am Rechtshängigkeitsstichtag" 370 600}
    let payee := {claim.creditor with
      schedule.cutoff := .divorceProceeding 370 .yes,
      closing := balance claim.creditor.schedule "Ende am Rechtshängigkeitsstichtag" 370 200}
    let underlying := {claim with debtor := payer, creditor := payee}
    let result : CreditCalculation := ⟨underlying, [transfer], .yes⟩
    (transfer.allocated underlying).established ∧
    result.credits = some 100 ∧
    openGuard result.distinctAdjustments ∧
    result.remaining = none := by
  decide

#print axioms living_apart_has_a_separate_scope_and_requires_legally_relevant_separation
#print axioms each_qualifying_filing_and_the_actual_end_open_the_first_paragraph
#print axioms the_requested_documents_and_particular_inventory_rights_require_the_right_matter
#print axioms express_appropriation_and_doubtful_greater_value_have_distinct_evidentiary_requirements
#print axioms the_value_must_be_of_an_effected_inter_vivos_transfer_to_this_claimant_at_its_date
#print axioms adjustment_precedes_halving_and_the_separate_credit
#print axioms only_the_same_claim_and_nonduplicated_fully_attributed_transfers_enter_the_calculation
#print axioms positive_credit_with_an_actually_binding_ceiling_leaves_the_combined_amount_open
#print axioms dates_before_marriage_do_not_open_the_stated_application_or_separation_route
#print axioms later_filing_does_not_create_a_document_duty_for_an_earlier_premature_request
#print axioms post_accrual_payment_does_not_recalculate_the_gain_and_same_time_is_open
#print axioms overlapping_amount_adjustments_are_open_and_a_different_loss_is_added_separately
#print axioms transfer_after_divorce_cutoff_before_accrual_preserves_the_open_combined_consequence

end GermanLegalLean.Independent.AccruedGainsDisclosureCredit
