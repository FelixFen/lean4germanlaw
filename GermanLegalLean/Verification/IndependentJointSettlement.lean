import GermanLegalLean.Statutes.BGB.CommunityJointSettlement

namespace GermanLegalLean.BGB.IndependentJointSettlement

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointSettlement
open CommunityPropertyOffsets (AssetUseRecord)
open CommunitySettlementMaturity (PrivateLiquidity)
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def endowment : EndowmentReview :=
  ⟨joint 318,"Kosten der anfänglichen Werkstattausstattung B83","Kind Anja Krause",spouses.second,.actualProvision,
   .known 318,.ofOne spouses.second .yes,14000,.yes,.yes⟩
private def special : Classification :=
  ⟨(joint 320).community,
    ⟨spouses,contract.id,"Privatrecht N32",spouses.second,"Nicht abtretbares Recht des selben Ehegatten",.initial .yes,.yes,.no,.yes⟩,[],.yes⟩
private def actualTransfer : AssetUseRecord :=
  ⟨"Wertersatz M73",special,.poolForOwnPrivate,.known 320,12500,.yes,.yes,.yes,.yes⟩
private def toPrivate : UseReview := ⟨joint 320,spouses.second,actualTransfer⟩
private def toPool : UseReview := {toPrivate with use.direction := .ownPrivateForPool}
private def claim : PaymentClaim := ⟨joint 320,actualTransfer.useId,.toPool spouses.second,.known 320,460,12500,.yes⟩
private def means : PrivateLiquidity := ⟨spouses.second,claim.obligation,460,⟨4900,.yes⟩,⟨1600,.yes⟩,.yes⟩
private def atDueDate : MaturityReview := ⟨claim,460,.continuesAt 460 .yes,some means⟩
private def excludedCandidate : MaturityReview :=
  {atDueDate with available := some {means with reserved := ⟨0,.yes⟩,special := ⟨1600,.no⟩}}
private def zeroAvailable : MaturityReview :=
  {atDueDate with available := some {means with reserved := ⟨0,.yes⟩,special := ⟨0,.yes⟩}}
private def elapsed : MaturityReview :=
  {atDueDate with claim.outstandingCents := 6000, claim.outstandingAt := 509,assessment := 509,closing := .ended contract.id (.known 503) .yes .yes}
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def branchSupports (b : Branch String) : Bool := b.supported

theorem endowment_costs_follow_the_identified_parent_only_after_cost_incurrence :
    endowment.allocatedToParent.established ∧
    ({endowment with chargedSpouse := spouses.first}.allocatedToParent).established false ∧
    ({endowment with parentage := .common .yes}.allocatedToParent).established false ∧
    isOpen ({endowment with parentage := .unknown}.allocatedToParent) ∧
    isOpen ({endowment with kind := .promise,costsSeparatelyEstablishedForThisEndowment := .unknown}.allocatedToParent) := by decide

theorem applying_assets_gives_opposite_debt_directions_only_for_actual_use :
    branchSupports toPrivate.rule ∧ branchSupports toPool.rule ∧
    ({toPrivate with actor := spouses.first}.applies).established false ∧
    ({toPrivate with use.actualApplicationOfAssets := .no}.applies).established false ∧
    ((toPrivate.paymentClaim 460 12500 .yes).map (fun p => (p.debtor, p.outstandingCents))) = some (some spouses.second,12500) ∧
    ((toPool.paymentClaim 460 12500 .yes).map (fun p => (p.debtor,p.outstandingCents))) = some (none,12500) ∧
    (toPrivate.paymentClaim 460 12501 .yes).isNone := by decide

theorem partial_or_full_payment_before_end_depends_on_matched_liquidity_and_later_balance :
    atDueDate.earlyPayment.established ∧ atDueDate.remainderWaits.established ∧
    atDueDate.earlyLowerBound = 6500 ∧ atDueDate.claim.outstandingCents - atDueDate.earlyLowerBound = 6000 ∧
    ({atDueDate with available := some {means with reserved.cents := 13000}}.remainderWaits).established false ∧
    isOpen ({atDueDate with available := some {means with obligation := "Fremde Verbindlichkeit"}}.earlyPayment) ∧
    isOpen ({atDueDate with available := some {means with special.establishedAvailable := .unknown}}.remainderWaits) := by decide

theorem end_and_current_claim_are_separate_from_prior_liquidity :
    elapsed.fullPaymentAfterEnd.established ∧ elapsed.claim.outstandingCents = 6000 ∧
    elapsed.earlyPayment.established false ∧
    isOpen ({elapsed with claim.outstandingAt := 460}.fullPaymentAfterEnd) ∧
    isOpen ({elapsed with closing := .ended "Fremde Gemeinschaft" (.known 503) .yes .yes}.fullPaymentAfterEnd) ∧
    isOpen ({elapsed with assessment := 503,claim.outstandingAt := 503,closing := .ended contract.id (.known 503) .yes .unknown}.fullPaymentAfterEnd) := by decide

/-- Ein abgelehnter Einzelbetrag ist kein vollständig bekannter Nullbestand. -/
theorem negative_specific_value_leaves_early_payment_open_but_established_zero_refutes_it :
    isOpen excludedCandidate.earlyPayment ∧ isOpen excludedCandidate.remainderWaits ∧
    zeroAvailable.earlyPayment.established false ∧ zeroAvailable.remainderWaits.established ∧
    ({atDueDate with available := some {means with special.establishedAvailable := .no}}.earlyPayment).established ∧
    ({atDueDate with available := some {means with special.establishedAvailable := .no}}.earlyLowerBound) = 4900 ∧
    isOpen ({atDueDate with available := some {means with special.establishedAvailable := .no}}.remainderWaits) := by decide

#print axioms endowment_costs_follow_the_identified_parent_only_after_cost_incurrence
#print axioms applying_assets_gives_opposite_debt_directions_only_for_actual_use
#print axioms partial_or_full_payment_before_end_depends_on_matched_liquidity_and_later_balance
#print axioms end_and_current_claim_are_separate_from_prior_liquidity
#print axioms negative_specific_value_leaves_early_payment_open_but_established_zero_refutes_it

end GermanLegalLean.BGB.IndependentJointSettlement
