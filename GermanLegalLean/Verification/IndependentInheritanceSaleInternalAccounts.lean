import GermanLegalLean.Statutes.BGB.InheritanceSaleInternalAccounts
import GermanLegalLean.Verification.IndependentInheritanceSale

namespace GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleInternalAccounts
open InheritanceSaleDelivery (Money AssetKey)
open GermanLegalLean.Verification.IndependentInheritanceSale (agreement assessed estate event)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def creditor := "Gläubigerin C"

def key (id : String) : DebtKey := ⟨agreement.key,id,creditor,"eindeutig bezeichnete Einzelposition","EUR"⟩

def originalDebt (id : String) : EstateLiabilities.Debt := ⟨id,estate.estate,"Sam",creditor,.decedent,.yes⟩

def adoptedAmount (id : String) (value : Nat) (payments : List AppliedPayment) : InteriorDebt :=
  let k := key id
  ⟨⟨k,originalDebt id,110,⟨value,"EUR"⟩,.yes,payments,900,.yes⟩,.absenceEstablished k .yes,
    .statutoryAfterReview .yes,k,.generalDebt .yes⟩

def originalClaim := "Nachlassverbindlichkeit F"
def oldPayment : AppliedPayment := ⟨key originalClaim,"Sam",creditor,event "Bezahlte Teilforderung" 260,⟨30000,"EUR"⟩,.yes⟩
def laterOpen : AppliedPayment := ⟨key originalClaim,"Ari",creditor,event "Später streitige Leistung" 550,⟨10000,"EUR"⟩,.unknown⟩

def moneyAmount (x : Option Money) : Option Nat := x.map (·.units)

def normal : InteriorDebt := adoptedAmount originalClaim 100000 [oldPayment]
def withLaterOpen : InteriorDebt := adoptedAmount originalClaim 100000 [oldPayment,laterOpen]
def oldPaymentForeignClaim : AppliedPayment := {oldPayment with account := key "Fremde Verbindlichkeit"}

theorem exact_prior_payment_and_remaining_amount_in_control_case :
    (normal.priorSellerPayment assessed oldPayment).established = true ∧
    (moneyAmount (normal.outstanding assessed)) = some 70000 ∧
    (normal.performanceOwed assessed).established = true ∧
    (normal.priorSellerPayment assessed oldPaymentForeignClaim).established false = true := by decide +kernel

theorem later_open_payment_leaves_independently_proved_earlier_reimbursement_available :
    oldPayment.payment.atTime = 260 ∧ agreement.agreedAt.atTime = 300 ∧ laterOpen.payment.atTime = 550 ∧
    (withLaterOpen.priorSellerPayment assessed oldPayment).established = true ∧
    (moneyAmount (withLaterOpen.ledger.remaining assessed 300 paymentSource)) = some 70000 ∧
    (withLaterOpen.outstanding assessed).isNone = true := by decide +kernel

def interest := "Konkrete Zinsposition Z1 der Gläubigerin C"
def accruedInterest : Flow := ⟨agreement.key,interest,175,300,.interestOnEstateDebt originalClaim,.yes,some (key interest)⟩
def chargedInterest : InteriorDebt :=
  {adoptedAmount interest 4000 [] with affectedPosition := .periodicCharge accruedInterest}

theorem pre_sale_interest_of_the_same_creditor_is_internally_allocated_to_seller :
    accruedInterest.position = chargedInterest.ledger.key.claimId ∧ accruedInterest.firstExcluded = agreement.agreedAt.atTime ∧
    (accruedInterest.sellerBurden assessed).established = true ∧
    (chargedInterest.performanceOwed assessed).established false = true ∧
    (moneyAmount (chargedInterest.outstanding assessed)) = some 4000 := by decide +kernel

def levyAcrossBoundary : Flow := ⟨agreement.key,"Mehrperiodige bestimmte Abgabe für genau den Nachlass",280,340,.estateLevy "Abgabe AV",.yes,none⟩
def levyBefore : Flow := {levyAcrossBoundary with firstExcluded := 300}
def levyAfter : Flow := {levyAcrossBoundary with startAt := 300}

theorem extraordinary_burden_is_continuously_allocated_to_the_buyer :
    (levyBefore.buyerExceptional assessed).established = true ∧
    (levyAfter.buyerBurden assessed).established = true ∧
    (levyAcrossBoundary.buyerExceptional assessed).established = true ∧
    (levyAcrossBoundary.buyerBurden assessed).established = false := by decide +kernel

def outlay : Outlay := ⟨agreement.key,"Einmalige Werkleistung O an konkretem Nachlassgegenstand",.yes,"Sam",
  event "Festgestellter Aufwand zur Renovierung" 210,⟨10000,"EUR"⟩,.yes,.necessary .yes⟩

def appraisal (difference : Nat) : EstateValueIncrease := ⟨outlay.key,300,⟨difference,"EUR"⟩,.yes⟩
def explicitlyOther (n : Nat) : Outlay := {outlay with kind := .other (appraisal n)}

def augmentedOutlay : Outlay := {explicitlyOther 25000 with reimbursableUnitsActuallySpent.units := 20000}

theorem valuation_remains_bound_to_the_original_quantified_outlay :
    (moneyAmount ((explicitlyOther 4000).reimbursement assessed)) = some 4000 ∧
    (moneyAmount ((explicitlyOther 25000).reimbursement assessed)) = some 10000 ∧
    (moneyAmount ((explicitlyOther 0).reimbursement assessed)) = none ∧
    (augmentedOutlay.key == outlay.key) = false ∧
    (moneyAmount (augmentedOutlay.reimbursement assessed)) = none := by decide +kernel

def scope : AssetKey := ⟨agreement.key,"Konkretes Lagerhaus L1","die gesamte tatsächlich gekaufte Position"⟩

def accident (t : Tick) (causation order : Evidence) : RiskEvent := ⟨scope,event "Unfall am bezeichneten Datum" t,
  .destruction,causation,.yes,order⟩

theorem actual_risk_uses_bound_object_accident_and_conclusion_order :
    ((accident 310 .yes .unknown).buyerBears assessed).established = true ∧
    ((accident 280 .yes .unknown).buyerBears assessed).established false = true ∧
    ((accident 310 .no .unknown).buyerBears assessed).established false = true ∧
    ((accident 300 .yes .unknown).buyerBears assessed).established = false ∧
    ((accident 300 .yes .yes).buyerBears assessed).established = true := by decide +kernel

def laterMisidentifiedPayment : AppliedPayment := {laterOpen with
  payment := event oldPayment.payment.name 550
  legallySatisfiedTheExactlyAllocatedAmount := .yes }

def withHistoricallyDisputedEvent : InteriorDebt := adoptedAmount originalClaim 100000 [oldPayment,laterMisidentifiedPayment]

theorem the_account_detects_a_verified_later_use_of_the_same_payment_identifier :
    (withHistoricallyDisputedEvent.priorSellerPayment assessed oldPayment).gaps.any (·.evidence == .disputed) = true ∧
    (withHistoricallyDisputedEvent.ledger.remaining assessed 300 paymentSource).isNone = true := by decide +kernel

#print axioms the_account_detects_a_verified_later_use_of_the_same_payment_identifier
#print axioms exact_prior_payment_and_remaining_amount_in_control_case
#print axioms later_open_payment_leaves_independently_proved_earlier_reimbursement_available
#print axioms pre_sale_interest_of_the_same_creditor_is_internally_allocated_to_seller
#print axioms extraordinary_burden_is_continuously_allocated_to_the_buyer
#print axioms valuation_remains_bound_to_the_original_quantified_outlay
#print axioms actual_risk_uses_bound_object_accident_and_conclusion_order

end GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts
