import GermanLegalLean.Statutes.BGB.JointMortgagePartialPayment

namespace GermanLegalLean.Verification.IndependentPartialJointMortgage

open GermanLegalLean.BGB

open MortgageOwnerSatisfaction
open MortgageOnMultipleParcels (WholeMortgage)
open MortgageEstablishmentAndScope (Money MortgageRef)
open JointMortgageEffectsAndOwnerCharge
open MortgageOwnerAndDebtorProtection (SecuredPortion)
open JointMortgagePartialPayment
open AvoidanceGrounds (Moment Observation)

private def day (month : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 month d, 0⟩
private def occurred (month : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month d)
private def eurocent (n : Nat) : Money := ⟨n,"EUR-Cent"⟩
private def first : MortgageRef :=
  ⟨"Grundpfandrecht West",⟨"Haus West",.land⟩,"Eigentümerin Dana","Kreditgeberin K",
    "Gesicherter Betrag W26",.yes,day 10 15⟩
private def other : MortgageRef := {first with
  id := "Grundpfandrecht Ost",land.id := "Haus Ost",owner := "Eigentümer Erk",asOf := day 8 9}
private def actualRole : OwnerCase := ⟨first,"Schuldner R",.ordinary,.yes⟩
private def paymentAllowed : PaymentBasis :=
  ⟨.dueTowardOwner (occurred 7 15) .yes,⟨actualRole.personalDebtor,first.securedClaim,.no,.absent⟩⟩
private def partiallyPaid : OwnerSettlement :=
  ⟨"Belegte Teilzahlung A4",first.id,first.securedClaim,first.land.id,first.owner,first.creditor,
    occurred 8 9,.yes,eurocent 4000,eurocent 10000,.yes,.performance .yes⟩
private def fullyPaid : OwnerSettlement := {partiallyPaid with id := "Belegte Vollzahlung A10",amountSettled := eurocent 10000}
private def sharedId := "Gesamthypothek über West und Ost"
private def portfolio : WholeMortgage := ⟨sharedId,first.creditor,first.securedClaim,day 8 9,
  eurocent 10000,.yes,[⟨⟨{first with asOf := day 8 9},occurred 4 1,.yes,.yes⟩,sharedId,.yes⟩,
    ⟨⟨other,occurred 4 1,.yes,.yes⟩,sharedId,.yes⟩],.yes⟩
private def negativeRecourse : JointSettlementDocket :=
  ⟨portfolio,.yes,.yes,[⟨other.land.id,other.id,.noRecourse .yes⟩]⟩
private def isSupported (sp : List (Branch String)) (key : String) : Bool :=
  sp.any fun c => c.id == key && c.guard.established
private def isRefuted (sp : List (Branch String)) (key : String) : Bool :=
  sp.any fun c => c.id == key && c.guard.established false
private def paymentReview : Review := ⟨actualRole,paymentAllowed,partiallyPaid,portfolio,.yes,.yes,.yes⟩
private def east : ParcelPosition := ⟨other.land.id,other.id⟩
private def west : ParcelPosition := paymentReview.paidParcel
private def excludingAll : JointMortgagePartialPayment.ParcelRecourse := ⟨sharedId,east,partiallyPaid.claim,partiallyPaid.id,
  partiallyPaid.event,first.owner,first.creditor,eurocent 4000,.none .yes⟩
private def actuallyDue : JointMortgagePartialPayment.ParcelRecourse := {excludingAll with
  assessment := .claim "Anspruch gegen frühere Eigentümerin" (.predecessorOfOwner "Anette" .yes) (eurocent 1200) .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputedGuard (g : Guard) : Bool := openGuard g && g.gaps.any (·.evidence == Evidence.disputed)

private def expectedAllocation (transferred expired retained : Nat) : ParcelAllocation :=
  ⟨eurocent transferred,eurocent expired,eurocent retained⟩

set_option maxRecDepth 24576 in
set_option maxHeartbeats 32000000 in
theorem the_payment_conserves_one_unpaid_principal_and_divides_each_affected_parcel :
    paymentReview.claimPasses.established ∧
    paymentReview.allocationOn [] west == some (expectedAllocation 4000 0 6000) ∧
    paymentReview.allocationOn [excludingAll] east == some (expectedAllocation 0 4000 6000) ∧
    paymentReview.allocationOn [actuallyDue] east == some (expectedAllocation 1200 2800 6000) ∧
    (paymentReview.remainingOn west).guard.established ∧ (paymentReview.remainingOn east).guard.established ∧
    (paymentReview.remainingOn west).outcome == eurocent 6000 ∧ (paymentReview.remainingOn east).outcome == eurocent 6000 ∧
    (paymentReview.priorityOn [actuallyDue] east).guard.established ∧
    (paymentReview.priorityOn [excludingAll] east).guard.established false := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 32000000 in
theorem unrelated_recourse_and_a_separate_debtor_position_do_not_erase_the_residual_creditor :
    let otherPayment := {actuallyDue with payment := "Nicht die Rate A4"}
    let shiftedDate := {actuallyDue with appliedAt := occurred 8 10}
    let debtor := {paymentReview with owner.personalDebtor := first.owner}
    openGuard (paymentReview.priorityOn [otherPayment] east).guard ∧
    disputedGuard (paymentReview.priorityOn [shiftedDate] east).guard ∧
    disputedGuard (paymentReview.priorityOn [actuallyDue,excludingAll] east).guard ∧
    (paymentReview.remainingOn east).guard.established ∧
    (debtor.claimPasses).established false ∧ debtor.allocationOn [actuallyDue] east == none ∧
    (debtor.remainingOn east).guard.established ∧ (debtor.remainingOn east).outcome == eurocent 6000 := by decide

set_option maxRecDepth 24576 in
set_option maxHeartbeats 32000000 in
theorem two_identical_records_neither_duplicate_the_amount_nor_establish_disagreement :
    paymentReview.allocationOn [actuallyDue] east == some (expectedAllocation 1200 2800 6000) ∧
    paymentReview.allocationOn [actuallyDue,actuallyDue] east == some (expectedAllocation 1200 2800 6000) ∧
    (paymentReview.priorityOn [actuallyDue,actuallyDue] east).guard.established := by decide

private def issuedLetter : PartialDocumentation := ⟨partiallyPaid.id,first.id,first.land.id,
  "Originalbrief zur Westhypothek W531",.yes,.principal,.yes,.partialCertificate "Notariat des Landes" .yes,.unknown⟩

set_option maxRecDepth 24576 in
set_option maxHeartbeats 32000000 in
theorem evidence_of_the_partial_payment_has_documentary_effect_without_the_debtor_role :
    let openDebtor := {paymentReview with personalDebtorForThisClaimAtPayment := .unknown}
    let findings := openDebtor.documentFindings issuedLetter
    isSupported findings "1145-partial-payment-no-delivery-of-original-letter" ∧
    isSupported findings "1145-partial-satisfaction-must-be-endorsed" ∧
    isSupported findings "1145-letter-for-creation-of-partial-certificate" ∧
    isRefuted (openDebtor.documentFindings {issuedLetter with settlement := "Nicht die Rate A4"})
      "1145-partial-satisfaction-must-be-endorsed" ∧
    openGuard openDebtor.claimPasses := by decide

#print axioms evidence_of_the_partial_payment_has_documentary_effect_without_the_debtor_role
#print axioms the_payment_conserves_one_unpaid_principal_and_divides_each_affected_parcel
#print axioms unrelated_recourse_and_a_separate_debtor_position_do_not_erase_the_residual_creditor
#print axioms two_identical_records_neither_duplicate_the_amount_nor_establish_disagreement

end GermanLegalLean.Verification.IndependentPartialJointMortgage
