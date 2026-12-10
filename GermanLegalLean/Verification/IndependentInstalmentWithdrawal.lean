import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalConsequences
import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalWebsite

namespace GermanLegalLean.Verification.IndependentInstalmentWithdrawal

open GermanLegalLean.BGB
open GermanLegalLean.BGB.AvoidanceGrounds (Moment)
open GermanLegalLean.BGB.InstalmentDeliveryContracts (DeliveryCase WithdrawalConfirmation)
open GermanLegalLean.BGB.InstalmentWithdrawalPeriods
open GermanLegalLean.BGB.InstalmentWithdrawalConsequences
open GermanLegalLean.BGB.InstalmentWithdrawalWebsite (OnlineReview)
open GermanLegalLean.BGB.PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open GermanLegalLean.BGB.PerformanceBreach (Occurrence)
open Std.Time

set_option maxRecDepth 14000
set_option maxHeartbeats 25000000

private def onDay (year : Int) (month : Month.Ordinal) (day : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day,0⟩
private abbrev in41 := onDay 2041
private def tick (t : Moment) : Tick := t.tick?.getD 0
private def observed (t : Moment) (id : String) : Occurrence := ⟨id,tick t,.yes⟩
private def dated (t : Moment) (id : String) : DatedOccurrence := ⟨observed t id,t,.yes⟩

private def business := "Modellbahn-Kontor S"
private def customer := "D. Ramm"
private def key := "Lieferfolge W52"
private def conclusion := in41 5 5
private def assessment := onDay 2042 7 21
private def contract : ConsumerContractScope.Contract :=
  ⟨key,customer,business,tick conclusion,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def shop : ConsumerContractScope.Venue := ⟨"Laden in der Lindenstraße",.fixedCommercial,.business,.yes,.unknown⟩
private def atShop : ConsumerContractScope.Contact := ⟨observed conclusion "Im Laden geschlossen",.business,shop,.yes⟩
private def sales : ConsumerContractScope.SalesHistory := {
  faceAtConclusion := ⟨some atShop,.yes⟩
  distanceAtConclusion := ⟨none,.yes⟩
  consumerOffer := ⟨none,.yes⟩
  precedingApproach := ⟨none,.yes⟩
  trip := ⟨none,.yes⟩
  negotiationsExhaustive := .yes
  organisedDistanceSalesOrService := .no
}
private def online : ConsumerContractScope.SalesHistory := {
  sales with faceAtConclusion := ⟨none,.yes⟩
             distanceAtConclusion := ⟨some ⟨observed conclusion "Fernabschluss",.business,.email,.yes⟩,.yes⟩
             organisedDistanceSalesOrService := .yes
}
private def delivery : DeliveryCase := {
  transaction := {asOf := tick assessment, contract, pricePromised := .yes, sales}
  concluded := conclusion
  asOf := assessment
  shape := ⟨.absent .yes,.recorded ⟨"Gleichartige Wagenbausätze der Serie 56",.yes,.yes⟩,.absent .yes⟩
  pledge := .absent .yes
  employer := .absent .yes
  publicInterest := .absent .yes
  court := .absent .yes
}
private def letterForm : Form.DeclarationFacts := {
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes, readable := .yes, declarantNamed := .yes }
private def instructionsAt (t : Moment) : Instruction :=
  ⟨delivery.ref,business,customer,"Belehrung W52",dated t "Belehrung zugestellt",.yes,letterForm,
    ⟨.yes,.yes,.yes,.yes,.yes,.yes⟩,.yes⟩
private def normal : Clock :=
  ⟨delivery,.received (instructionsAt (in41 5 2)),.calendarEnd .yes,.calendarEnd .yes,.unknown⟩
private def lateInstruction : Clock := {normal with history := .received (instructionsAt (in41 6 3))}
private def absence : Clock := {normal with history := .confirmedNone delivery.ref assessment .yes}
private def beyondLimit : Clock := {normal with history := .received (instructionsAt (onDay 2042 6 1))}
private def shopIsUnknown : DeliveryCase := {delivery with transaction.sales.faceAtConclusion := {}}
private def contractNotInQualifyingCategories : DeliveryCase :=
  {delivery with shape := ⟨.absent .yes,.absent .yes,.absent .yes⟩}
private def op (g : Guard) : Bool := !g.established && !g.established false
private def owner : ConsumerWithdrawalBasics.Context :=
  ⟨contract,tick assessment,observed (in41 5 4) "Käufererklärung W52",.yes⟩
private def review : OnlineReview :=
  ⟨owner,⟨key,business,"Freiwilliger Eingang W52",observed (in41 5 6) "Option veröffentlicht",.yes,.yes,.otherClear .yes⟩⟩
private def buyerNotice : ConsumerWithdrawalBasics.Notice :=
  let own := observed (in41 5 18) "Widerruf W52"
  ⟨key,owner.originalDeclaration.name,own,customer,business,.yes,.no,
    some (.assessed ⟨own.name,business,⟨own.atTime,tick (in41 5 19),.yes,.yes⟩,.yes⟩),
    some ⟨own.name,customer,business,observed (in41 5 18) "Freiwilliges Formular gesandt"⟩⟩
private def usingOpt : DistanceWithdrawalPeriod.WebsiteUse :=
  ⟨review.offer.interfaceId,buyerNotice.made.name,.yes⟩
private def confirmation : DistanceWithdrawalPeriod.WebsiteConfirmation :=
  ⟨buyerNotice.made.name,customer,business,observed (in41 5 20) "Bestätigung zum Zugang",letterForm,.yes,.yes⟩
private def exercise : WithdrawalConfirmation :=
  ⟨delivery.ref,business,customer,.occurred (in41 5 19),.yes⟩
private def returns : Returning := ⟨delivery,exercise⟩
private def part : ReturnedItem :=
  ⟨delivery.ref,"Bausatz W56-1",observed (in41 5 8) "Sache empfangen",.yes⟩
private def cost : ReturnCosts := ⟨part,"Rücksendekosten W56-1",.yes,.no⟩
private def loss : Depreciation :=
  ⟨part,observed (in41 5 12) "Lack des Bausatzes entfernt",.yes,.yes,.yes,.yes,
    some (instructionsAt (in41 5 2)),.yes⟩

theorem closed_offline_statutory_delivery_identifies_the_withdrawal_clock :
    (normal.scope advisorySource).established ∧
    ({normal with delivery.transaction.sales := online}.scope advisorySource).established false ∧
    op ({normal with delivery := shopIsUnknown}.scope advisorySource) ∧
    ({normal with delivery := contractNotInQualifyingCategories}.scope advisorySource).established false ∧
    (normal.ordinaryStart.2.bind Moment.tick?) = some (tick conclusion) :=
  by decide +kernel

theorem compliant_later_notice_changes_start_but_an_unmatched_notice_does_not :
    (lateInstruction.ordinaryStart.2.bind Moment.tick?) = some (tick (in41 6 3)) ∧
    (lateInstruction.timelyDispatch (dated (in41 6 17) "Widerruf am letzten Tag")).established ∧
    (lateInstruction.timelyDispatch (dated (in41 6 18) "Widerruf nach Frist")).established false ∧
    op ({normal with history := .received {instructionsAt (in41 5 2) with recipient := "Fremder Kunde"}}.ordinaryStart.1) ∧
    op ({normal with history := .received {instructionsAt (in41 5 2) with content.timelyDispatchSuffices := .no}}.ordinaryStart.1) :=
  by decide +kernel

theorem delivery_long_stop_runs_from_conclusion_and_later_notice_cannot_restore_it :
    (absence.absoluteLimit.2.map Deadlines.dateText) = some "2042-05-19" ∧
    (absence.timelyDispatch (dated (onDay 2042 5 19) "Noch innerhalb der Höchstfrist")).established ∧
    (absence.timelyDispatch (dated (onDay 2042 5 20) "Erloschene Grenze")).established false ∧
    (beyondLimit.ordinaryStart.1.established false) ∧
    ({normal with history := .unknown}.timelyDispatch (dated (in41 5 10) "Noch vor dem frühesten Ablauf")).established :=
  by decide +kernel

theorem separate_website_option_remains_possible_for_the_shop_contract :
    (review.voluntaryOffer normal).established ∧
    (review.confirmationOwed normal usingOpt buyerNotice).established ∧
    (review.confirmationComplies normal usingOpt buyerNotice confirmation).established ∧
    (review.confirmationOwed normal {usingOpt with sentThroughThatForm := .no} buyerNotice).established false ∧
    (review.confirmationComplies normal usingOpt buyerNotice
      {confirmation with durable.unchangedReproduction := .no}).established false :=
  by decide +kernel

theorem cross_reference_applies_only_to_the_selected_rules_and_this_actual_withdrawal :
    (returns.section357Correspondence .restitutionTime).established ∧
    (returns.section357Correspondence .outboundDeliveryCosts).established ∧
    (returns.section357Correspondence .repaymentMethod).established ∧
    (returns.section357Correspondence .rightToWithhold).established ∧
    (returns.section357Correspondence .offeredCollection).established ∧
    (returns.section357Correspondence .returnCosts).established false ∧
    (returns.section357Correspondence .mandatoryCollection).established false ∧
    (returns.section357Correspondence .digitalProducts).established false ∧
    ({returns with withdrawal.recipient := "Anderer Unternehmer"}.section357Correspondence .restitutionTime).established false ∧
    op ({returns with withdrawal.completedUnderSection355ForThisContract := .unknown}.section357Correspondence .restitutionTime) :=
  by decide +kernel

theorem direct_return_cost_and_value_loss_are_independent_questions :
    (cost.consumerBears returns).established ∧
    (cost.businessBears returns).established false ∧
    ({cost with businessAgreedToPayForThisReturn := .yes}.businessBears returns).established ∧
    ({cost with businessAgreedToPayForThisReturn := .yes}.consumerBears returns).established false ∧
    op ({cost with businessAgreedToPayForThisReturn := .unknown}.consumerBears returns) ∧
    ({cost with directlyCausedBySendingThisItemBack := .no}.consumerBears returns).established false ∧
    (loss.compensationOwed returns).established ∧
    op ({loss with instruction := none}.compensationOwed returns) ∧
    ({loss with exceedsInspectionOfGoods := .no}.compensationOwed returns).established false ∧
    ({loss with manipulationAttributedToConsumer := .no}.compensationOwed returns).established false ∧
    ({loss with lossDueToThisHandlingOfThisItem := .no}.compensationOwed returns).established false :=
  by decide +kernel

#print axioms closed_offline_statutory_delivery_identifies_the_withdrawal_clock
#print axioms compliant_later_notice_changes_start_but_an_unmatched_notice_does_not
#print axioms delivery_long_stop_runs_from_conclusion_and_later_notice_cannot_restore_it
#print axioms separate_website_option_remains_possible_for_the_shop_contract
#print axioms cross_reference_applies_only_to_the_selected_rules_and_this_actual_withdrawal
#print axioms direct_return_cost_and_value_loss_are_independent_questions

end GermanLegalLean.Verification.IndependentInstalmentWithdrawal
