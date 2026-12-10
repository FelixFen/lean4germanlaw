import GermanLegalLean.Statutes.BGB.InstalmentWithdrawalPeriods

namespace GermanLegalLean.BGB.InstalmentWithdrawalConsequences

open InstalmentDeliveryContracts (DeliveryCase WithdrawalConfirmation)
open InstalmentWithdrawalPeriods (Instruction)
open LoanObligations (LoanRef)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev transferSource := "bgb.357d.1.corresponding-restitution-rules"
abbrev returnCostsSource := "bgb.357d.2.consumer-bears-direct-return-costs-unless-trader-agrees"
abbrev valueSource := "bgb.357d.3.value-loss-with-section-246-instruction"

structure Returning where
  delivery : DeliveryCase
  withdrawal : WithdrawalConfirmation
  deriving Repr

def Returning.scope (r : Returning) : Guard := r.withdrawal.exercise r.delivery

inductive Section357 where
  | restitutionTime | outboundDeliveryCosts | repaymentMethod | rightToWithhold | returnCosts
  | offeredCollection | mandatoryCollection | digitalProducts
  deriving Repr

def Section357.coveredByReference : Section357 → Bool
  | .restitutionTime | .outboundDeliveryCosts | .repaymentMethod | .rightToWithhold | .offeredCollection => true
  | .returnCosts | .mandatoryCollection | .digitalProducts => false

def Returning.section357Correspondence (r : Returning) (rule : Section357) : Guard := .all [
  r.scope,.check "Die Teilregel gehört zum Verweis auf § 357 Abs. 1 bis 4 und 6" rule.coveredByReference]

structure ReturnedItem where
  contract : LoanRef
  item : String
  received : Occurrence
  receivedFromTraderForThisInstalment : Evidence := .unknown
  deriving Repr

def ReturnedItem.bound (i : ReturnedItem) (r : Returning) (source : String) : Guard :=
  r.delivery.context.sameLoan i.contract source "Vom Verbraucher empfangene Teilleistung" (.all [
    r.scope,.check "Empfangene Sache und Empfangsvorgang sind konkret bezeichnet" (!i.item.isEmpty && !i.received.name.isEmpty),
    i.received.observed r.delivery.transaction.asOf "Tatsächlicher Empfang dieser Sache" [source],
    .check "Empfang der bezeichneten Sache erfolgte beim oder nach Vertragsschluss"
      (r.delivery.transaction.contract.atTime ≤ i.received.atTime),
    fact source "Verbraucher hat genau diese Sache aufgrund des bezeichneten Ratenlieferungsvertrags empfangen"
      i.receivedFromTraderForThisInstalment])

structure ReturnCosts where
  item : ReturnedItem
  cost : String
  directlyCausedBySendingThisItemBack : Evidence := .unknown
  businessAgreedToPayForThisReturn : Evidence := .unknown
  deriving Repr

def ReturnCosts.eligible (c : ReturnCosts) (r : Returning) : Guard := .all [
  c.item.bound r returnCostsSource,.check "Beurteilte Kostenposition ist identifiziert" !c.cost.isEmpty,
  fact returnCostsSource "Kosten entstehen unmittelbar durch die Rücksendung dieser empfangenen Sache"
    c.directlyCausedBySendingThisItemBack]

def ReturnCosts.agreement (c : ReturnCosts) : Guard :=
  fact returnCostsSource "Der konkrete Unternehmer hat sich zur Tragung dieser Rücksendekosten bereit erklärt"
    c.businessAgreedToPayForThisReturn

def ReturnCosts.consumerBears (c : ReturnCosts) (r : Returning) : Guard :=
  .all [c.eligible r,.deny c.agreement]

def ReturnCosts.businessBears (c : ReturnCosts) (r : Returning) : Guard :=
  .all [c.eligible r,c.agreement]

structure Depreciation where
  item : ReturnedItem
  manipulation : Occurrence
  manipulationAttributedToConsumer : Evidence := .unknown
  exceedsInspectionOfGoods : Evidence := .unknown
  separatelyEstablishedLoss : Evidence := .unknown
  lossDueToThisHandlingOfThisItem : Evidence := .unknown
  instruction : Option Instruction := none
  timingOfInstructionSufficesForCompensation : Evidence := .unknown
  deriving Repr

def Depreciation.compensationOwed (d : Depreciation) (r : Returning) : Guard := .all [
  d.item.bound r valueSource,
  .check "Der beurteilte Umgang ist als eigener Vorgang nach dem Empfang der bezeichneten Sache identifiziert"
    (!d.manipulation.name.isEmpty && d.manipulation.name != d.item.received.name && d.item.received.atTime ≤ d.manipulation.atTime),
  d.manipulation.observed r.delivery.transaction.asOf "Konkret geprüfter Umgang mit der empfangenen Sache" [valueSource],
  fact valueSource "Der konkret geprüfte Umgang ist dem Verbraucher zuzurechnen" d.manipulationAttributedToConsumer,
  fact valueSource "Der Umgang war für die Prüfung der Beschaffenheit, der Eigenschaften und der Funktionsweise nicht nötig"
    d.exceedsInspectionOfGoods,
  fact valueSource "Bei genau dieser Sache ist ein eigenständiger Wertverlust nachgewiesen" d.separatelyEstablishedLoss,
  fact valueSource "Gerade der bezeichnete Umgang verursachte diesen Wertverlust" d.lossDueToThisHandlingOfThisItem,
  match d.instruction with
  | some informed => .all [informed.delivered r.delivery,
      fact valueSource "Die nach Art. 246 Abs. 3 EGBGB geprüfte Belehrung erfolgte rechtzeitig für diese Wertersatzfrage"
        d.timingOfInstructionSufficesForCompensation]
  | none => gap valueSource "Ordnungsgemäße und rechtlich rechtzeitige Unterrichtung über das Widerrufsrecht nach Art. 246 Abs. 3 EGBGB"]

end GermanLegalLean.BGB.InstalmentWithdrawalConsequences
