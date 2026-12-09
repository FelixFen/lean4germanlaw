import GermanLegalLean.Statutes.BGB.PurchaseObligationsAndLegalDefects
import GermanLegalLean.Statutes.BGB.ConditionalActs

namespace GermanLegalLean.BGB.PurchaseTitleRetention

open PurchaseObligationsAndLegalDefects (Sale)
open PerformanceBreach (Occurrence Record)

abbrev defaultSource := "bgb.449.1.1.suspensive-condition-of-full-purchase-price"
abbrev recoverySource := "bgb.449.2.1.recovery-only-after-withdrawal"
abbrev thirdPartySource := "bgb.449.3.1.extended-retention-for-third-party-debts-invalid"

inductive ContractReading where
  | doubt | confirmedFullPriceCondition | other | unknown | disputed
  deriving Repr

structure Retention where
  sale : Sale
  clause : String
  movability : Evidence := .unknown
  ownPriceRetentionAgreed : Evidence := .unknown
  applicableRetentionAgreement : Evidence := .unknown
  reading : ContractReading := .unknown
  deriving Repr

def Retention.scope (f : Retention) (source : String) : Guard := .all [f.sale.scope source,
  .check "Eigentumsvorbehaltsklausel in diesem Sachkauf bezeichnet" (!f.clause.isEmpty),
  .fact "Kaufgegenstand ist beweglich" f.movability [source, Objects.thingSource]]

def Retention.agreed (f : Retention) : Guard := .all [f.scope defaultSource,
  .fact "Verkäufer hat sich bis zur Zahlung genau des vereinbarten Kaufpreises das Eigentum vorbehalten"
    f.ownPriceRetentionAgreed [defaultSource],
  .fact "Zugeordneter Vorbehalt ist für diese eigene Kaufpreisforderung rechtlich maßgeblich"
    f.applicableRetentionAgreement [defaultSource]]

def Retention.doubt (f : Retention) : Guard := .fact "Nach Auslegung bleibt die genaue Form dieses Vorbehalts im Zweifel"
  (match f.reading with
    | .doubt => .yes | .other | .confirmedFullPriceCondition => .no
    | .unknown => .unknown | .disputed => .disputed) [defaultSource]

def Retention.conditioned (f : Retention) : Guard := .all [f.agreed,
  .any [f.doubt, .fact "Aufschiebende Wirkung der Kaufpreisbedingung wurde ausdrücklich festgestellt"
    (match f.reading with
      | .confirmedFullPriceCondition => .yes | .doubt | .other => .no
      | .unknown => .unknown | .disputed => .disputed) [defaultSource]]]

structure PricePayment where
  saleId : String
  thing : String
  act : Occurrence
  relatesToThisBuyersOwnPrice : Evidence := .unknown
  entirePriceDischarged : Evidence := .unknown
  deriving Repr

structure Conveyance where
  saleId : String
  thing : String
  disposition : Occurrence
  otherElementsOfTransferApartFromCondition : Evidence := .unknown
  payment : Record PricePayment := {}
  preventionOrProcurement : Option ConditionalActs.Interference := none
  goodFaithCaseFactsExhausted : Evidence := .unknown
  deriving Repr

def PricePayment.qualifies (f : PricePayment) (r : Retention) : Guard := .all [
  .check "Tilgungsbefund betrifft denselben Vertrag und dieselbe Kaufsache" (f.saleId == r.sale.id && f.thing == r.sale.thing),
  f.act.observed r.sale.asOf "Zahlungsvorgang für den maßgeblichen Preis" [defaultSource],
  .check "Ausgewertete Zahlung erfolgte spätestens bis zur Bewertung und frühestens beim Kaufabschluss"
    (r.sale.conclusion.atTime ≤ f.act.atTime),
  .fact "Zahlung wird auf die Kaufpreisforderung dieses Verkäufers gegen diesen Käufer angerechnet"
    f.relatesToThisBuyersOwnPrice [defaultSource],
  .fact "Gesamter vereinbarter Kaufpreis ist im Ergebnis dieser Zahlung rechtlich erfüllt"
    f.entirePriceDischarged [defaultSource]]

def asEvidence (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no else
  if g.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

def Conveyance.pairing (c : Conveyance) (r : Retention) : Guard := .all [r.scope defaultSource,
    .check "Kauf und bedingtes Verfügungsgeschäft betreffen denselben Gegenstand"
      (c.saleId == r.sale.id && c.thing == r.sale.thing && !c.disposition.name.isEmpty),
    c.disposition.observed r.sale.asOf "Nach außen belegtes Verfügungsgeschäft über die Kaufsache" [defaultSource],
    .fact "Andere Voraussetzungen der konkret bezeichneten Übereignung sind festgestellt"
      c.otherElementsOfTransferApartFromCondition [defaultSource]]

def Conveyance.facts (c : Conveyance) (r : Retention) : ConditionalActs.Facts :=
  let performed := c.payment.guard "Vollständige Wirkung einer zugeordneten Zahlung" [defaultSource] fun payment => .all [
    payment.qualifies r,
    .check "Gesondert ausgewerteter Eintritt der Zahlung liegt bei oder nach der Verfügung"
      (c.disposition.atTime ≤ payment.act.atTime)]
  { act := c.disposition.name, effect := "Eigentumsübergang an der konkret bezeichneten Kaufsache",
    madeAt := c.disposition.atTime, asOf := r.sale.asOf, otherwiseMade := asEvidence (c.pairing r),
    agreedAtMaking := asEvidence r.conditioned, actualOccurrenceByAssessment := asEvidence performed,
    actualAt := if performed.established then c.payment.selected.map (·.act.atTime) else none,
    interference := c.preventionOrProcurement, interferenceClosed := c.goodFaithCaseFactsExhausted,
    initialObject := some r.sale.thing, conditionalDisposition := .yes }

def Conveyance.alreadyFulfilled (c : Conveyance) (r : Retention) : Guard := .all [c.pairing r, r.conditioned,
  c.payment.guard "Bereits vollständig erfüllter Kaufpreis bei der tatsächlichen Übereignung" [defaultSource]
    (fun payment => .all [payment.qualifies r,
      .check "Vollständige Zahlung liegt vor dem bezeichneten Verfügungsgeschäft"
        (payment.act.atTime < c.disposition.atTime)]),
  .fact "Keine weitere nach § 162 für den vor der Übereignung gezahlten Kaufpreis relevante Einwirkung"
    (if c.preventionOrProcurement.isSome then .unknown else c.goodFaithCaseFactsExhausted)
    [ConditionalActs.preventedSource, ConditionalActs.procuredSource]]

structure Withdrawal where
  seller : String
  saleId : String
  act : Occurrence
  withdrawalLegallyEffectiveForThisSale : Evidence := .unknown
  deriving Repr

structure RecoveryCase where
  retention : Retention
  withdrawal : Record Withdrawal := {}
  reliedOnRetentionToRecover : Evidence := .unknown
  deriving Repr

def RecoveryCase.exercised (f : RecoveryCase) : Guard :=
  let r := f.retention
  f.withdrawal.guard "Verkäufer ist wirksam von genau diesem Kaufvertrag zurückgetreten" [recoverySource] fun w => .all [
    .check "Rücktritt betrifft genau diesen Kauf und dessen Verkäufer" (w.saleId == r.sale.id && w.seller == r.sale.seller),
    w.act.observed r.sale.asOf "Rücktrittserklärung des Verkäufers" [recoverySource],
    .check "Rücktritt liegt frühestens bei Kaufabschluss" (r.sale.conclusion.atTime ≤ w.act.atTime),
    .fact "Rücktritt hat die konkrete rechtliche Wirkung für diesen Vertrag"
      w.withdrawalLegallyEffectiveForThisSale [recoverySource]]

structure ThirdPartyCondition where
  retention : Retention
  conditionId : String
  thirdParty : String
  additionalClaim : String
  formationOfRetentionClause : Occurrence
  transferDependsOnFulfillingThisAdditionalClaim : Evidence := .unknown
  claimBelongsToThirdParty : Evidence := .unknown
  deriving Repr

inductive Effect where
  | defaultFullPriceCondition | conditionalOwnershipTransfer | recoveryConditionNotMet | withdrawalConditionMet
  | thirdPartyConditionInvalid
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .defaultFullPriceCondition => "Im geprüften Zweifel ist vollständige Kaufpreiszahlung die aufschiebende Bedingung der Übereignung."
  | .conditionalOwnershipTransfer => "Die aufschiebend bedingte Eigentumswirkung tritt zum für diese Übereignung abgeleiteten Zeitpunkt ein."
  | .recoveryConditionNotMet => "Der Verkäufer kann die Sache aus dem Eigentumsvorbehalt wegen fehlenden Rücktritts derzeit nicht herausverlangen."
  | .withdrawalConditionMet => "Die Rücktrittsvoraussetzung des § 449 Abs. 2 ist für den bezeichneten Kauf erfüllt."
  | .thirdPartyConditionInvalid => "Der Eigentumsvorbehalt ist in dem Umfang nichtig, in dem der Eigentumsübergang von der Erfüllung der bezeichneten Drittforderung abhängig ist."

def titleRules (r : Retention) (c : Conveyance) : List (Branch Effect) :=
  let subject := s!"{r.sale.subject}, Vorbehalt {r.clause}"
  let conditions := (ConditionalActs.branches (c.facts r)).filter (·.outcome == .takesEffect)
  [⟨"retention-interpreted-as-full-price-condition", [defaultSource], subject, .defaultFullPriceCondition,
    .all [r.agreed, r.doubt], none⟩,
   ⟨"retention-condition-already-fulfilled-at-transfer", [defaultSource, ConditionalActs.startsSource],
     subject, .conditionalOwnershipTransfer, c.alreadyFulfilled r, some c.disposition.atTime⟩] ++
    conditions.map (fun b => ⟨"retention-" ++ b.id,
      defaultSource :: b.sources, subject, .conditionalOwnershipTransfer,
      .all [r.conditioned, b.guard], b.eventAt⟩)

def recoveryRules (f : RecoveryCase) : List (Branch Effect) :=
  let r := f.retention
  let scope := Guard.all [r.scope recoverySource,
    .fact "Ein rechtlich maßgeblicher Vorbehalt sichert das Eigentum an dieser Sache"
      r.applicableRetentionAgreement [recoverySource],
    .fact "Herausgabeverlangen wird auf gerade diesen Eigentumsvorbehalt gestützt"
      f.reliedOnRetentionToRecover [recoverySource]]
  [⟨"retention-without-withdrawal-insufficient-for-recovery", [recoverySource], r.sale.subject, .recoveryConditionNotMet,
      .all [scope, .deny f.exercised], none⟩,
   ⟨"retention-withdrawal-condition-met", [recoverySource], r.sale.subject, .withdrawalConditionMet,
      .all [scope, f.exercised], f.withdrawal.selected.map (·.act.atTime)⟩]

def thirdPartyRule (f : ThirdPartyCondition) : Branch Effect :=
  let r := f.retention
  ⟨"retention-third-party-condition-invalid", [thirdPartySource],
    s!"{r.sale.subject}, Bedingung {f.conditionId}, Drittforderung {f.additionalClaim}", .thirdPartyConditionInvalid,
    .all [r.scope thirdPartySource,
      .check "Bezeichnete Forderung steht einer konkret benannten dritten Person zu"
        (!f.thirdParty.isEmpty && f.thirdParty != r.sale.buyer && f.thirdParty != r.sale.seller &&
          !f.conditionId.isEmpty && !f.additionalClaim.isEmpty),
      f.formationOfRetentionClause.observed r.sale.asOf "Vereinbarung der bezeichneten Klausel" [thirdPartySource],
      .fact "Die Forderung steht zum maßgeblichen Zeitpunkt der bezeichneten dritten Person zu"
        f.claimBelongsToThirdParty [thirdPartySource],
      .fact "Die Klausel macht den Eigentumsübergang von der Erfüllung gerade dieser Forderung durch den Käufer abhängig"
        f.transferDependsOnFulfillingThisAdditionalClaim [thirdPartySource]], some f.formationOfRetentionClause.atTime⟩

def exampleSale : Sale := { PurchaseObligationsAndLegalDefects.exampleSale with
  thing := "Maschine M", asLand := .no, asOf := 50 }

def exampleRetention : Retention := ⟨exampleSale, "Kaufpreisvorbehalt A", .yes, .yes, .yes, .doubt⟩

def examplePayment : PricePayment := ⟨exampleSale.id, exampleSale.thing, ⟨"Zahlung der letzten Rate", 37, .yes⟩, .yes, .yes⟩

def exampleConveyance : Conveyance := {
  saleId := exampleSale.id, thing := exampleSale.thing, disposition := ⟨"Bedingte Übereignung", 29, .yes⟩,
  otherElementsOfTransferApartFromCondition := .yes, payment := ⟨some examplePayment, .yes⟩,
  goodFaithCaseFactsExhausted := .yes }

def examplePartial : Conveyance := { exampleConveyance with
  payment := ⟨some { examplePayment with entirePriceDischarged := .no }, .yes⟩ }

def exampleWithdrawal : Withdrawal := ⟨exampleSale.seller, exampleSale.id, ⟨"Rücktritt vom Kauf", 42, .yes⟩, .yes⟩

def exampleRecovery : RecoveryCase := ⟨exampleRetention, ⟨none, .yes⟩, .yes⟩

def exampleThirdParty : ThirdPartyCondition := ⟨exampleRetention, "Zusatz Z", "Bank D", "Drittforderung F",
  ⟨"Klausel Z vereinbart", 20, .yes⟩, .yes, .yes⟩

def supported (branches : List (Branch Effect)) (effect : Effect) : Bool :=
  branches.any (fun b => decide (b.outcome = effect) && b.supported)

def supportedAt (branches : List (Branch Effect)) (effect : Effect) (time : Tick) : Bool :=
  branches.any (fun b => decide (b.outcome = effect) && b.eventAt == some time && b.supported)

def unresolved (branches : List (Branch Effect)) (effect : Effect) : Bool :=
  branches.any (fun b => decide (b.outcome = effect) && !b.supported && !b.guard.established false)

theorem fullPaymentActivatesOnlyTheActuallyUndertakenConditionalTransfer :
    supported (titleRules exampleRetention exampleConveyance) .defaultFullPriceCondition ∧
    supportedAt (titleRules exampleRetention exampleConveyance) .conditionalOwnershipTransfer 37 ∧
    !(supported (titleRules exampleRetention examplePartial) .conditionalOwnershipTransfer) ∧
    !(supported (titleRules exampleRetention { exampleConveyance with otherElementsOfTransferApartFromCondition := .no })
      .conditionalOwnershipTransfer) ∧
    !(supported (titleRules { exampleRetention with sale := { exampleSale with asOf := 36 } } exampleConveyance)
      .conditionalOwnershipTransfer) := by decide

theorem conditionalPaymentRequiresSaleAndPriceIdentityAndCannotBeAssumed :
    !(supported (titleRules exampleRetention { exampleConveyance with payment := ⟨some { examplePayment with
      saleId := "anderer Kauf", relatesToThisBuyersOwnPrice := .yes }, .yes⟩ }) .conditionalOwnershipTransfer) ∧
    unresolved (titleRules exampleRetention { exampleConveyance with payment := {} }) .conditionalOwnershipTransfer ∧
    !(supported (titleRules { exampleRetention with reading := .other } exampleConveyance) .defaultFullPriceCondition) ∧
    supportedAt (titleRules { exampleRetention with reading := .confirmedFullPriceCondition } exampleConveyance)
      .conditionalOwnershipTransfer 37 := by decide

theorem badFaithPreventionUsesExistingConditionalSemantics :
    supportedAt (titleRules exampleRetention { examplePartial with
      preventionOrProcurement := some ⟨.prevention, 38, .yes, .yes, .yes, some 38⟩ }) .conditionalOwnershipTransfer 38 ∧
    !(supported (titleRules exampleRetention { examplePartial with
      preventionOrProcurement := some ⟨.prevention, 38, .yes, .no, .yes, some 38⟩ }) .conditionalOwnershipTransfer) := by decide

theorem priorFullPaymentDoesNotMoveOwnershipBeforeTheDisposition :
    supportedAt (titleRules exampleRetention { exampleConveyance with payment := ⟨some { examplePayment with
      act := ⟨"Frühere vollständige Zahlung", 27, .yes⟩ }, .yes⟩ }) .conditionalOwnershipTransfer 29 ∧
    !(supportedAt (titleRules exampleRetention { exampleConveyance with payment := ⟨some { examplePayment with
      act := ⟨"Frühere vollständige Zahlung", 27, .yes⟩ }, .yes⟩ }) .conditionalOwnershipTransfer 27) := by decide

theorem reservedTitleRequiresEffectiveWithdrawalOfSameSellerAndSaleForRecovery :
    supported (recoveryRules exampleRecovery) .recoveryConditionNotMet ∧
    unresolved (recoveryRules { exampleRecovery with withdrawal := {} }) .recoveryConditionNotMet ∧
    supported (recoveryRules { exampleRecovery with withdrawal := ⟨some exampleWithdrawal, .yes⟩ }) .withdrawalConditionMet ∧
    supported (recoveryRules { exampleRecovery with withdrawal := ⟨some { exampleWithdrawal with saleId := "fremder Kauf" }, .yes⟩ })
      .recoveryConditionNotMet := by decide

theorem thirdPartyConditionInvalidityDoesNotRequireCorporateAffiliation :
    (thirdPartyRule exampleThirdParty).supported ∧
    (thirdPartyRule { exampleThirdParty with thirdParty := exampleSale.seller }).guard.established false ∧
    (thirdPartyRule { exampleThirdParty with transferDependsOnFulfillingThisAdditionalClaim := .no }).guard.established false := by decide

private def sample (id description : String) (branches : List (Branch Effect)) : PackageCase :=
  ⟨"ptr-" ++ id, description, branches.map (Branch.map Effect.label), some exampleSale.asOf, [], []⟩

def cases : List PackageCase := [
  sample "last-installment" "Bedingte Übereignung bei t=29. Vollständige Kaufpreiszahlung bei t=37." (titleRules exampleRetention exampleConveyance),
  sample "installment-only" "Eine Rate ist geleistet. Vollständige Kaufpreiszahlung ist ausdrücklich verneint." (titleRules exampleRetention examplePartial),
  sample "payment-open" "Die sonstigen Übereignungsvoraussetzungen sind belegt. Kaufpreiszahlung ist noch nicht ermittelt."
    (titleRules exampleRetention { exampleConveyance with payment := {} }),
  sample "no-disposition" "Vollständige Zahlung liegt vor. Andere Voraussetzungen der Übereignung fehlen ausdrücklich."
    (titleRules exampleRetention { exampleConveyance with otherElementsOfTransferApartFromCondition := .no }),
  sample "different-contract-payment" "Der als Zahlung vorgelegte Beleg betrifft einen anderen Kaufvertrag."
    (titleRules exampleRetention { exampleConveyance with payment := ⟨some { examplePayment with saleId := "anderer Kauf" }, .yes⟩ }),
  sample "unambiguous-other-transfer" "Der gesetzliche Zweifelsfall ist aufgrund eines eindeutigen anderen Vertragsinhalts ausgeschlossen."
    (titleRules { exampleRetention with reading := .other } exampleConveyance),
  sample "determined-condition" "Die genaue Wirkung der Kaufpreisbedingung ist unabhängig von der gesetzlichen Zweifelsregel festgestellt."
    (titleRules { exampleRetention with reading := .confirmedFullPriceCondition } exampleConveyance),
  sample "deemed-payment" "Die mit der Kaufpreisbedingung verbundene Verhinderung ist nach den Voraussetzungen des § 162 als wider Treu und Glauben bewertet."
    (titleRules exampleRetention { examplePartial with preventionOrProcurement := some ⟨.prevention, 38, .yes, .yes, .yes, some 38⟩ }),
  sample "paid-before-disposition" "Der Kaufpreis ist vor dem gesonderten Verfügungsgeschäft vollständig gezahlt. Die Eigentumswirkung beginnt erst mit der Übereignung."
    (titleRules exampleRetention { exampleConveyance with payment := ⟨some { examplePayment with
      act := ⟨"Frühere vollständige Zahlung", 27, .yes⟩ }, .yes⟩ }),
  sample "recovery-without-withdrawal" "Herausgabe wird auf den Vorbehalt gestützt. Eine abschließend geprüfte Rücktrittsakte ergibt keinen Rücktritt."
    (recoveryRules exampleRecovery),
  sample "recovery-withdrawal-open" "Der rechtlich erhebliche Rücktritt bleibt eine offene Prämisse."
    (recoveryRules { exampleRecovery with withdrawal := {} }),
  sample "recovery-after-withdrawal" "Wirksamer Rücktritt desselben Verkäufers von genau diesem Kauf ist belegt."
    (recoveryRules { exampleRecovery with withdrawal := ⟨some exampleWithdrawal, .yes⟩ }),
  sample "recovery-wrong-withdrawal" "Ein Rücktritt von einem anderen Vertrag zählt für diese Herausgabefrage nicht."
    (recoveryRules { exampleRecovery with withdrawal := ⟨some { exampleWithdrawal with saleId := "fremder Kauf" }, .yes⟩ }),
  sample "third-party-title-condition" "Eine selbständige Klausel bindet Eigentum zusätzlich an eine genau bezeichnete fremde Bankforderung."
    [thirdPartyRule exampleThirdParty],
  sample "seller-own-claim" "Die betrachtete Forderung ist eine eigene Forderung des Verkäufers."
    [thirdPartyRule { exampleThirdParty with thirdParty := exampleSale.seller }],
  sample "third-party-obligation-without-property-condition" "Eine Drittposition ist vorhanden. Eigentumsübergang hängt ausdrücklich nicht von ihr ab."
    [thirdPartyRule { exampleThirdParty with transferDependsOnFulfillingThisAdditionalClaim := .no }]]

def package : Package := ⟨"purchase-title-retention", "Eigentumsvorbehalt, Rücktritt und Drittforderungen (§ 449 BGB)", cases⟩

end GermanLegalLean.BGB.PurchaseTitleRetention
