import GermanLegalLean.Statutes.BGB.PurchaseProductConformity
import GermanLegalLean.Statutes.BGB.CreditorDefault

namespace GermanLegalLean.BGB.PurchaseRiskAndCosts

open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseProductConformity (Examination PurchaseSetting)
open PerformanceBreach (Occurrence Record)

abbrev deliveryRiskSource := "bgb.446.1.handover-risk-transfer"
abbrev deliveryBenefitsSource := "bgb.446.2.handover-benefits-and-burdens"
abbrev buyerDefaultSource := "bgb.446.3.buyer-acceptance-default-equivalent"
abbrev shippingRiskSource := "bgb.447.1.1.shipment-to-different-place-on-buyers-request"
abbrev shippingInstructionsSource := "bgb.447.2.1.damage-for-deviation-from-shipping-instruction"
abbrev handoverCostSource := "bgb.448.1.1.seller-handover-costs"
abbrev acceptanceCostSource := "bgb.448.1.1.buyer-acceptance-and-shipment-costs"
abbrev landCostSource := "bgb.448.2.1.buyer-conveyancing-costs"
abbrev consumerCarrierSource := "bgb.475.2.1.buyers-unprompted-appointment-of-carrier"
abbrev consumerInstructionSource := "bgb.475.3.2.shipment-instruction-liability-inapplicable"

structure Event where
  saleId : String
  thing : String
  happened : Occurrence
  deriving Repr

def Event.belongsAt (event : Event) (f : Sale) (source label : String) : Guard := .all [
  .check "Beobachtung betrifft genau diesen Kauf und diese Sache" (event.saleId == f.id && event.thing == f.thing),
  .check "Vorgang erfolgte frühestens beim Abschluss dieses Kaufvertrags" (f.conclusion.atTime ≤ event.happened.atTime),
  event.happened.observed f.asOf label [source]]

structure Handover where
  event : Event
  legallyTransfersPossessionToBuyer : Evidence := .unknown
  deriving Repr

inductive DefaultBasis where
  | assessed (established : Evidence)
  | derived (facts : CreditorDefault.Facts) (saleDeliveryId : String) (legallyThisSaleDelivery : Evidence)
  deriving Repr

structure BuyerDefault where
  event : Event
  basis : DefaultBasis := .assessed .unknown
  holderOfLegalAcceptanceDuty : String
  deriving Repr

def BuyerDefault.fromCreditorDefault (facts : CreditorDefault.Facts) (delivery : String)
    (legallyThisSaleDelivery : Evidence) : BuyerDefault :=
  ⟨⟨facts.key.obligation, facts.key.subject, ⟨"Eintritt des Annahmeverzugs für " ++ facts.key.item, facts.time, .yes⟩⟩,
    .derived facts delivery legallyThisSaleDelivery, facts.key.creditor⟩

def BuyerDefault.qualification (d : BuyerDefault) (sale : Sale) : Guard := match d.basis with
  | .assessed established => .fact "Annahmeverzug für genau diese Leistung ist rechtlich festgestellt"
      established [buyerDefaultSource, CreditorDefault.entrySource]
  | .derived facts delivery qualifies => .all [
      .check "Annahmeverzug, Verkauf, Sache, Käufer, Verkäufer, Lieferung und Bezugspunkt sind eindeutig zugeordnet"
        (facts.key.obligation == sale.id && facts.key.subject == sale.thing && facts.key.debtor == sale.seller &&
          facts.key.creditor == sale.buyer && facts.key.item == delivery && !delivery.isEmpty &&
          facts.time == d.event.happened.atTime),
      .fact "Die konkret bezeichnete Leistung ist die Übergabe aus demselben Kauf" qualifies [buyerDefaultSource],
      if facts.asOf ≤ sale.asOf then facts.entryGuard
      else .fact "Die Annahmeverzugsakte wurde erst nach dem hier verwendeten Bewertungsstand beurteilt"
        .unknown [buyerDefaultSource, CreditorDefault.entrySource]]

inductive Carrier where
  | forwardingAgent | freightCarrier | designatedPersonOrInstitution | other | unknown | disputed
  deriving Repr

structure Dispatch where
  event : Event
  requestedByBuyerForThisPurchase : Evidence := .unknown
  placeOfPerformance : String
  destination : String
  carrier : String
  carrierKind : Carrier
  handedToDesignatedCarrier : Evidence := .unknown
  appointedByBuyer : Evidence := .unknown
  previouslyNamedBySeller : Evidence := .unknown
  deriving Repr

def Dispatch.isCarrier (f : Dispatch) : Evidence := match f.carrierKind with
  | .forwardingAgent | .freightCarrier | .designatedPersonOrInstitution => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

def Dispatch.consumerGate (f : Dispatch) (setting : PurchaseSetting) : Guard :=
  match setting with
  | .consumerGoodsSale => .all [
      .fact "Käufer hat die bezeichnete Transportperson oder Anstalt beauftragt" f.appointedByBuyer [consumerCarrierSource],
      .deny (.fact "Unternehmer hatte dem Käufer diese Beförderungsperson zuvor benannt"
        f.previouslyNamedBySeller [consumerCarrierSource])]
  | .unknown => .fact "Sonderregime des Verbrauchsgüterkaufs ist geprüft" .unknown [consumerCarrierSource]
  | .disputed => .fact "Sonderregime des Verbrauchsgüterkaufs ist streitig" .disputed [consumerCarrierSource]
  | _ => .top

def Dispatch.baseline (f : Dispatch) (sale : Sale) : Guard := .all [
  f.event.belongsAt sale shippingRiskSource "Auslieferung an die konkrete Beförderungsperson",
  .check "Beförderungsperson, Erfüllungsort und anderer Bestimmungsort sind bestimmt"
    (!f.carrier.isEmpty && !f.placeOfPerformance.isEmpty && !f.destination.isEmpty && f.placeOfPerformance != f.destination),
  .fact "Käufer verlangte gerade die Versendung dieses Kaufgegenstands"
    f.requestedByBuyerForThisPurchase [shippingRiskSource],
  .fact "Beförderungsperson ist Spediteur, Frachtführer oder konkret für diese Versendung bestimmt"
    f.isCarrier [shippingRiskSource],
  .fact "Verkäufer hat genau diese Sache an diese Person oder Stelle ausgeliefert"
    f.handedToDesignatedCarrier [shippingRiskSource]]

def Dispatch.qualifies (f : Dispatch) (sale : Sale) (setting : PurchaseSetting) : Guard :=
  .all [f.baseline sale, f.consumerGate setting]

structure RiskCase where
  sale : Sale
  setting : PurchaseSetting
  handover : Record Handover := {}
  buyerDefault : Record BuyerDefault := {}
  dispatch : Record Dispatch := {}
  deriving Repr

def RiskCase.possessionDelivery (f : RiskCase) : Guard := .all [f.sale.scope deliveryRiskSource,
  f.handover.guard "Übergabe dieses Kaufgegenstands an den Käufer" [deliveryRiskSource] fun h => .all [
    h.event.belongsAt f.sale deliveryRiskSource "Übergabe",
    .fact "Übergabe bewirkt Besitzübertragung für den Käufer"
      h.legallyTransfersPossessionToBuyer [deliveryRiskSource]]]

def RiskCase.acceptanceDefault (f : RiskCase) : Guard := .all [f.sale.scope buyerDefaultSource,
  f.buyerDefault.guard "Eintritt des Annahmeverzugs des konkreten Käufers" [buyerDefaultSource] fun d => .all [
    d.event.belongsAt f.sale buyerDefaultSource "Annahmeverzug dieses Käufers",
    .check "Festgestellter Annahmeverzug betrifft den Käufer" (d.holderOfLegalAcceptanceDuty == f.sale.buyer),
    d.qualification f.sale]]

def RiskCase.shipment (f : RiskCase) : Guard := .all [f.sale.scope shippingRiskSource,
  f.dispatch.guard "Qualifizierte Versendung dieses Kaufgegenstands" [shippingRiskSource, consumerCarrierSource]
    (·.qualifies f.sale f.setting)]

inductive Effect where
  | riskOnBuyer | benefitsToBuyer | burdensOnBuyer | sellerLiableForShippingDamage
  | consumerSpecialShipmentDamageRuleExcluded | sellerPaysHandover | buyerPaysTakingOrShipping
  | buyerPaysConveyancing
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .riskOnBuyer => "Die Gefahr des zufälligen Untergangs und der zufälligen Verschlechterung trifft von dieser Zeit an den Käufer."
  | .benefitsToBuyer => "Dem Käufer gebühren von dieser Zeit an die Nutzungen der Sache."
  | .burdensOnBuyer => "Der Käufer trägt von dieser Zeit an die Lasten der Sache."
  | .sellerLiableForShippingDamage => "Die eigenständige Ersatzpflicht des Verkäufers erfasst den durch die Abweichung von der besonderen Versendungsanweisung verursachten Schaden."
  | .consumerSpecialShipmentDamageRuleExcluded => "Im geprüften Verbrauchsgüterkauf ist die spezielle Haftungsregel des § 447 Abs. 2 nicht anwendbar."
  | .sellerPaysHandover => "Der Verkäufer trägt die bezeichneten Kosten der Übergabe."
  | .buyerPaysTakingOrShipping => "Der Käufer trägt die bezeichneten Abnahmekosten oder die Kosten der Versendung an einen anderen Ort als den Erfüllungsort."
  | .buyerPaysConveyancing => "Der Käufer des Grundstücks trägt die bezeichneten Beurkundungs-, Eintragungs- oder Erklärungskosten nach § 448 Abs. 2."

def riskRules (f : RiskCase) : List (Branch Effect) :=
  let tHandover := f.handover.selected.map (·.event.happened.atTime)
  let tDefault := f.buyerDefault.selected.map (·.event.happened.atTime)
  let tShipment := f.dispatch.selected.map (·.event.happened.atTime)
  let subject := f.sale.subject
  [⟨"purchase-risk-on-handover", [deliveryRiskSource], subject, .riskOnBuyer, f.possessionDelivery, tHandover⟩,
   ⟨"purchase-benefits-on-handover", [deliveryBenefitsSource], subject, .benefitsToBuyer, f.possessionDelivery, tHandover⟩,
   ⟨"purchase-burdens-on-handover", [deliveryBenefitsSource], subject, .burdensOnBuyer, f.possessionDelivery, tHandover⟩,
   ⟨"purchase-risk-on-buyer-default", [buyerDefaultSource, deliveryRiskSource], subject, .riskOnBuyer, f.acceptanceDefault, tDefault⟩,
   ⟨"purchase-benefits-on-buyer-default", [buyerDefaultSource, deliveryBenefitsSource], subject, .benefitsToBuyer, f.acceptanceDefault, tDefault⟩,
   ⟨"purchase-burdens-on-buyer-default", [buyerDefaultSource, deliveryBenefitsSource], subject, .burdensOnBuyer, f.acceptanceDefault, tDefault⟩,
   ⟨"purchase-risk-on-qualifying-dispatch", [shippingRiskSource, consumerCarrierSource], subject, .riskOnBuyer, f.shipment, tShipment⟩]

inductive TransferTime where
  | known (time : Tick) | notYet | notApplicable | unknown | disputed
  deriving Repr, DecidableEq

def RiskCase.transferTime (f : RiskCase) : TransferTime :=
  let applicable := f.sale.scope deliveryRiskSource
  let candidates := (riskRules f).filter (fun b => decide (b.outcome = .riskOnBuyer))
  let evidence := [f.handover.closed, f.buyerDefault.closed, f.dispatch.closed]
  let first := match (supportedBranches candidates).filterMap Branch.eventAt with
    | start :: rest => some (rest.foldl min start)
    | [] => none
  let potentiallyEarlier := candidates.filter (fun b => match first, b.eventAt with
    | some bound, some time => time < bound
    | _, _ => true)
  if applicable.established false then .notApplicable
  else if evidence.contains .disputed || potentiallyEarlier.any
      (fun b => b.guard.gaps.any (fun p => p.evidence == .disputed)) then
    .disputed
  else if applicable.established && evidence.all (· == .yes) && potentiallyEarlier.all (fun b =>
      b.guard.established false || (b.supported && b.eventAt.isSome)) then
    first.elim .notYet .known
  else .unknown

def RiskCase.toExamination (f : RiskCase) (target : Examination) : Examination :=
  let same := f.sale.id == target.sale.id && f.sale.thing == target.sale.thing && f.sale.buyer == target.sale.buyer &&
    f.sale.seller == target.sale.seller && f.sale.conclusion.atTime == target.sale.conclusion.atTime &&
    f.sale.asOf == target.sale.asOf && f.setting == target.setting
  match if same then f.transferTime else .disputed with
  | .known n => { target with riskAt := some n, riskTransferEstablished := .yes }
  | .notYet | .notApplicable => { target with riskAt := none, riskTransferEstablished := .no }
  | .unknown => { target with riskAt := none, riskTransferEstablished := .unknown }
  | .disputed => { target with riskAt := none, riskTransferEstablished := .disputed }

structure ShippingInstruction where
  transmission : Event
  instructionId : String
  addressedByBuyerToSeller : Evidence := .unknown
  particularModePrescribed : Evidence := .unknown
  deviatedFromInstruction : Evidence := .unknown
  urgentReason : Evidence := .unknown
  causallyResultingLoss : Evidence := .unknown
  deriving Repr

def instructionRules (f : RiskCase) (a : ShippingInstruction) : List (Branch Effect) :=
  let consumer := Guard.fact "Verbrauchsgüterkauf liegt vor" (match f.setting with
    | .consumerGoodsSale => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) [consumerInstructionSource]
  let pairedDispatch := f.dispatch.guard "Bezeichnete tatsächliche Versendung" [shippingInstructionsSource] fun s => .all [
    s.baseline f.sale,
    .check "Besondere Anweisung ging dieser Versendung voraus"
      (a.transmission.happened.atTime < s.event.happened.atTime)]
  [⟨"seller-answers-for-unjustified-shipping-deviation", [shippingInstructionsSource, consumerInstructionSource],
      f.sale.subject, .sellerLiableForShippingDamage, .all [f.sale.scope shippingInstructionsSource, .deny consumer,
        a.transmission.belongsAt f.sale shippingInstructionsSource "Besondere Versendungsanweisung",
        .check "Konkrete Anweisung bezeichnet" (!a.instructionId.isEmpty), pairedDispatch,
        .fact "Weisung des Käufers an den Verkäufer belegt" a.addressedByBuyerToSeller [shippingInstructionsSource],
        .fact "Konkrete Art der Versendung besonders vorgeschrieben" a.particularModePrescribed [shippingInstructionsSource],
        .fact "Verkäufer wich von dieser Anweisung ab" a.deviatedFromInstruction [shippingInstructionsSource],
        .deny (.fact "Für die Abweichung bestand ein dringender Grund" a.urgentReason [shippingInstructionsSource]),
        .fact "Gerade diese Abweichung verursachte den bezeichneten Schaden" a.causallyResultingLoss [shippingInstructionsSource]], none⟩,
   ⟨"consumer-shipping-instruction-exclusion", [consumerInstructionSource], f.sale.subject,
      .consumerSpecialShipmentDamageRuleExcluded, .all [f.sale.scope consumerInstructionSource, consumer], none⟩]

inductive CostKind where
  | handover | taking | shipping (placeOfPerformance destination : String)
  | notarialContract | conveyance | registryEntry | declarationForEntry | other | unknown | disputed
  deriving Repr

structure CostCase where
  sale : Sale
  billId : String
  kind : CostKind
  costsActuallyConcernPurchase : Evidence := .unknown
  legalCostAllocationRemainsDefault : Evidence := .unknown
  deriving Repr

def CostKind.scope (kind : CostKind) (source : String) (predicate : CostKind → Bool) : Guard :=
  match kind with
  | .unknown => .fact "Art der konkreten Kosten" .unknown [source]
  | .disputed => .fact "Art der konkreten Kosten" .disputed [source]
  | category => .check "Kostenposition fällt in diesen Regelungszweig" (predicate category)

def costRules (f : CostCase) : List (Branch Effect) :=
  let duty := fun source => Guard.all [f.sale.scope source, .check "Konkrete Kostenposition bezeichnet" (!f.billId.isEmpty),
     .fact "Kosten gehören zum konkreten Kaufgegenstand und Geschäft" f.costsActuallyConcernPurchase [source],
     .fact "Die gesetzliche Kostentragungsregel ist für diesen Posten anwendbar"
       f.legalCostAllocationRemainsDefault [source]]
  let subject := s!"{f.sale.subject}, Kostenposition {f.billId}"
  [⟨"seller-bears-costs-of-handover", [handoverCostSource], subject, .sellerPaysHandover,
      .all [duty handoverCostSource, f.kind.scope handoverCostSource (fun k => match k with | .handover => true | _ => false)], none⟩,
   ⟨"buyer-bears-taking-or-shipping-costs", [acceptanceCostSource], subject, .buyerPaysTakingOrShipping,
      .all [duty acceptanceCostSource, f.kind.scope acceptanceCostSource (fun k => match k with
        | .taking => true
        | .shipping fromPlace target => !fromPlace.isEmpty && !target.isEmpty && fromPlace != target
        | _ => false)], none⟩,
   ⟨"buyer-bears-land-conveyancing-costs", [landCostSource], subject, .buyerPaysConveyancing,
      .all [duty landCostSource, .fact "Der Kaufgegenstand ist ein Grundstück" f.sale.asLand [landCostSource],
        f.kind.scope landCostSource (fun k => match k with
          | .notarialContract | .conveyance | .registryEntry | .declarationForEntry => true
          | _ => false)], none⟩]

def exampleSale : Sale := PurchaseProductConformity.exampleInspection.sale

def event (name : String) (time : Tick) : Event := ⟨exampleSale.id, exampleSale.thing, ⟨name, time, .yes⟩⟩

def exampleHandover : Handover := ⟨event "Übergabe an Käufer" 32, .yes⟩

def exampleAcceptanceDefault : BuyerDefault := ⟨event "Beginn des Annahmeverzugs" 25, .assessed .yes, exampleSale.buyer⟩

def exampleDispatch : Dispatch := {
  event := event "Auslieferung an Spediteur" 27, requestedByBuyerForThisPurchase := .yes,
  placeOfPerformance := "Lager V", destination := "Geschäft B", carrier := "Spedition S", carrierKind := .forwardingAgent,
  handedToDesignatedCarrier := .yes, appointedByBuyer := .yes, previouslyNamedBySeller := .no }

def only (f : α) : Record α := ⟨some f, .yes⟩

def noEvent : Record α := ⟨none, .yes⟩

def exampleRisk : RiskCase := ⟨exampleSale, .businessToBusiness, only exampleHandover, noEvent, only exampleDispatch⟩

def exampleDeliveryId := "Übergabeanspruch des Käufers für " ++ exampleSale.thing

def exampleTender : CreditorDefault.Facts :=
  let key : CreditorDefault.Performance := ⟨exampleSale.id, exampleDeliveryId, exampleSale.thing, exampleSale.seller, exampleSale.buyer⟩
  { key, asOf := exampleSale.asOf, time := 25, obligationExamined := .yes,
    actualOffer := only ⟨key, ⟨"Verkäufer bietet Kaufsache am Erfüllungsort an", 25, .yes⟩, .yes⟩,
    ability := some ⟨key, 25, .yes⟩, acceptance := .notAccepted, tenderTime := .fixedTimeReached, temporaryPrevention := .no }

def riskWithTender (facts : CreditorDefault.Facts) (deliveryConfirmed : Evidence := .yes) : RiskCase :=
  { exampleRisk with buyerDefault := only (BuyerDefault.fromCreditorDefault facts exampleDeliveryId deliveryConfirmed) }

def exampleShippingInstruction : ShippingInstruction :=
  ⟨event "Besondere Bestimmung" 23, "Weisung W", .yes, .yes, .yes, .no, .yes⟩

def exampleCost : CostCase := ⟨exampleSale, "Kosten A", .handover, .yes, .yes⟩

def exampleLandCost : CostCase := {
  exampleCost with sale := PurchaseObligationsAndLegalDefects.exampleSale, kind := .registryEntry }

def supportedAt (branches : List (Branch Effect)) (id : String) (time : Tick) : Bool :=
  branches.any (fun b => b.id == id && b.eventAt == some time && b.supported)

def status (branches : List (Branch Effect)) (id : String) : Option Evidence :=
  (branches.find? (fun b => b.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

theorem dispatchTransfersRiskBeforeInPersonBenefitsAndBurdens :
    exampleRisk.transferTime = .known 27 ∧
    supportedAt (riskRules exampleRisk) "purchase-risk-on-qualifying-dispatch" 27 ∧
    supportedAt (riskRules exampleRisk) "purchase-benefits-on-handover" 32 ∧
    supportedAt (riskRules exampleRisk) "purchase-burdens-on-handover" 32 ∧
    !(supportedAt (riskRules exampleRisk) "purchase-benefits-on-handover" 27) := by decide

theorem acceptanceDefaultOnlyForThisBuyerCanStandInForDelivery :
    ({ exampleRisk with buyerDefault := only exampleAcceptanceDefault } : RiskCase).transferTime = .known 25 ∧
    supportedAt (riskRules { exampleRisk with buyerDefault := only exampleAcceptanceDefault })
      "purchase-burdens-on-buyer-default" 25 ∧
    supportedAt (riskRules { exampleRisk with buyerDefault := only exampleAcceptanceDefault })
      "purchase-benefits-on-buyer-default" 25 ∧
    ({ exampleRisk with buyerDefault := only { exampleAcceptanceDefault with
      holderOfLegalAcceptanceDuty := "andere Person" } } : RiskCase).transferTime = .known 27 := by decide

theorem creditorDefaultSuppliesTheMatchingPurchaseRiskEvent :
    (riskWithTender exampleTender).transferTime = .known 25 ∧
    supportedAt (riskRules (riskWithTender exampleTender)) "purchase-benefits-on-buyer-default" 25 ∧
    supportedAt (riskRules (riskWithTender exampleTender)) "purchase-burdens-on-buyer-default" 25 ∧
    (riskWithTender { exampleTender with ability := some ⟨exampleTender.key, 25, .no⟩ }).transferTime = .known 27 ∧
    (riskWithTender { exampleTender with ability := none }).transferTime = .unknown ∧
    (riskWithTender { exampleTender with key := { exampleTender.key with item := "Andere Leistung im selben Kauf" } }).transferTime = .known 27 ∧
    (riskWithTender exampleTender .unknown).transferTime = .unknown := by decide

theorem earlierCreditorDefaultAssessmentKeepsItsHistoricalEffect :
    (riskWithTender { exampleTender with asOf := 26 }).transferTime = .known 25 ∧
    (riskWithTender { exampleTender with asOf := exampleSale.asOf + 1 }).transferTime = .unknown ∧
    (riskWithTender { exampleTender with asOf := 24 }).transferTime = .known 27 := by decide

theorem carrierAppointmentByConsumerAndAbsenceOfSellerNamingAreCumulative :
    ({ exampleRisk with setting := .consumerGoodsSale } : RiskCase).transferTime = .known 27 ∧
    ({ exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with
      appointedByBuyer := .no } } : RiskCase).transferTime = .known 32 ∧
    ({ exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with
      previouslyNamedBySeller := .yes } } : RiskCase).transferTime = .known 32 ∧
    ({ exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with
      previouslyNamedBySeller := .unknown } } : RiskCase).transferTime = .unknown := by decide

theorem unresolvedEarlierAlternativeDoesNotBlockLaterPositiveTransfer :
    ({ exampleRisk with dispatch := {} } : RiskCase).transferTime = .unknown ∧
    supportedAt (riskRules { exampleRisk with dispatch := {} }) "purchase-risk-on-handover" 32 ∧
    ({ exampleRisk with dispatch := noEvent, handover := noEvent } : RiskCase).transferTime = .notYet ∧
    ({ exampleRisk with sale := { exampleSale with effectiveSaleOfThing := .no } } : RiskCase).transferTime = .notApplicable := by decide

theorem onlyAnEarlierPendingEventCanLeaveEstablishedFirstTransferOpen :
    ({ exampleRisk with handover := only { exampleHandover with
      legallyTransfersPossessionToBuyer := .unknown } } : RiskCase).transferTime = .known 27 ∧
    ({ exampleRisk with handover := only { exampleHandover with
      event := event "mögliche Übergabe" 24, legallyTransfersPossessionToBuyer := .unknown } } : RiskCase).transferTime = .unknown := by decide

theorem defectExaminationUsesExactlyTheMatchedRiskTime :
    (exampleRisk.toExamination PurchaseProductConformity.exampleInspection).riskAt = some 27 ∧
    (exampleRisk.toExamination PurchaseProductConformity.exampleInspection).riskTransferEstablished = .yes ∧
    (exampleRisk.toExamination { PurchaseProductConformity.exampleInspection with
      setting := .consumerGoodsSale }).riskTransferEstablished = .disputed ∧
    (exampleRisk.toExamination { PurchaseProductConformity.exampleInspection with
      sale := { exampleSale with id := "anderer Kauf" } }).riskTransferEstablished = .disputed := by decide

theorem riskTransferDoesNotRemoveSeparateLiabilityForShippingInstructions :
    status (instructionRules exampleRisk exampleShippingInstruction) "seller-answers-for-unjustified-shipping-deviation" = some .yes ∧
    status (instructionRules exampleRisk { exampleShippingInstruction with urgentReason := .yes })
       "seller-answers-for-unjustified-shipping-deviation" = some .no ∧
    status (instructionRules exampleRisk { exampleShippingInstruction with causallyResultingLoss := .unknown })
       "seller-answers-for-unjustified-shipping-deviation" = some .unknown ∧
    status (instructionRules { exampleRisk with setting := .consumerGoodsSale } exampleShippingInstruction)
       "consumer-shipping-instruction-exclusion" = some .yes ∧
    status (instructionRules { exampleRisk with setting := .consumerGoodsSale } exampleShippingInstruction)
       "seller-answers-for-unjustified-shipping-deviation" = some .no := by decide

theorem deliveryAcceptanceAndLandRegisterCostsAreDifferentPositions :
    status (costRules exampleCost) "seller-bears-costs-of-handover" = some .yes ∧
    status (costRules { exampleCost with kind := .taking }) "buyer-bears-taking-or-shipping-costs" = some .yes ∧
    status (costRules { exampleCost with kind := .shipping "Erfüllungsort A" "anderer Ort B" })
      "buyer-bears-taking-or-shipping-costs" = some .yes ∧
    status (costRules { exampleCost with kind := .shipping "Erfüllungsort A" "Erfüllungsort A" })
      "buyer-bears-taking-or-shipping-costs" = some .no ∧
    status (costRules exampleLandCost) "buyer-bears-land-conveyancing-costs" = some .yes ∧
    status (costRules { exampleLandCost with sale := { exampleLandCost.sale with asLand := .no } })
      "buyer-bears-land-conveyancing-costs" = some .no := by decide

private def sample (id description : String) (branches : List (Branch Effect)) : PackageCase :=
  ⟨"prc-" ++ id, description, branches.map (Branch.map Effect.label), some exampleSale.asOf, [], []⟩

def cases : List PackageCase := [
  sample "dispatch-before-handover" "Beauftragte Spedition erhält die Sache bei t=27. Übergabe an den Käufer erfolgt bei t=32."
    (riskRules exampleRisk),
  sample "acceptance-default" "Annahmeverzug für genau diese Leistung ist bei t=25 festgestellt."
    (riskRules { exampleRisk with buyerDefault := only exampleAcceptanceDefault }),
  sample "other-acceptance-default" "Das behauptete Annahmeverzugsergebnis gehört nicht zu diesem Kaufgegenstand."
    (riskRules { exampleRisk with buyerDefault := only { exampleAcceptanceDefault with
      event := { exampleAcceptanceDefault.event with thing := "andere Sache" } } }),
  sample "derived-acceptance-default" "Annahmeverzug folgt aus dem gehörigen Angebot bei t=25 für die konkrete Übergabepflicht."
    (riskRules (riskWithTender exampleTender)),
  sample "derived-acceptance-default-other-performance" "Das Annahmeverzugsereignis betrifft eine andere Leistung aus demselben Kauf."
    (riskRules (riskWithTender { exampleTender with key := { exampleTender.key with item := "Andere Leistung im selben Kauf" } })),
  sample "derived-acceptance-default-ability-open" "Angebot t=25 und Auslieferung t=27 sind belegt. Leistungsfähigkeit t=25 ist offen."
    (riskRules (riskWithTender { exampleTender with ability := none })),
  sample "derived-acceptance-default-reviewed-earlier" "Die Eintrittsakte t=25 ist bereits t=26 beurteilt. Der Kauf wird später bewertet."
    (riskRules (riskWithTender { exampleTender with asOf := 26 })),
  sample "derived-acceptance-default-reviewed-later" "Die zugeordnete Eintrittsakte wird erst nach dem betrachteten Bewertungsstand beurteilt."
    (riskRules (riskWithTender { exampleTender with asOf := exampleSale.asOf + 1 })),
  sample "consumer-own-carrier" "Der Verbraucher hat den vorher vom Verkäufer nicht benannten Spediteur selbst beauftragt."
    (riskRules { exampleRisk with setting := .consumerGoodsSale }),
  sample "consumer-carrier-appointed-by-seller" "Bei diesem Verbrauchsgüterkauf beauftragt der Verkäufer die Beförderungsperson."
    (riskRules { exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with appointedByBuyer := .no } }),
  sample "consumer-carrier-named-by-seller" "Der Verbraucher beauftragt eine vom Verkäufer zuvor benannte Beförderungsperson."
    (riskRules { exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with previouslyNamedBySeller := .yes } }),
  sample "consumer-carrier-naming-open" "Die Bestellung durch den Verbraucher steht fest. Eine vorherige Verkäuferbenennung bleibt ungeklärt."
    (riskRules { exampleRisk with setting := .consumerGoodsSale, dispatch := only { exampleDispatch with previouslyNamedBySeller := .unknown } }),
  sample "dispatch-to-same-place" "Auslieferung an eine Beförderungsperson, deren Bestimmungsort mit dem Erfüllungsort identisch ist."
    (riskRules { exampleRisk with dispatch := only { exampleDispatch with destination := exampleDispatch.placeOfPerformance } }),
  sample "earlier-transfer-open" "Die Übergabe ist belegt. Ein früherer Gefahrübergang durch Versendung bleibt offen."
    (riskRules { exampleRisk with dispatch := {} }),
  sample "dated-later-handover-open" "Die Akte enthält eine zeitlich spätere mögliche Übergabe. Sie lässt den belegten früheren Gefahrübergang durch Versendung bestehen."
    (riskRules { exampleRisk with handover := only { exampleHandover with legallyTransfersPossessionToBuyer := .unknown } }),
  sample "dated-earlier-handover-open" "Eine konkret früher als die Versendung datierte mögliche Übergabe lässt den exakten ersten Gefahrübergang offen."
    (riskRules { exampleRisk with handover := only { exampleHandover with
      event := event "mögliche Übergabe" 24, legallyTransfersPossessionToBuyer := .unknown } }),
  sample "shipping-instruction-deviation" "Trotz bereits eingetretenen Gefahrübergangs ist eine eigenständige Abweichung von der besonderen Versendungsanweisung belegt."
    (riskRules exampleRisk ++ instructionRules exampleRisk exampleShippingInstruction),
  sample "shipping-instruction-urgent" "Die Abweichung beruhte auf einem dringenden Grund."
    (instructionRules exampleRisk { exampleShippingInstruction with urgentReason := .yes }),
  sample "shipping-instruction-loss-open" "Der Zusammenhang zwischen besonderer Versendungsanweisung und Schaden wird noch geprüft."
    (instructionRules exampleRisk { exampleShippingInstruction with causallyResultingLoss := .unknown }),
  sample "consumer-instruction-exclusion" "Der spezielle Haftungstatbestand bei Abweichung von der Versendungsanweisung ist im Verbrauchsgüterkauf ausgeschlossen."
    (instructionRules { exampleRisk with setting := .consumerGoodsSale } exampleShippingInstruction),
  sample "handover-cost" "Kosten der Übergabe der bezeichneten Kaufsache." (costRules exampleCost),
  sample "taking-cost" "Kosten der Abnahme der bezeichneten Kaufsache." (costRules { exampleCost with kind := .taking }),
  sample "shipping-cost" "Kosten der Versendung an einen anderen Ort als den Erfüllungsort."
    (costRules { exampleCost with kind := .shipping "Erfüllungsort A" "anderer Ort B" }),
  sample "shipping-at-place" "Kosten einer Beförderung ohne anderen Bestimmungsort."
    (costRules { exampleCost with kind := .shipping "Erfüllungsort A" "Erfüllungsort A" }),
  sample "land-entry-cost" "Grundbuchkosten zum bezeichneten Grundstückskauf." (costRules exampleLandCost),
  sample "land-entry-cost-other-object" "Der in der Akte bezeichnete Gegenstand ist kein Grundstück."
    (costRules { exampleLandCost with sale := { exampleLandCost.sale with asLand := .no } })]

def package : Package := ⟨"purchase-risk-and-costs", "Gefahrübergang, Versendungsanweisung und Kosten beim Kauf (§§ 446–448 BGB)", cases⟩

end GermanLegalLean.BGB.PurchaseRiskAndCosts
