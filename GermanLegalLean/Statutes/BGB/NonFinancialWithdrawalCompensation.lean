import GermanLegalLean.Statutes.BGB.WithdrawalCompensationBasis
import GermanLegalLean.Statutes.BGB.ElectronicWithdrawal

namespace GermanLegalLean.BGB.NonFinancialWithdrawalCompensation

open WithdrawalCompensationBasis (Identifiers PreciseCents Portion ActualPortion ConsumerMessage linkedEventDates highPriceConsistent)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open WorkContracts (fact gap)

abbrev lossSource := "bgb.357a.1.value-loss-of-goods"
abbrev beyondInspectionSource := "bgb.357a.1.1.handling-beyond-necessary-inspection-causes-loss"
abbrev goodsAdviceSource := "bgb.357a.1.2.required-article-246a-withdrawal-information"
abbrev suppliedSource := "bgb.357a.2.1.compensation-for-eligible-service-or-utility"
abbrev requestSource := "bgb.357a.2.1.1.explicit-request-to-start-before-the-deadline"
abbrev outsideMediumSource := "bgb.357a.2.1.2.durable-request-for-off-premises-contract"
abbrev serviceAdviceSource := "bgb.357a.2.1.3.article-246a-withdrawal-and-compensation-information"
abbrev agreedSource := "bgb.357a.2.2.agreed-total-price-valuation"
abbrev marketSource := "bgb.357a.2.3.market-value-if-total-price-disproportionate"
abbrev digitalSource := "bgb.357a.3.no-compensation-for-nonphysical-digital-content"

inductive Route where
  | direct (financialKind : ConsumerContractScope.FinanceKind) (pinnedRuleApplies : Evidence)
  | section357bParagraph2Sentence2 (applies : Evidence)
  | unexaminedCorrespondence (legalBasis : String)
  deriving Repr

structure Case where
  context : WithdrawalCompensationBasis.Context
  route : Route
  deriving Repr

def Case.scope (c : Case) (source : String) : Guard := .all [
  (c.context.exerciseOfRight source).1,
  match c.route with
  | .direct finance applies =>
    let sale := c.context.distribution
    .all [.any [sale.distance,sale.offPremises],.deny finance.guard,
      fact source "Gepinnte Wertersatzregel ist für den konkreten Vertrag und seine Rechtslage anwendbar" applies]
  | .section357bParagraph2Sentence2 applies =>
    fact source "Die Verweisung nach § 357b Abs. 2 Satz 2 BGB ist für diesen Fall festgestellt" applies
  | .unexaminedCorrespondence citation => gap source ("Der Umfang der besonderen Verweisung bleibt zu prüfen: " ++ citation)]

structure Instruction where
  contract : Identifiers
  document : String
  delivered : Occurrence
  assignmentAndLegallyRequiredTimeliness : Evidence := .unknown
  withdrawalRequiredByArticle246a : Evidence := .unknown
  compensationRequiredByArticle246a : Evidence := .unknown
  timelyBeforeDeclarationAtSharedTick : Evidence := .unknown
  deriving Repr

def Instruction.bound (i : Instruction) (c : Case) (source : String) : Guard :=
  let declaration := c.context.withdrawal.originalDeclaration
  let ordered := if i.delivered.name == declaration.name && i.delivered.established == .yes && declaration.established == .yes then
      fact source "Die vorgeschriebene frühere Unterrichtung und die Vertragserklärung sind unter derselben Ereigniskennung bezeichnet" .disputed
    else if i.delivered.atTime == declaration.atTime then
      fact source "Bei gleicher Zeitmarke wurde die Unterrichtung vor Abgabe der Verbrauchererklärung bereitgestellt"
        i.timelyBeforeDeclarationAtSharedTick
    else if declaration.atTime < i.delivered.atTime && i.assignmentAndLegallyRequiredTimeliness == .yes then
      fact source "Die als rechtzeitig bezeichnete Unterrichtung wurde erst nach der ursprünglichen Vertragserklärung bereitgestellt" .disputed
    else .check "Unterrichtung nach Art. 246a § 4 Abs. 1 erfolgte vor der Vertragserklärung" (i.delivered.atTime < declaration.atTime)
  .all [
  .check "Dokument und tatsächlich unterrichteter Verbraucher gehören zu genau diesem Vertrag"
    (i.contract == c.context.ref && !i.document.isEmpty && !i.delivered.name.isEmpty),
  i.delivered.observed c.context.withdrawal.asOf "Belegte Unterrichtung des bezeichneten Verbrauchers" [source],
  c.context.coherentEvent i.delivered source,ordered,
  fact source "Die Unterrichtung ist für diese Wertersatzprüfung rechtlich zugeordnet und rechtzeitig"
    i.assignmentAndLegallyRequiredTimeliness]

def Instruction.withdrawalAdvice (i : Instruction) (c : Case) (source : String) : Guard := .all [
  i.bound c source,
  fact source "Unterrichtung erfüllt Art. 246a § 1 Abs. 2 Satz 1 Nr. 1 EGBGB für diesen Vertrag" i.withdrawalRequiredByArticle246a]

def Instruction.serviceAdvice (i : Instruction) (c : Case) : Guard := .all [
  i.withdrawalAdvice c serviceAdviceSource,
  fact serviceAdviceSource "Unterrichtung erfüllt außerdem die Wertersatzangaben nach Art. 246a § 1 Abs. 2 Satz 1 Nr. 3 EGBGB"
    i.compensationRequiredByArticle246a]

structure GoodsLoss where
  contract : Identifiers
  item : String
  received : Occurrence
  handling : Occurrence
  handlingOfThisItemByConsumer : Evidence := .unknown
  handlingExceededNecessaryInspection : Evidence := .unknown
  marketValueLostBecauseOfThisHandling : Evidence := .unknown
  instruction : Instruction
  baselineCents : Datum Nat := .unknown
  valueAfterHandlingCents : Datum Nat := .unknown
  bothAmountsIsolateThisLoss : Evidence := .unknown
  deriving Repr

def GoodsLoss.lossEvidenceConsistent (p : GoodsLoss) : Guard :=
  match p.baselineCents.value?,p.valueAfterHandlingCents.value? with
  | some initial,some after =>
    if p.bothAmountsIsolateThisLoss == .yes && p.marketValueLostBecauseOfThisHandling == .yes && initial ≤ after then
      fact lossSource "Die isoliert vergleichbaren Wertangaben widersprechen dem behaupteten kausalen Wertverlust" .disputed
    else .top
  | _,_ => .top

def GoodsLoss.excessHandling (p : GoodsLoss) (c : Case) : Guard :=
  let atTime := c.context.withdrawal.asOf
  .all [
    .check "Empfang und Umgang betreffen genau diese Ware aus dem wirksam widerrufenen Vertrag"
      (p.contract == c.context.ref && !p.item.isEmpty && !p.received.name.isEmpty && !p.handling.name.isEmpty),
    p.received.observed atTime "Tatsächlicher Empfang der behandelten Ware" [beyondInspectionSource],
    p.handling.observed atTime "Konkret betrachteter Umgang mit dieser Ware" [beyondInspectionSource],
    c.context.coherentEvent p.received beyondInspectionSource,c.context.coherentEvent p.handling beyondInspectionSource,
    if p.received.name == p.handling.name && p.received.atTime != p.handling.atTime then
      fact beyondInspectionSource "Gleiche Ereigniskennung von Empfang und Umgang wird mit verschiedenen Zeiten belegt" .disputed
    else .check "Die Ware wurde frühestens nach dem zugeordneten Empfang gehandhabt" (p.received.atTime ≤ p.handling.atTime),
    fact beyondInspectionSource "Der Verbraucher ist dem konkreten Umgang mit derselben Ware zugeordnet" p.handlingOfThisItemByConsumer,
    fact beyondInspectionSource "Der Umgang war für Prüfung von Beschaffenheit, Eigenschaften und Funktionsweise nicht notwendig"
      p.handlingExceededNecessaryInspection,
    fact beyondInspectionSource "Genau der bezeichnete Umgang verursachte einen festgestellten Wertverlust"
      p.marketValueLostBecauseOfThisHandling,
    p.lossEvidenceConsistent]

def GoodsLoss.owed (p : GoodsLoss) (c : Case) : Guard := .all [
  c.scope lossSource,p.excessHandling c,p.instruction.withdrawalAdvice c goodsAdviceSource,
  linkedEventDates p.instruction.delivered p.received c.context.withdrawal.asOf goodsAdviceSource,
  linkedEventDates p.instruction.delivered p.handling c.context.withdrawal.asOf goodsAdviceSource]

def GoodsLoss.amount (p : GoodsLoss) (c : Case) : Guard × Option PreciseCents :=
  let justified := Guard.all [p.owed c,
    fact lossSource "Die Vergleichswerte grenzen den konkret verursachten Wertverlust ab" p.bothAmountsIsolateThisLoss,
    p.baselineCents.checked "Vergleichswert vor dem festgestellten Umgang in Cent" [lossSource] (fun _ => .top),
    p.valueAfterHandlingCents.checked "Vergleichswert nach dem festgestellten Umgang in Cent" [lossSource] (fun _ => .top)]
  (justified,if !justified.established then none else do
    let baseline ← p.baselineCents.value?
    let remaining ← p.valueAfterHandlingCents.value?
    return PreciseCents.ofNat (baseline - remaining))

inductive Utility where
  | water | gas | electricity
  deriving Repr

inductive SupplyType where
  | service (contractRequiresPaymentOfPrice : Evidence)
  | publicUtility (kind : Utility) (offeredInDeterminedQuantity : Evidence) (limitedVolume : Evidence)
  | districtHeating
  | other | unknown | disputed
  deriving Repr

def SupplyType.qualifies : SupplyType → Guard
  | .service price => fact suppliedSource "Vertrag über diese Dienstleistung sieht Zahlung eines Preises vor" price
  | .publicUtility resource quantity volume =>
    let name := match resource with | .water => "Wasser" | .gas => "Gas" | .electricity => "Strom"
    .any [.deny (fact suppliedSource (name ++ " wird in bestimmter Menge angeboten") quantity),
      .deny (fact suppliedSource (name ++ " wird in begrenztem Volumen angeboten") volume)]
  | .districtHeating => fact suppliedSource "Vertrag über die Lieferung von Fernwärme" .yes
  | .other => .bottom
  | .unknown => gap suppliedSource "Einschlägige entgeltliche Dienstleistung oder Versorgungsleistung"
  | .disputed => fact suppliedSource "Einordnung als einschlägige Versorgungs- oder Dienstleistung ist streitig" .disputed

structure RenderedService where
  delivery : ActualPortion
  kind : SupplyType
  request : ConsumerMessage
  instruction : Instruction
  transmittedOnThisMedium : Evidence := .unknown
  deriving Repr

def RenderedService.earlyRequest (w : RenderedService) (c : Case) : Guard := .all [
  w.request.bound c.context w.delivery.subject requestSource
    "Verbraucher hat ausdrücklich verlangt, mit genau dieser Leistung vor Ablauf der Widerrufsfrist zu beginnen",
  w.request.before w.delivery.started requestSource]

def RenderedService.outsideDurableRequest (w : RenderedService) (c : Case) : Guard := .all [
  c.context.distribution.offPremises,w.earlyRequest c,
  ElectronicWithdrawal.durableMedium outsideMediumSource w.request.medium,
  fact outsideMediumSource "Genau dieses ausdrückliche Verlangen wurde dem Unternehmer auf diesem Datenträger übermittelt"
    w.transmittedOnThisMedium]

def RenderedService.owed (w : RenderedService) (c : Case) : Guard := .all [
  c.scope suppliedSource,w.kind.qualifies,w.delivery.upToWithdrawal c.context suppliedSource,w.earlyRequest c,
  .any [.deny c.context.distribution.offPremises,w.outsideDurableRequest c],
  w.instruction.serviceAdvice c,
  linkedEventDates w.instruction.delivered w.request.declared c.context.withdrawal.asOf serviceAdviceSource,
  linkedEventDates w.instruction.delivered w.delivery.started c.context.withdrawal.asOf serviceAdviceSource,
  linkedEventDates w.instruction.delivered w.delivery.lastRendered c.context.withdrawal.asOf serviceAdviceSource]

structure Appraisal where
  share : Portion
  agreedTotalCents : Datum Nat := .unknown
  totalIsDisproportionatelyHigh : Evidence := .unknown
  marketValueForThisPart : Datum Nat := .unknown
  establishedMarketValueConcernsExactlyTheRenderedPerformance : Evidence := .unknown
  deriving Repr

def Appraisal.agreed (a : Appraisal) (w : RenderedService) (c : Case) : Guard × Option PreciseCents :=
  let (proportion,amount) := a.share.amount c.context w.delivery.subject agreedSource a.agreedTotalCents
  let g := Guard.all [w.owed c,
    .deny (fact marketSource "Der vereinbarte Gesamtpreis ist im konkreten Vertrag unverhältnismäßig hoch"
      a.totalIsDisproportionatelyHigh),proportion]
  (g,if g.established then amount else none)

def Appraisal.market (a : Appraisal) (w : RenderedService) (c : Case) : Guard × Option PreciseCents :=
  let g := Guard.all [w.owed c,
    highPriceConsistent a.agreedTotalCents a.totalIsDisproportionatelyHigh marketSource,
    fact marketSource "Der vereinbarte Gesamtpreis ist im konkreten Vertrag unverhältnismäßig hoch"
      a.totalIsDisproportionatelyHigh,
    .check "Marktwert gehört zum selben Vertrag und der konkret bezogenen Leistung"
      (a.share.contract == c.context.ref && a.share.subject == w.delivery.subject),
    fact marketSource "Marktwert ist für den bis zum Widerruf tatsächlich erbrachten Anteil zugeordnet"
      a.establishedMarketValueConcernsExactlyTheRenderedPerformance,
    a.marketValueForThisPart.checked "Festgestellter Marktwert des erbrachten Anteils in Cent" [marketSource]
      (fun _ => .top)]
  (g,if g.established then a.marketValueForThisPart.value?.map PreciseCents.ofNat else none)

structure NonphysicalContent where
  contract : Identifiers
  subject : String
  provisionOfDigitalContentWithoutPhysicalMedium : Evidence := .unknown
  deriving Repr

def NonphysicalContent.noCompensation (d : NonphysicalContent) (c : Case) : Guard := .all [
  c.scope digitalSource,
  .check "Nichtkörperlicher Inhalt ist dem wirksam widerrufenen Vertrag und einem Gegenstand zugeordnet"
    (d.contract == c.context.ref && !d.subject.isEmpty),
  fact digitalSource "Widerrufener Vertrag betrifft Bereitstellung von nicht körperlich gelieferten digitalen Inhalten"
    d.provisionOfDigitalContentWithoutPhysicalMedium,
  match c.route with
  | .direct .. => .top
  | .section357bParagraph2Sentence2 _ => .bottom
  | .unexaminedCorrespondence _ => gap digitalSource "Erstreckung der besonderen Verweisung auf § 357a Abs. 3 bleibt zu prüfen"]

end GermanLegalLean.BGB.NonFinancialWithdrawalCompensation
