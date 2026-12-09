import GermanLegalLean.Statutes.BGB.ConsumerPurchasePresumptions
import GermanLegalLean.Statutes.BGB.PurchaseSupplierRecourse

namespace GermanLegalLean.BGB.ConsumerSupplierRecourse

open PurchaseSupplierRecourse (SupplyLink RetailExpense RecourseDeadline)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence sameSale)
open ConsumerPurchasePresumptions (RiskDate OrdinaryFacts DigitalFacts)
open PurchaseCureAndDeadlines (Matter)
open PerformanceBreach (Occurrence)

abbrev presumptionSource := "bgb.478.1.1.consumer-risk-transfer-anchors-supplier-presumption"
abbrev clauseSource := "bgb.478.2.1.no-reliance-on-adverse-pre-notice-agreement"
abbrev damagesSource := "bgb.478.2.2.damages-exclusion-reserved"
abbrev avoidanceSource := "bgb.478.2.3.circumventing-arrangements-covered"
abbrev chainSource := "bgb.478.3.1.corresponding-application-through-supply-chain"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"consumer-supplier-recourse-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

structure CaseLink where
  chain : String
  supplyContract : String
  endContract : String
  defect : Matter
  deriving BEq, Repr

def CaseLink.from (f : SupplyLink) : CaseLink :=
  ⟨f.chain, f.upstream.sale.id, f.endpoint.contract, Matter.from f.downstream⟩

def CaseLink.scope (m : CaseLink) (f : SupplyLink) : Guard :=
  .check "Beleg umfasst dieselbe Lieferstufe, denselben Verbrauchsgüterkauf als Endvertrag und denselben konkreten zeitbezogenen Mangel"
    (m == CaseLink.from f)

structure ChainContext where
  link : SupplyLink
  consumerSubject : ConsumerPurchasePresumptions.Subject
  legallySameIssueAcrossChain : Evidence := .unknown
  deriving Repr

def ChainContext.scope (f : ChainContext) (src : String) : Guard :=
  let upstream := f.link.upstream.sale
  let downstream := f.link.downstream.statutory.sale
  let consumer := f.consumerSubject.context.sale
  let endpoint := f.link.endpoint
  .all [f.link.upstream.current src, f.link.downstream.idGuard src, f.consumerSubject.context.supplementary,
    (PurchaseSupplierRecourse.consumerGoodsRecourseInterfaceRule endpoint).guard,
    .check "Lieferant, Weiterverkauf, Verbrauchsgüter-Endvertrag und Bewertungszeit sind einzeln zugeordnet"
      (!f.link.chain.isEmpty && f.link.chain == endpoint.chain && upstream.id != downstream.id &&
        upstream.buyer == downstream.seller && upstream.thing == downstream.thing && downstream.thing == consumer.thing &&
        consumer.id == endpoint.contract && consumer.thing == endpoint.thing && consumer.conclusion.atTime == endpoint.finalTransaction.atTime &&
        upstream.asOf == downstream.asOf && consumer.asOf == endpoint.assessment && consumer.asOf == upstream.asOf),
    .check "Die Endverbraucherbeobachtung betrifft die bezeichnete Abweichung derselben Ware"
      (f.consumerSubject.issue == f.link.downstream.defect),
    .fact "Endverbraucherkauf und Lieferantenstrecke sind im konkret geprüften Ausschnitt derselben Lieferkette zugeordnet"
      f.link.exactLinkInChain [src],
    .fact "Ursache beziehungsweise Abweichung betrifft die konkrete Ware und denselben Mangel in diesen Kettengliedern"
      f.legallySameIssueAcrossChain [src],
    match f.link.tier with
    | .immediateSeller => .check "Die geprüfte unmittelbare Stufe ist der Weiterverkauf an gerade diesen Verbraucher"
        (sameSale downstream consumer)
    | .furtherLink _ => .all [
        .check "Beim Rückgriff auf weiterer Stufe sind der nachgelagerte Kauf und der Endverbraucherkauf verschieden"
          (downstream.id != consumer.id), f.link.forFurtherLink src]]

inductive RecourseTrigger where
  | expenses (expense : RetailExpense)
  | waiver (actual : RecourseDeadline)
  | unknown | disputed
  deriving Repr

def RecourseTrigger.scope (t : RecourseTrigger) (f : ChainContext) : Guard :=
  let src := presumptionSource
  .all [.fact "Der Fall des § 445a betrifft eine neu hergestellte und weiterverkaufte Ware"
    f.link.newlyManufacturedWhenResold [src], match t with
  | .expenses expense => expense.scope f.link
  | .waiver actual => .all [
      (CaseLink.from actual.supply).scope f.link,
      .check "Rücknahme oder Minderung aus § 445a Abs. 2 betrifft dieselben Parteien, Bewertungen und die genau geprüfte Stufe"
        (sameSale actual.supply.upstream.sale f.link.upstream.sale &&
          sameSale actual.supply.downstream.statutory.sale f.link.downstream.statutory.sale),
      .any [actual.backForDefect, actual.buyerReduced]]
  | .unknown => .fact "Fallgruppe nach § 445a Absatz 1 oder 2 für den konkret bezeichneten Rückgriff" .unknown [src]
  | .disputed => .fact "Fallgruppe im konkret geprüften Rückgriff ist streitig" .disputed [src]]

def consumerRiskAnchorRule (f : ChainContext) (trigger : RecourseTrigger) (risk : RiskDate) : Branch String :=
  let src := presumptionSource
  branch "consumer-risk-transfer-is-anchor-for-corresponding-presumption" [src] f.link.subject
    "Für die entsprechend anwendbare Beweislastumkehr im konkret geprüften Rückgriff beginnt der Zeitraum mit dem Gefahrübergang auf den Endverbraucher."
    (.all [f.scope src, f.consumerSubject.scope src, trigger.scope f, risk.scope f.consumerSubject src]) (some risk.occurred.occurrence.atTime)

structure UpstreamRiskSubject where
  caseLink : CaseLink
  purchaserAtThisSupplyStep : String
  relevantRiskEvent : DatedOccurrence
  actualRiskTransferForThatPurchase : Evidence := .unknown
  deriving Repr

def UpstreamRiskSubject.scope (m : UpstreamRiskSubject) (f : ChainContext) : Guard :=
  let src := presumptionSource
  let upstream := f.link.upstream.sale
  .all [m.caseLink.scope f.link,
    .check "Vermutungsgegenstand im Rückgriff betrifft die Ware bei Gefahrübergang auf den Käufer dieser Lieferstufe"
      (m.purchaserAtThisSupplyStep == upstream.buyer && upstream.conclusion.atTime ≤ m.relevantRiskEvent.occurrence.atTime),
    m.relevantRiskEvent.scope upstream.asOf "Gefahrübergang im konkreten Lieferantenkauf als Bezug des vermuteten Mangels" src,
    .fact "Gefahrübergang auf dieser Lieferstufe ist auf den maßgeblichen Lieferkauf rechtlich zugeordnet"
      m.actualRiskTransferForThatPurchase [src]]

structure OrdinaryRecoursePresumption where
  context : ChainContext
  trigger : RecourseTrigger
  endpointFacts : OrdinaryFacts
  supplierRiskSubject : UpstreamRiskSubject
  contraryForSupplierRisk : Evidence := .unknown
  deriving Repr

def OrdinaryRecoursePresumption.scope (f : OrdinaryRecoursePresumption) : Guard :=
  let src := presumptionSource
  .all [f.context.scope src, f.context.consumerSubject.scope src, f.trigger.scope f.context, f.supplierRiskSubject.scope f.context,
    .check "Anknüpfungsdaten der § 477-Prüfung gehören zum Endverbraucherkauf und zur identischen Mangelbeobachtung"
      (sameSale f.endpointFacts.subject.context.sale f.context.consumerSubject.context.sale &&
        f.endpointFacts.subject.issue == f.context.consumerSubject.issue),
    f.endpointFacts.presumption]

def ordinarySupplierPresumptionRule (f : OrdinaryRecoursePresumption) : Branch String :=
  branch "consumer-observation-supports-supplier-risk-presumption" [presumptionSource] f.context.link.subject
    "Die entsprechend geprüfte Vermutung stützt im konkret zugeordneten Rückgriff den Mangel beim Gefahrübergang in der Lieferantenbeziehung."
    f.scope (some f.supplierRiskSubject.relevantRiskEvent.occurrence.atTime)

def ordinarySupplierPresumptionAfterCounterevidenceRule (f : OrdinaryRecoursePresumption) (maintained : Bool) : Branch String :=
  let src := presumptionSource
  let rebutted := Guard.fact "Der zulässige Gegenbeweis widerlegt den genau vermuteten Mangel beim Gefahrübergang auf dieser Lieferstufe"
    f.contraryForSupplierRisk [src]
  branch (if maintained then "recourse-risk-presumption-maintained" else "recourse-risk-presumption-rebutted") [src] f.context.link.subject
    (if maintained then "Die Vermutung der Mangelhaftigkeit zum konkret geprüften Gefahrübergang trägt bei der festgestellten Gegenbeweislage weiterhin."
     else "Der im Rückgriff gerade für den maßgeblichen Gefahrübergang geführte Gegenbeweis entkräftet die Vermutung.")
    (.all [f.scope, if maintained then .deny rebutted else rebutted])

structure DigitalRecoursePresumption where
  context : ChainContext
  trigger : RecourseTrigger
  endpointFacts : DigitalFacts
  componentInSupplyChain : String
  recourseAssessmentTime : Tick
  legalLinkForPastSupplyPeriod : Evidence := .unknown
  determiningCounterproofForThatPeriod : Evidence := .unknown
  deriving Repr

def DigitalRecoursePresumption.scope (f : DigitalRecoursePresumption) : Guard :=
  let src := presumptionSource
  .all [f.context.scope src, f.context.consumerSubject.scope src, f.trigger.scope f.context,
    .check "Prüfung erfasst dieselben Endverbraucher- und Produktdaten einschließlich des konkreten digitalen Elements"
      (sameSale f.endpointFacts.subject.context.sale f.context.consumerSubject.context.sale &&
        f.endpointFacts.subject.issue == f.context.consumerSubject.issue &&
        f.componentInSupplyChain == f.endpointFacts.supply.component),
    .fact "Gerade diese digitale Funktion und ihre maßgebliche bisherige Bereitstellungsdauer sind der geprüften Lieferantenbeziehung rechtlich zugeordnet"
      f.legalLinkForPastSupplyPeriod [src],
    .any [f.endpointFacts.duringSupply, f.endpointFacts.withinTwoYears],
    match f.endpointFacts.presumedHistory with
    | some history => history.includes f.recourseAssessmentTime
    | none => .fact "Konkret durch die Vermutung erfasste bisherige Dauer der Bereitstellung" .unknown [src]]

def digitalSupplierPresumptionRule (f : DigitalRecoursePresumption) : Branch String :=
  let src := presumptionSource
  branch "digital-supplier-presumption-about-past-provision" [src] f.context.link.subject
    "Die entsprechende gesetzliche Vermutung erfasst den konkret zugeordneten früheren Bereitstellungszeitraum des geprüften digitalen Elements im Rückgriff."
    f.scope (some f.recourseAssessmentTime)

def digitalSupplierPresumptionMaintainedRule (f : DigitalRecoursePresumption) : Branch String :=
  let src := presumptionSource
  branch "digital-recourse-presumption-maintained-after-counterevidence-review" [src] f.context.link.subject
    "Der geprüfte Gegenbeweisstand trägt die Vermutung für den konkret untersuchten früheren Zeitraum der digitalen Bereitstellung im Rückgriff."
    (.all [f.scope, .deny (.fact "Maßgeblicher Gegenbeweis für den gerade im Rückgriff geprüften Teil der Bereitstellungsdauer"
      f.determiningCounterproofForThatPeriod [src])]) (some f.recourseAssessmentTime)

inductive ProtectedProvision where
  | para1 | sellerObligations433 | conformity434 | legalDefects435 | defectRights437
  | subsequentPerformance439 | deadlineExceptions440 | reduction441 | knowledge442 | guarantees443
  | expenses445aPara1 | deadlines445aPara2 | limitation445b | digitalConformity475b | ongoingSupply475c
  | other
  deriving BEq, Repr

def ProtectedProvision.label : ProtectedProvision → String
  | .para1 => "§ 478 Abs. 1" | .sellerObligations433 => "§ 433" | .conformity434 => "§ 434" | .legalDefects435 => "§ 435"
  | .defectRights437 => "§ 437" | .subsequentPerformance439 => "§ 439" | .deadlineExceptions440 => "§ 440"
  | .reduction441 => "§ 441" | .knowledge442 => "§ 442" | .guarantees443 => "§ 443" | .expenses445aPara1 => "§ 445a Abs. 1"
  | .deadlines445aPara2 => "§ 445a Abs. 2" | .limitation445b => "§ 445b" | .digitalConformity475b => "§ 475b"
  | .ongoingSupply475c => "§ 475c" | .other => "andere Vorschrift"

inductive DepartureKind where
  | direct | circumvention
  deriving BEq, Repr

inductive SupplierNoticeHistory where
  | noEarlierNotice (verifiedThrough : Tick) (recordComplete : Evidence)
  | firstNotice (matter : CaseLink) (addressedToSupplier : String) (receipt : DatedOccurrence) (legalNotice : Evidence)
  | unknown | disputed
  deriving Repr

structure AdverseAgreement where
  scopeLink : CaseLink
  id : String
  supplier : String
  traderInRecourse : String
  made : DatedOccurrence
  actualConclusionOfAgreement : Evidence := .unknown
  protectedProvision : ProtectedProvision
  kind : DepartureKind
  disadvantageInThisScope : Evidence := .unknown
  equivalentCompensation : Evidence := .unknown
  concernsDamagesLimitOnly : Evidence := .unknown
  traderInRecourseIsEntrepreneur : Evidence := .unknown
  notice : SupplierNoticeHistory := .unknown
  deriving Repr

def AdverseAgreement.beforeNotice (a : AdverseAgreement) (f : ChainContext) : Guard :=
  let src := clauseSource
  let time := a.made.occurrence.atTime
  match a.notice with
  | .noEarlierNotice through closed => .all [
      .check "Gesondert bestätigter Beleg über fehlende frühere Mangelmitteilung reicht bis zur konkret geprüften Vereinbarung"
        (time ≤ through && through ≤ f.link.upstream.sale.asOf),
      .fact "Akte bestätigt das Fehlen einer früheren rechtlich erheblichen Mitteilung an gerade diesen Lieferanten" closed [src]]
  | .firstNotice matter supplier receipt qualified => .all [matter.scope f.link,
      .check "Erste bestätigte Mitteilung geht genau diesem Lieferanten zu" (supplier == f.link.upstream.sale.seller),
      receipt.scope f.link.upstream.sale.asOf "Rechtlich einschlägiger Empfang der Mitteilung des konkreten Mangels beim Lieferanten" src,
      .fact "Mitteilung betrifft denselben Mangel und ist für die konkrete Lieferantenakte rechtlich ausreichend" qualified [src],
      if time == receipt.occurrence.atTime then .fact "Reihenfolge der Abrede und der Mangelmitteilung bei gleicher Zeitmarke" .unknown [src]
      else .check "Abrede wurde vor der konkreten Mitteilung des Mangels an den Lieferanten getroffen"
        (time < receipt.occurrence.atTime)]
  | .unknown => .fact "Maßgebliche Mangelmitteilung an diesen Lieferanten oder eindeutiger negativer Zeitbeleg" .unknown [src]
  | .disputed => .fact "Zeit der Mangelmitteilung an diesen Lieferanten ist streitig" .disputed [src]

def AdverseAgreement.scope (a : AdverseAgreement) (f : ChainContext) : Guard :=
  let src := clauseSource
  .all [f.scope src, a.scopeLink.scope f.link,
    .check "Abrede ist genau zwischen dem Rückgriffsgläubiger und dem konkret betroffenen Lieferanten vereinbart"
      (!a.id.isEmpty && a.supplier == f.link.upstream.sale.seller && a.traderInRecourse == f.link.upstream.sale.buyer),
    a.made.scope f.link.upstream.sale.asOf "Rechtlich zugeordnete Festlegung dieser konkreten Klausel" src,
    .fact "Rechtlich getroffen wurde die Abrede im konkret geprüften Umfang" a.actualConclusionOfAgreement [src],
    .fact "Der benachteiligte Rückgriffsgläubiger ist rechtlich Unternehmer" a.traderInRecourseIsEntrepreneur [src],
    .check "Abweichung betrifft eine von § 478 Abs. 2 Satz 1 bezeichnete Vorschrift" (a.protectedProvision != .other),
    .fact "Die Abrede beeinträchtigt den Unternehmer im genau geprüften Umfang gegenüber der zugeordneten Vorschrift"
      a.disadvantageInThisScope [src], a.beforeNotice f]

def AdverseAgreement.barred (a : AdverseAgreement) (f : ChainContext) : Guard := .all [
  a.scope f,
  .deny (.fact "Rückgriffsgläubiger erhält einen gleichwertigen Ausgleich für genau die bezeichnete Abweichung"
    a.equivalentCompensation [clauseSource]),
  .deny (.fact "Gegenstand ist ausschließlich ein Schadensersatzausschluss oder eine solche Beschränkung"
    a.concernsDamagesLimitOnly [damagesSource])]

def clauseCannotBeReliedOnRule (f : ChainContext) (a : AdverseAgreement) : Branch String :=
  let src := clauseSource
  branch "supplier-cannot-rely-on-adverse-agreement" [src] (f.link.subject ++ ", Abrede " ++ a.id)
    s!"Der Lieferant kann sich auf die konkret benachteiligende Abrede im Bereich {a.protectedProvision.label} gemäß § 478 Abs. 2 Satz 1 nicht berufen."
    (a.barred f)

def damagesExceptionRule (f : ChainContext) (a : AdverseAgreement) : Branch String :=
  let src := damagesSource
  branch "adverse-agreement-limiting-damages-is-excepted-from-sentence-one" [src] (f.link.subject ++ ", Abrede " ++ a.id)
    "Dieser konkrete Ausschluss oder diese Beschränkung des Schadensersatzes fällt unter die Ausnahme des § 478 Abs. 2 Satz 2. Die Kontrolle nach § 307 wird gesondert beurteilt."
    (.all [a.scope f,
      .fact "Betroffen ist der Schadensersatzanspruch im geprüften Umfang" a.concernsDamagesLimitOnly [src]])

def circumventionBarRule (f : ChainContext) (a : AdverseAgreement) : Branch String :=
  let src := avoidanceSource
  branch "circumvention-is-covered-by-supplier-recourse-protection" [src] (f.link.subject ++ ", Abrede " ++ a.id)
    "Die konkrete rechtlich eingeordnete Umgehung unterfällt in genau diesem Umfang der Sperre nach § 478 Abs. 2."
    (.all [a.barred f,
      .fact "Die Abrede ist als rechtlich wirksame Umgehung im konkret geprüften Bereich eingeordnet"
        (if a.kind == .circumvention then .yes else .no) [src]])

def furtherConsumerRecourseRule (f : ChainContext) (t : RecourseTrigger) (a : AdverseAgreement) : Branch String :=
  let src := chainSource
  branch "consumer-recourse-protections-apply-to-the-specified-further-link" [src] f.link.subject
    "Die konkret einschlägige Beweislast- oder Klauselregelung gilt entsprechend auch auf dieser weiteren zugeordneten Stufe gegen den bezeichneten Unternehmer."
    (.all [f.scope src, f.link.forFurtherLink src, .any [t.scope f, a.scope f]])

open ConsumerPurchasePresumptions.Examples (date time)

private def subject := ConsumerPurchasePresumptions.Examples.subject
private def consumerSale := subject.context.sale
private def asOf := consumerSale.asOf
private def upstreamBought := date 2026 9 2 "Verkäufer kauft beim Lieferanten ein"
private def upstreamRisk := date 2026 9 4 "Gefahrübergang auf den Verkäufer im Lieferantenkauf"
private def upstreamSale : PurchaseObligationsAndLegalDefects.Sale :=
  ⟨"Lieferkauf L", "Lieferant H", consumerSale.seller, consumerSale.thing, upstreamBought.occurrence, asOf, .yes, .no⟩
private def upstreamStatute : PurchaseDefectRemediesAndLimitation.StatutoryScope := ⟨upstreamSale, some upstreamBought, .no, .yes⟩
private def downstreamStatute : PurchaseDefectRemediesAndLimitation.StatutoryScope := ⟨consumerSale,
  some ConsumerGoodsDelivery.examplePurchase, .yes, .yes⟩
private def downstreamDefect : PurchaseDefectRemediesAndLimitation.DefectCase :=
  ⟨downstreamStatute, subject.issue, .material, ConsumerPurchasePresumptions.Examples.risk.occurred.occurrence.atTime, .unknown⟩
private def endpoint : PurchaseSupplierRecourse.ChainEnd := ⟨"Lieferkette K", consumerSale.id, consumerSale.thing,
  consumerSale.conclusion, asOf, .yes, .yes, .goods .yes .yes⟩
private def link : SupplyLink := ⟨endpoint.chain, upstreamStatute, downstreamDefect, endpoint, .immediateSeller, .yes, .yes⟩
private def context : ChainContext := ⟨link, subject, .yes⟩
private def matter := CaseLink.from link
private def supplierObject : UpstreamRiskSubject := ⟨matter, upstreamSale.buyer, upstreamRisk, .yes⟩
private def cost : RetailExpense := ⟨Matter.from link.downstream, "Nacherfüllungsaufwand A", consumerSale.seller,
  (date 2027 11 2 "Händler trägt konkreten Aufwand für Nachbesserung").occurrence, .requiredCureExpenses, 12000, "Cent", .yes⟩
private def costTrigger := RecourseTrigger.expenses cost
private def actualReturn : PurchaseSupplierRecourse.RequiredReturn :=
  ⟨Matter.from link.downstream, consumerSale.seller, (date 2027 11 4 "Konkrete rechtlich gebotene Rücknahme").occurrence, .yes⟩
private def returnTrigger : RecourseTrigger := .waiver { supply := link, actualReturn := ⟨some actualReturn, .yes⟩ }
private def awaitingDefectEvidence := ConsumerPurchasePresumptions.Examples.ordinary
private def standard : OrdinaryRecoursePresumption := ⟨context, costTrigger, awaitingDefectEvidence, supplierObject, .no⟩
private def wrongMoment : RiskDate := ⟨upstreamSale.id, upstreamSale.thing, upstreamRisk, .assessed .yes⟩
private def standardDigital : DigitalRecoursePresumption := ⟨context, costTrigger, ConsumerPurchasePresumptions.Examples.digital,
  ConsumerPurchasePresumptions.Examples.digitalElement, time 2028 4 15, .yes, .no⟩
private def continuedDigital : DigitalRecoursePresumption := { standardDigital with
  endpointFacts := { ConsumerPurchasePresumptions.Examples.stillSupplied with risk := none }
  recourseAssessmentTime := time 2028 11 3 }
private def ascribedSupplierNotice : SupplierNoticeHistory := .firstNotice matter upstreamSale.seller
  (date 2027 11 2 "Erste bestätigte Mitteilung des konkreten Mangels an den Lieferanten") .yes
private def adverse : AdverseAgreement := ⟨matter, "Abrede N1", upstreamSale.seller, upstreamSale.buyer,
  date 2026 9 2 "Ausschluss für den Aufwendungsersatz im Einkauf vereinbart", .yes, .expenses445aPara1,
  .direct, .yes, .no, .no, .yes, ascribedSupplierNotice⟩
private def late : AdverseAgreement := { adverse with made := date 2027 11 4 "Erst nach Mangelanzeige beim Lieferanten vereinbart" }
private def equal : AdverseAgreement := { adverse with made := date 2027 11 2 "Datum identisch ohne nachgewiesene Reihenfolge" }
private def usedGoods := { context with link := { link with newlyManufacturedWhenResold := .no } }
private def digitalEnd := { context with link := { link with endpoint := { endpoint with kind := .consumerDigitalProduct .yes } } }
private def preRetail := date 2026 9 8 "Weitere zugeordnete Lieferstufe"
private def followOnSale : PurchaseObligationsAndLegalDefects.Sale := ⟨"Weiterverkauf R2", upstreamSale.buyer, "Zwischenkäufer X", upstreamSale.thing,
  preRetail.occurrence, asOf, .yes, .no⟩
private def furtherLink : SupplyLink := { link with
  tier := .furtherLink .yes
  downstream := { downstreamDefect with statutory := ⟨followOnSale, some preRetail, .no, .yes⟩ } }
private def further : ChainContext := { context with link := furtherLink }
private def furtherCost : RetailExpense := { cost with matter := Matter.from furtherLink.downstream }
private def furtherAdverse : AdverseAgreement := { adverse with
  scopeLink := CaseLink.from furtherLink
  notice := .noEarlierNotice asOf .yes }
private def noFurtherTrader : ChainContext := { further with link := { furtherLink with tier := .furtherLink .no } }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem consumerRiskAnchorAndOrdinarySupplierPresumptionCases :
    (consumerRiskAnchorRule context costTrigger ConsumerPurchasePresumptions.Examples.risk).eventAt =
      some ConsumerPurchasePresumptions.Examples.risk.occurred.occurrence.atTime ∧
    (consumerRiskAnchorRule context costTrigger wrongMoment).guard.established false = true ∧
    (consumerRiskAnchorRule context returnTrigger ConsumerPurchasePresumptions.Examples.risk).supported = true ∧
    (ordinarySupplierPresumptionRule standard).eventAt = some upstreamRisk.occurrence.atTime ∧
    (ordinarySupplierPresumptionRule { standard with endpointFacts := { awaitingDefectEvidence with risk := wrongMoment } }).guard.established false = true ∧
    (ordinarySupplierPresumptionAfterCounterevidenceRule standard true).supported = true ∧
    (ordinarySupplierPresumptionAfterCounterevidenceRule { standard with contraryForSupplierRisk := .yes } false).supported = true ∧
    isOpen (ordinarySupplierPresumptionAfterCounterevidenceRule { standard with contraryForSupplierRisk := .unknown } true) = true ∧
    (ordinarySupplierPresumptionRule { standard with context := digitalEnd }).guard.established false = true := by decide

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem digitalPeriodAssessmentAndSeparateCounterevidenceCases :
    (digitalSupplierPresumptionRule standardDigital).supported = true ∧
    (digitalSupplierPresumptionRule continuedDigital).supported = true ∧
    (digitalSupplierPresumptionRule { standardDigital with recourseAssessmentTime := time 2028 7 15 }).guard.established false = true ∧
    (digitalSupplierPresumptionRule { standardDigital with componentInSupplyChain := "Anderes digitales Element" }).guard.established false = true ∧
    (digitalSupplierPresumptionMaintainedRule standardDigital).supported = true ∧
    (digitalSupplierPresumptionMaintainedRule { standardDigital with determiningCounterproofForThatPeriod := .yes }).guard.established false = true := by decide

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 8192 in
theorem adverseAgreementExceptionCircumventionAndFurtherLinkCases :
    (clauseCannotBeReliedOnRule context adverse).supported = true ∧
    (clauseCannotBeReliedOnRule context late).guard.established false = true ∧
    isOpen (clauseCannotBeReliedOnRule context equal) = true ∧
    (clauseCannotBeReliedOnRule context { adverse with equivalentCompensation := .yes }).guard.established false = true ∧
    isOpen (clauseCannotBeReliedOnRule context { adverse with equivalentCompensation := .unknown }) = true ∧
    (damagesExceptionRule context { adverse with concernsDamagesLimitOnly := .yes }).supported = true ∧
    (clauseCannotBeReliedOnRule context { adverse with concernsDamagesLimitOnly := .yes }).guard.established false = true ∧
    (circumventionBarRule context { adverse with kind := .circumvention }).supported = true ∧
    (clauseCannotBeReliedOnRule usedGoods { adverse with protectedProvision := .sellerObligations433 }).supported = true ∧
    (ordinarySupplierPresumptionRule { standard with context := usedGoods }).guard.established false = true ∧
    (furtherConsumerRecourseRule further (.expenses furtherCost) furtherAdverse).supported = true ∧
    (furtherConsumerRecourseRule noFurtherTrader (.expenses furtherCost) furtherAdverse).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"VR-" ++ id, description, findings, some asOf, [], []⟩

def package : Package := {
  id := "consumer-supplier-recourse"
  title := "Sonderregeln des Lieferantenrückgriffs nach Verbrauchsgüterkauf (§ 478 BGB)"
  cases := [
    demo "VERBRAUCHERGEFAHR-VERAENDERT-FRISTANKER" "Der Gefahrübergang auf den Endverbraucher ist später als der Gefahrübergang auf den Händler. Die beobachtete Abweichung liegt im Jahreszeitraum bezogen auf den Endverbraucher."
      [consumerRiskAnchorRule context costTrigger ConsumerPurchasePresumptions.Examples.risk,
        ordinarySupplierPresumptionRule standard, ordinarySupplierPresumptionAfterCounterevidenceRule standard true],
    demo "ZWISCHENHAENDLER-GEFAHRUEBERGANG-ALS-FALSCHER-ANKER" "Die eingereichte Fristaufnahme betrifft den rechtlich anderen Kauf des Zwischenhändlers."
      [consumerRiskAnchorRule context costTrigger wrongMoment,
        ordinarySupplierPresumptionRule { standard with endpointFacts := { awaitingDefectEvidence with risk := wrongMoment } }],
    demo "RUECKNAHME-FALL-445A-ABSATZ-ZWEI" "Ein im konkreten Einkauf zugeordneter Rücknahmefall erfüllt die Voraussetzungen der Fristausnahme nach § 445a Abs. 2."
      [consumerRiskAnchorRule context returnTrigger ConsumerPurchasePresumptions.Examples.risk],
    demo "MAENGELVERMUTUNG-GEGENBEWEIS" "Der rechtlich erhebliche Gegenbeweis im konkret geprüften Rückgriff ist gerade auf den maßgeblichen früheren Gefahrübergang dieser Lieferstufe bezogen."
      [ordinarySupplierPresumptionRule standard, ordinarySupplierPresumptionAfterCounterevidenceRule { standard with contraryForSupplierRisk := .yes } false],
    demo "DIGITALE-ELEMENTE-ZWEIJAHRESZEITRAUM" "Das konkret bemängelte dauerhaft bereitgestellte digitale Element weist die Abweichung im zugeordneten Zeitraum innerhalb von zwei Jahren ab Gefahrübergang auf den Verbraucher auf."
      [digitalSupplierPresumptionRule standardDigital, digitalSupplierPresumptionMaintainedRule standardDigital],
    demo "DIGITALE-ELEMENTE-WAEHREND-BEREITSTELLUNG" "Die digitale Abweichung zeigt sich bei fortdauernder Bereitstellung. Das konkrete Gefahrübergangsdatum bleibt für diesen Fall offen."
      [digitalSupplierPresumptionRule continuedDigital],
    demo "DIGITALES-ELEMENT-FALSCHE-ZEITZUORDNUNG" "Der historische Zeitpunkt, um den es im Rückgriff geht, liegt nach dem festgestellten Ende der digitalen Bereitstellung."
      [digitalSupplierPresumptionRule { standardDigital with recourseAssessmentTime := time 2028 7 15 }],
    demo "DIGITALER-ENDVERTRAG-445C" "Der Endvertrag ist hinsichtlich der betreffenden Leistung als digitaler Verbrauchervertrag eingeordnet."
      [PurchaseSupplierRecourse.digitalGoodsRecourseExcludedRule digitalEnd.link.endpoint,
        ordinarySupplierPresumptionRule { standard with context := digitalEnd }],
    demo "NACHTEILIGE-KLAUSEL-VOR-MANGELMITTEILUNG" "Der Lieferant vereinbart vor konkreter Mangelmitteilung eine Abweichung zulasten des Händlers vom bezeichneten Aufwendungsersatz. Gleichwertiger Ausgleich ist ausgeschlossen."
      [clauseCannotBeReliedOnRule context adverse],
    demo "ABREDE-NACH-MANGELMITTEILUNG" "Bei Festlegung der Abrede hatte der Lieferant die rechtlich einschlägige Mangelmitteilung bereits empfangen."
      [clauseCannotBeReliedOnRule context late],
    demo "REIHENFOLGE-BEI-GLEICHER-ZEITMARKE-OFFEN" "Abrede und Mitteilung haben dieselbe Zeitmarke. Die konkretere Reihenfolge ist offen."
      [clauseCannotBeReliedOnRule context equal],
    demo "GLEICHWERTIGER-AUSGLEICH" "Der Händler erhält ausdrücklich einen gleichwertigen Ausgleich für genau die konkret nachteilige Abrede."
      [clauseCannotBeReliedOnRule context { adverse with equivalentCompensation := .yes }],
    demo "GLEICHWERTIGKEIT-OFFEN" "Ob der für die geprüfte Abrede zugesagte Ausgleich gleichwertig ist, ist rechtlich ungeklärt."
      [clauseCannotBeReliedOnRule context { adverse with equivalentCompensation := .unknown }],
    demo "SCHADENSERSATZABREDE-EIGENE-AUSNAHME" "Die vor Mangelmitteilung getroffene Klausel beschränkt im konkret geprüften Umfang ausschließlich einen Schadensersatzanspruch."
      [damagesExceptionRule context { adverse with concernsDamagesLimitOnly := .yes },
        clauseCannotBeReliedOnRule context { adverse with concernsDamagesLimitOnly := .yes }],
    demo "UMGEHUNG-IM-GEPRUEFTEN-AUSSCHNITT" "Die konkret zugeordnete Umgehung wirkt sich zum Nachteil des Rückgriffsgläubigers aus und wurde vor der Mangelmitteilung vereinbart."
      [circumventionBarRule context { adverse with kind := .circumvention }],
    demo "GEBRAUCHTWARE-KLAUSELPRUEFUNG-GETRENNT" "Bei gebraucht weiterverkaufter Ware wird der vom Anwendungsbereich nach § 445a getrennte Klauselausschnitt zu § 433 geprüft."
      [clauseCannotBeReliedOnRule usedGoods { adverse with protectedProvision := .sellerObligations433 },
        ordinarySupplierPresumptionRule { standard with context := usedGoods }],
    demo "WEITERE-STUFE-UNTERNEHMER-SCHULDNER" "Die konkrete vorgelagerte Stufe und der Verbrauchsgüter-Endkauf sind derselben Kette zugeordnet. Auf der geprüften weiteren Stufe ist der beteiligte Schuldner rechtlich Unternehmer."
      [furtherConsumerRecourseRule further (.expenses furtherCost) furtherAdverse],
    demo "WEITERE-STUFE-KEIN-UNTERNEHMER" "Auf der konkret zugeordneten weiteren Stufe ist der Schuldner ausdrücklich kein Unternehmer."
      [furtherConsumerRecourseRule noFurtherTrader (.expenses furtherCost) furtherAdverse]]
}

end GermanLegalLean.BGB.ConsumerSupplierRecourse
