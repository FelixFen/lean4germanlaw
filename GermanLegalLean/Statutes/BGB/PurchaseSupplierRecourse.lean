import GermanLegalLean.Statutes.BGB.PurchasePriceReductionAndWarranties

namespace GermanLegalLean.BGB.PurchaseSupplierRecourse

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence Record)
open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseDefectRemediesAndLimitation (DefectCase DatedOccurrence StatutoryScope sameSale)
open PurchaseCureAndDeadlines (Matter)
open PurchasePriceReductionAndWarranties (Reduction SellerConductFile)

abbrev auctionSource := "bgb.445.1.public-pledge-sale-limits-defect-rights"
abbrev auctionExceptionSource := "bgb.445.1.public-pledge-sale-fraud-or-guarantee-exception"
abbrev costSource := "bgb.445a.1.1.seller-expense-recourse"
abbrev priorDefectSource := "bgb.445a.1.1.defect-at-risk-transfer-to-seller"
abbrev updateSource := "bgb.445a.1.1.breach-of-update-duty"
abbrev returnDeadlineSource := "bgb.445a.2.1.necessary-return-waives-deadline"
abbrev reductionDeadlineSource := "bgb.445a.2.1.exercised-reduction-waives-deadline"
abbrev furtherSupplierSource := "bgb.445a.3.1.recourse-through-the-supply-chain"
abbrev commercialSource := "bgb.445a.4.1.commercial-defect-notice-remains-applicable"
abbrev twoYearSource := "bgb.445b.1.1.expense-recourse-two-years-from-delivery"
abbrev buyerFulfillmentSource := "bgb.445b.2.1.two-month-minimum-after-buyer-satisfaction"
abbrev furtherClockSource := "bgb.445b.3.1.limitation-extension-through-supply-chain"
abbrev digitalExclusionSource := "bgb.445c.1.digital-end-contract-excludes-goods-recourse"
abbrev digitalReferenceSource := "bgb.445c.2.reference-to-digital-provider-recourse"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"purchase-recourse-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

private def matterMatches (m : Matter) (d : DefectCase) : Guard :=
  .check "Beleg betrifft denselben Kauf, dieselbe Ware und den konkret bezeichneten Mangel einschließlich seines Zeitbezugs"
    (m == Matter.from d)

private def dayBefore (a b : Deadlines.Date) : Bool := (compare a b).isLT
private def laterDay (a b : Deadlines.Date) : Deadlines.Date := if dayBefore a b then b else a
private def after (d : Deadlines.Date) (span : Deadlines.Span) : Option Deadlines.Date :=
  (Deadlines.evaluate .statute (.period d .event span .other)).firstAfter?

structure PledgeAuction where
  defect : DefectCase
  matter : Matter
  sold : Occurrence
  pledge : String
  onBasisOfThisLien : Evidence := .unknown
  publicAuction : Evidence := .unknown
  describedAsPledge : Evidence := .unknown
  sellerConduct : SellerConductFile := {}
  deriving Repr

def PledgeAuction.scope (a : PledgeAuction) (src : String) : Guard := .all [
  a.defect.defectGuard src, a.defect.statutory.setting false src, matterMatches a.matter a.defect,
  .check "Gegenstand ist ein konkret bezeichnetes Pfand und Verkauf erfolgte im bezeichneten Kaufvorgang"
    (!a.pledge.isEmpty && !a.sold.name.isEmpty && a.sold.atTime == a.defect.statutory.sale.conclusion.atTime),
  a.sold.observed a.defect.statutory.sale.asOf "Verkauf des konkret bezeichneten Pfands" [src],
  .fact "Verkauf beruhte auf dem konkret zugeordneten Pfandrecht" a.onBasisOfThisLien [src],
  .fact "Versteigerung war rechtlich eine öffentliche Versteigerung" a.publicAuction [src],
  .fact "Die Sache wurde dabei als Pfand bezeichnet" a.describedAsPledge [src]]

def auctionDefectRightsLimitedRule (a : PledgeAuction) : Branch String :=
  let src := auctionSource
  branch "public-pledge-auction-restricts-defect-rights" [src] a.defect.subject
    "Beim konkret bezeichneten öffentlichen Pfandverkauf stehen dem Käufer die geprüften Mängelrechte mangels einer Ausnahme nach § 445 nicht zu."
    (.all [a.scope src, .deny (a.sellerConduct.exception a.defect auctionExceptionSource)])

def auctionDefectExceptionRule (a : PledgeAuction) : Branch String :=
  let src := auctionExceptionSource
  branch "fraud-or-guarantee-overcomes-public-pledge-auction-restriction" [src] a.defect.subject
    "Verkäuferarglist oder Beschaffenheitsgarantie überwindet im konkret bezeichneten Umfang die besondere Beschränkung aus § 445."
    (.all [a.scope src, a.sellerConduct.exception a.defect src])

def consumerAuctionExemptionRule (a : PledgeAuction) : Branch String :=
  branch "consumer-goods-sale-excluded-from-section-445" [auctionSource] a.defect.subject
    "Im konkret einschlägigen Verbrauchsgüterkauf ist § 445 gemäß § 475 Abs. 3 Satz 2 ausgenommen."
    (.all [a.defect.idGuard auctionSource, a.defect.statutory.setting true auctionSource, matterMatches a.matter a.defect])

inductive EndKind where
  | goods (consumerGoodsSale : Evidence) (legallyClassified : Evidence)
  | consumerDigitalProduct (fallsUnder327And327a : Evidence)
  | other | unknown | disputed
  deriving Repr

structure ChainEnd where
  chain : String
  contract : String
  thing : String
  finalTransaction : Occurrence
  assessment : Tick
  inThisChain : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  kind : EndKind := .unknown
  deriving Repr

def ChainEnd.scope (e : ChainEnd) (source : String) : Guard := .all [
  .check "Lieferkette, Endvertrag, betroffener Produktgegenstand und rechtlich zugeordneter Abschluss sind bezeichnet"
    (!e.chain.isEmpty && !e.contract.isEmpty && !e.thing.isEmpty && !e.finalTransaction.name.isEmpty),
  e.finalTransaction.observed e.assessment "Letzter Vertrag der Lieferkette" [source],
  .fact "Dieser Vertrag ist für den bezeichneten Produktgegenstand der letzte Vertrag derselben Lieferkette"
    e.inThisChain [source],
  .fact "Auf den konkreten Endvertrag ist die gepinnte Prüfung nach den rechtlich zugeordneten zeitlichen Anwendungsregeln anwendbar"
    e.pinnedRegimeApplies [source]]

def ChainEnd.guardedKind (e : ChainEnd) (digital : Bool) (source : String) : Guard :=
  .all [e.scope source, match e.kind with
    | .goods _ scope => .all [.fact "Der letzte Vertrag gehört für diese Ware zum Kaufrecht" scope [source],
        .check "Prüfzweig gehört zum für diese Produktkomponente belegten Endvertrag" (!digital)]
    | .consumerDigitalProduct scope => .all [.fact "Der letzte Vertrag ist für diese Leistung Verbrauchervertrag über digitale Produkte nach §§ 327 und 327a"
        scope [source], .check "Prüfzweig gehört zum für diese Produktkomponente belegten Endvertrag" digital]
    | .other => .bottom
    | .unknown => .fact "Das rechtlich einschlägige Regime des letzten Vertrags der Lieferkette" .unknown [source]
    | .disputed => .fact "Das rechtlich einschlägige Regime des letzten Vertrags der Lieferkette" .disputed [source]]

structure DigitalRecourseLink where
  chain : String
  contract : String
  thing : String
  providerAgreement : String
  assessedAt : Tick
  legalRequirementsEstablished : Evidence := .unknown
  deriving Repr

def digitalGoodsRecourseExcludedRule (e : ChainEnd) : Branch String :=
  branch "digital-final-contract-excludes-sections-445a-445b-and-478" [digitalExclusionSource]
    (e.chain ++ ", " ++ e.contract ++ ", " ++ e.thing)
    "Für den bezeichneten Endvertrag der Lieferkette verdrängt § 445c Satz 1 die Vorschriften der §§ 445a, 445b und 478."
    (e.guardedKind true digitalExclusionSource)

def digitalSubstituteRegimeRule (e : ChainEnd) : Branch String :=
  branch "digital-provider-subtitle-applies-instead" [digitalReferenceSource] (e.chain ++ ", " ++ e.contract ++ ", " ++ e.thing)
    "Für diesen Ausschnitt treten die Vorschriften über den Rückgriff beim Vertriebspartner in Abschnitt 3 Titel 2a Untertitel 2 an die Stelle der verdrängten Vorschriften."
    (e.guardedKind true digitalReferenceSource)

def consumerGoodsRecourseInterfaceRule (e : ChainEnd) : Branch String :=
  let src := digitalExclusionSource
  branch "consumer-goods-end-contract-anchors-separate-section-478-review" [src]
    (e.chain ++ ", " ++ e.contract ++ ", " ++ e.thing)
    "Der Verbrauchsgüterkauf am Ende der konkreten Lieferkette ist der Anknüpfungspunkt für die gesonderte Prüfung des § 478 BGB."
    (.all [e.guardedKind false src, match e.kind with
      | .goods consumer _ => .fact "Endkauf ist hinsichtlich dieses Gegenstands ein Verbrauchsgüterkauf" consumer [src]
      | _ => .bottom])

def digitalProviderGroundCheckedRule (e : ChainEnd) (link : DigitalRecourseLink) : Branch String :=
  let src := digitalReferenceSource
  branch "separately-assessed-digital-provider-recourse" [src] (e.chain ++ ", " ++ e.contract ++ ", " ++ e.thing)
    "Zum Wechsel des Regelungsbereichs liegt eine für genau denselben Gegenstand zugeordnete gesonderte Beurteilung des Anspruchs nach § 327u vor."
    (.all [e.guardedKind true src,
      .check "Beurteilung nach § 327u betrifft dieselbe Lieferkette, die Endvereinbarung und den konkret bezeichneten Bereitstellungsvertrag"
        (link.chain == e.chain && link.contract == e.contract && link.thing == e.thing &&
          link.assessedAt == e.assessment && !link.providerAgreement.isEmpty),
      .fact "Die konkreten weiteren Voraussetzungen des § 327u sind gesondert beurteilt"
        link.legalRequirementsEstablished [src]])

inductive SupplyTier where
  | immediateSeller | furtherLink (upstreamDebtorEntrepreneur : Evidence)
  deriving Repr

structure SupplyLink where
  chain : String
  upstream : StatutoryScope
  downstream : DefectCase
  endpoint : ChainEnd
  tier : SupplyTier
  newlyManufacturedWhenResold : Evidence := .unknown
  exactLinkInChain : Evidence := .unknown
  deriving Repr

def SupplyLink.subject (f : SupplyLink) : String :=
  s!"{f.chain}, Kauf {f.upstream.sale.id} bei {f.upstream.sale.seller}, Weiterverkauf {f.downstream.subject}"

def SupplyLink.forFurtherLink (f : SupplyLink) (src : String) : Guard :=
  match f.tier with
  | .immediateSeller => .bottom
  | .furtherLink e => .fact "Gerade der Schuldner in dieser weiteren Lieferstufe ist Unternehmer" e [src]

def SupplyLink.scope (f : SupplyLink) (src : String) : Guard :=
  let origin := f.upstream.sale
  let downstream := f.downstream.statutory.sale
  .all [f.upstream.current src, f.downstream.defectGuard src,
    .check "Lieferantenkauf und Weiterverkauf bilden dieselbe Stufe für gerade diese Ware. Rollen und Bewertungszeit sind zugeordnet"
      (!f.chain.isEmpty && origin.id != downstream.id && origin.buyer == downstream.seller && origin.thing == downstream.thing &&
        origin.asOf == downstream.asOf && f.endpoint.assessment == downstream.asOf && f.endpoint.chain == f.chain &&
        f.endpoint.thing == downstream.thing),
    .fact "Lieferantenbeziehung und Absatzvorgang gehören zur genau bezeichneten Kette" f.exactLinkInChain [src],
    .fact "Die weiterverkaufte Sache war rechtlich neu hergestellt" f.newlyManufacturedWhenResold [src],
    f.endpoint.guardedKind false src,
    match f.tier with
    | .immediateSeller => .check "Beim unmittelbaren Verkäufer ist dieser Weiterverkauf der Endkauf"
        (downstream.id == f.endpoint.contract && downstream.conclusion.atTime == f.endpoint.finalTransaction.atTime)
    | .furtherLink _ => .all [
        .check "Der Weiterverkauf dieser Stufe und der zugeordnete Endkauf sind verschiedene Verträge"
          (downstream.id != f.endpoint.contract),
        f.forFurtherLink src]]

inductive HGBOutcome where
  | noBilateralCommercialSale | rightsReserved | sellerCannotRelyBecauseFraud | approvalFictionBlocks
  deriving BEq, Repr

structure CommercialReview where
  supplyContract : String
  supplier : String
  matter : Matter
  determinedAt : Occurrence
  outcome : HGBOutcome
  legallyDetermined : Evidence := .unknown
  deriving Repr

def CommercialReview.scope (r : CommercialReview) (f : SupplyLink) (permitted : Bool) : Guard :=
  let src := commercialSource
  .all [matterMatches r.matter f.downstream,
    .check "Handelsrechtliche Beurteilung betrifft genau diesen Kauf beim bezeichneten Lieferanten und denselben Mangel"
      (!r.determinedAt.name.isEmpty && r.supplyContract == f.upstream.sale.id && r.supplier == f.upstream.sale.seller &&
        f.upstream.sale.conclusion.atTime ≤ r.determinedAt.atTime),
    r.determinedAt.observed f.upstream.sale.asOf "Zeitpunkt des zugeordneten handelsrechtlichen Befunds" [src],
    .fact (match r.outcome with
      | .noBilateralCommercialSale => "Kein beiderseitiges Handelsgeschäft nach § 377 Abs. 1 HGB im konkret geprüften Einkauf"
      | .rightsReserved => "Rechte nach Untersuchung oder Mangelanzeige im konkret vorgegebenen Umfang nach § 377 HGB gewahrt"
      | .sellerCannotRelyBecauseFraud => "Lieferant kann sich wegen konkret zugeordneter Arglist nicht auf § 377 HGB berufen"
      | .approvalFictionBlocks => "Genehmigungsfolge des § 377 HGB sperrt die Rechte wegen genau dieses Mangels")
      r.legallyDetermined [src],
    .check "Handelsrechtlicher Befund entspricht der geprüften Teilfolge" ((r.outcome != .approvalFictionBlocks) == permitted)]

def nonBlocked (r : Option CommercialReview) (f : SupplyLink) : Guard :=
  match r with
  | some review => review.scope f true
  | none => .fact "Einschlägigkeit und Rechtsfolge von § 377 HGB im zugeordneten Lieferantenkauf" .unknown [commercialSource]

def commercialNoticeRule (f : SupplyLink) (r : Option CommercialReview) (permitted : Bool) : Branch String :=
  branch (if permitted then "commercial-review-allows-specific-recourse" else "commercial-review-blocks-specific-recourse")
    [commercialSource] f.subject
    (if permitted then "§ 377 HGB bleibt neben § 445a maßgeblich und sperrt den konkret geprüften Weg nach der zugeordneten Beurteilung nicht."
     else "Die festgestellte handelsrechtliche Genehmigungsfolge sperrt im konkret betroffenen Umfang den geprüften Rückgriff. § 445a hebt diese Wirkung nicht auf.")
    (.all [f.scope commercialSource, match r with
      | some review => review.scope f permitted
      | none => .fact "Zuordnung der handelsrechtlichen Rechtsfolge nach § 377 HGB zu dieser Lieferung und diesem Mangel" .unknown [commercialSource]])

structure SupplierRisk where
  supplyContract : String
  matter : Matter
  passedToSeller : String
  riskTransfer : DatedOccurrence
  thisWasRiskTransfer : Evidence := .unknown
  concretelyDefectiveByThen : Evidence := .unknown
  deriving Repr

def SupplierRisk.scope (r : SupplierRisk) (f : SupplyLink) : Guard :=
  let src := priorDefectSource
  .all [matterMatches r.matter f.downstream,
    .check "Der maßgebliche Gefahrübergang ist der des Lieferantenkaufs auf den rückgriffnehmenden Verkäufer"
      (r.supplyContract == f.upstream.sale.id && r.passedToSeller == f.upstream.sale.buyer &&
        f.upstream.sale.conclusion.atTime ≤ r.riskTransfer.occurrence.atTime),
    r.riskTransfer.scope f.upstream.sale.asOf "Rechtlich erheblicher Gefahrübergang auf den Verkäufer" src,
    .fact "Genau diesem Ereignis ist der Gefahrübergang im Lieferantenkauf zugeordnet" r.thisWasRiskTransfer [src],
    .fact "Der vom Käufer geltend gemachte konkrete Mangel bestand bereits beim Gefahrübergang auf den Verkäufer"
      r.concretelyDefectiveByThen [src]]

structure MissingUpdate where
  supplyContract : String
  matter : Matter
  failure : Occurrence
  applicable475bPara4AndCausal : Evidence := .unknown
  deriving Repr

def MissingUpdate.scope (u : MissingUpdate) (f : SupplyLink) : Guard := .all [
  matterMatches u.matter f.downstream,
  .check "Aktualisierungspflicht betrifft die gesetzlich erfasste Ware in diesem Lieferantenvertrag vor dem konkreten Mangelbefund"
    (u.supplyContract == f.upstream.sale.id && !u.failure.name.isEmpty && f.upstream.sale.conclusion.atTime ≤ u.failure.atTime &&
      u.failure.atTime ≤ f.downstream.reference),
  u.failure.observed f.upstream.sale.asOf "Verletzung der Aktualisierungspflicht" [updateSource],
  .fact "Verletzung der Aktualisierungspflicht nach § 475b Abs. 4 verursacht gerade den geltend gemachten Mangel"
    u.applicable475bPara4AndCausal [updateSource]]

structure RecourseGrounds where
  beforeRisk : Record SupplierRisk := {}
  updates : Record MissingUpdate := {}
  deriving Repr

def RecourseGrounds.preexisting (g : RecourseGrounds) (f : SupplyLink) : Guard :=
  g.beforeRisk.guard "Feststellung auf der Stufe des Gefahrübergangs auf den Verkäufer" [priorDefectSource] (·.scope f)

def RecourseGrounds.updateBreach (g : RecourseGrounds) (f : SupplyLink) : Guard :=
  g.updates.guard "Genau zugeordnete kausale Verletzung der Aktualisierungspflicht" [updateSource] (·.scope f)

def priorDefectGroundRule (f : SupplyLink) (g : RecourseGrounds) : Branch String :=
  branch "defect-already-existed-at-supplier-risk-transfer" [priorDefectSource] f.subject
    "Der vom Käufer geltend gemachte Mangel lag bereits beim Gefahrübergang im vorgelagerten Lieferantenkauf vor."
    (.all [f.scope priorDefectSource, g.preexisting f])
    (g.beforeRisk.selected.map (·.riskTransfer.occurrence.atTime))

def missedUpdateGroundRule (f : SupplyLink) (g : RecourseGrounds) : Branch String :=
  branch "update-breach-constitutes-separated-recourse-ground" [updateSource] f.subject
    "Der geltend gemachte Mangel geht auf die Verletzung der konkret einschlägigen gesetzlichen Aktualisierungspflicht zurück."
    (.all [f.scope updateSource, g.updateBreach f]) (g.updates.selected.map (·.failure.atTime))

inductive RetailCostKind where
  | requiredCureExpenses | requiredFittingExpenses | sellerTakebackCosts | consumerAdvance
  deriving Repr

def RetailCostKind.label : RetailCostKind → String
  | .requiredCureExpenses => "§ 439 Abs. 2"
  | .requiredFittingExpenses => "§ 439 Abs. 3"
  | .sellerTakebackCosts => "§ 439 Abs. 6 Satz 2"
  | .consumerAdvance => "§ 475 Abs. 5"

structure RetailExpense where
  matter : Matter
  id : String
  responsibleSeller : String
  observed : Occurrence
  kind : RetailCostKind
  quantifiedAmount : Nat
  unit : String
  legallyOwedAndIncurredForThisCure : Evidence := .unknown
  deriving Repr

def RetailExpense.scope (e : RetailExpense) (f : SupplyLink) : Guard := .all [
  matterMatches e.matter f.downstream,
  .check "Aufwand gehört zum konkret geprüften Nacherfüllungsvorgang des weiterverkaufenden Verkäufers"
    (!e.id.isEmpty && !e.unit.isEmpty && e.quantifiedAmount > 0 && !e.observed.name.isEmpty &&
      e.responsibleSeller == f.downstream.statutory.sale.seller && f.downstream.reference ≤ e.observed.atTime),
  e.observed.observed f.upstream.sale.asOf "Tatsächlich zugeordneter ersatzfähiger Aufwand" [costSource],
  (match e.kind with
    | .consumerAdvance => f.downstream.statutory.setting true costSource
    | _ => .top),
  .fact s!"Aufwand war nach {e.kind.label} im genau benannten Verhältnis zum Käufer in dieser Höhe zu tragen"
    e.legallyOwedAndIncurredForThisCure [costSource]]

structure ExpenseRecourse where
  supply : SupplyLink
  expense : RetailExpense
  grounds : RecourseGrounds
  commercial : Option CommercialReview := none
  deriving Repr

def ExpenseRecourse.scope (f : ExpenseRecourse) : Guard := .all [
  f.supply.scope costSource, f.expense.scope f.supply, nonBlocked f.commercial f.supply,
  .any [f.grounds.preexisting f.supply, f.grounds.updateBreach f.supply]]

def expensesRecourseRule (f : ExpenseRecourse) : Branch String :=
  branch "seller-may-seek-specified-expenses-from-supplier" [costSource] (f.supply.subject ++ ", Aufwand " ++ f.expense.id)
    s!"Der Verkäufer kann vom Lieferanten für den bezeichneten Aufwand Ersatz von {f.expense.quantifiedAmount} {f.expense.unit} verlangen."
    f.scope (some f.expense.observed.atTime)

structure RequiredReturn where
  matter : Matter
  actorAsReturnedTo : String
  returnEvent : Occurrence
  dueToDefectAndLegallyRequired : Evidence := .unknown
  deriving Repr

def RequiredReturn.qualifies (r : RequiredReturn) (f : SupplyLink) : Guard :=
  let src := returnDeadlineSource
  .all [matterMatches r.matter f.downstream,
    .check "Diese Ware wurde dem bezeichneten Verkäufer aufgrund des konkreten Mangels zurückgegeben"
      (r.actorAsReturnedTo == f.downstream.statutory.sale.seller && !r.returnEvent.name.isEmpty &&
        f.downstream.reference ≤ r.returnEvent.atTime),
    r.returnEvent.observed f.upstream.sale.asOf "Rücknahme gerade dieser weiterverkauften Sache" [src],
    .fact "Rücknahme war rechtlich geboten und Folge genau dieses Mangels" r.dueToDefectAndLegallyRequired [src]]

structure RecourseDeadline where
  supply : SupplyLink
  actualReturn : Record RequiredReturn := {}
  reduction : Option Reduction := none
  commercial : Option CommercialReview := none
  deriving Repr

def RecourseDeadline.backForDefect (r : RecourseDeadline) : Guard :=
  r.actualReturn.guard "Rechtlich notwendige und tatsächlich erfolgte Rücknahme wegen genau dieses Mangels" [returnDeadlineSource]
    (·.qualifies r.supply)

def RecourseDeadline.buyerReduced (r : RecourseDeadline) : Guard :=
  match r.reduction with
  | some reduction => .all [
    .check "Minderung betrifft denselben Weiterverkauf, denselben Mangel und dessen Zeitbezug"
      (sameSale reduction.defect.statutory.sale r.supply.downstream.statutory.sale &&
        reduction.defect.defect == r.supply.downstream.defect && reduction.defect.kind == r.supply.downstream.kind &&
        reduction.defect.reference == r.supply.downstream.reference),
    reduction.scope]
  | none => .fact "Wirksam ausgeübte Minderung genau dieses Käufers wegen desselben Mangels" .unknown [reductionDeadlineSource]

def recourseNoDeadlineRule (r : RecourseDeadline) (becauseReturn : Bool) : Branch String :=
  let src := if becauseReturn then returnDeadlineSource else reductionDeadlineSource
  branch (if becauseReturn then "required-return-removes-recourse-deadline" else "buyer-reduction-removes-recourse-deadline")
    [src] r.supply.subject
    (if becauseReturn then "Für die bezeichneten Rechte aus § 437 gegen den Lieferanten bedarf es nach der gesetzlich erforderlichen Rücknahme keiner weiteren Fristsetzung."
     else "Für die bezeichneten Rechte aus § 437 gegen den Lieferanten bedarf es nach der wirksamen Minderung des Käufers keiner weiteren Fristsetzung.")
    (.all [r.supply.scope src, nonBlocked r.commercial r.supply,
      if becauseReturn then r.backForDefect else r.buyerReduced])
    (if becauseReturn then r.actualReturn.selected.map (·.returnEvent.atTime)
     else r.reduction.map (·.effectiveAt.occurrence.atTime))

def furtherRecourseRule (f : ExpenseRecourse) (d : RecourseDeadline) : Branch String :=
  let src := furtherSupplierSource
  branch "recourse-provisions-apply-correspondingly-to-further-trader-debtor" [src] f.supply.subject
    "Die Regel zu Aufwendungsersatz oder die Fristausnahme finden in genau dieser weiteren Lieferstufe gegen den bezeichneten Unternehmer entsprechende Anwendung."
    (.all [f.supply.forFurtherLink src,
      .any [f.scope,
        .all [.check "Fristausnahme betrifft dieselbe weitere Lieferstufe und ihre konkrete Ware"
          (sameSale f.supply.upstream.sale d.supply.upstream.sale && f.supply.chain == d.supply.chain &&
            sameSale f.supply.downstream.statutory.sale d.supply.downstream.statutory.sale &&
            f.supply.downstream.defect == d.supply.downstream.defect && f.supply.downstream.reference == d.supply.downstream.reference),
          d.supply.forFurtherLink src,
          .any [(recourseNoDeadlineRule d true).guard, (recourseNoDeadlineRule d false).guard]]]])

inductive RecourseClaimKind where
  | expenses | supplierWarranty
  deriving BEq, Repr

structure RecourseClaim where
  id : String
  supplyContract : String
  downstreamMatter : Matter
  kind : RecourseClaimKind
  legalClaimAccordingTo437Or445aPara1 : Evidence := .unknown
  deriving Repr

def RecourseClaim.scope (c : RecourseClaim) (f : SupplyLink) (src : String) : Guard := .all [
  matterMatches c.downstreamMatter f.downstream,
  .check "Verjährungsprüfung gehört zum Anspruch im bezeichneten Lieferantenkauf"
    (!c.id.isEmpty && c.supplyContract == f.upstream.sale.id),
  .fact "Der konkrete Lieferantenanspruch ist rechtlich als Anspruch nach § 437 oder § 445a Abs. 1 festgestellt"
    c.legalClaimAccordingTo437Or445aPara1 [src]]

structure SupplierDelivery where
  supplyContract : String
  thing : String
  recipient : String
  event : DatedOccurrence
  legalDeliveryOfThatItem : Evidence := .unknown
  deriving Repr

def SupplierDelivery.scope (d : SupplierDelivery) (f : SupplyLink) : Guard := .all [
  .check "Ablieferung betrifft diesen Lieferantenkauf, diese Ware und den lieferantenbezogenen Käufer"
    (d.supplyContract == f.upstream.sale.id && d.thing == f.upstream.sale.thing && d.recipient == f.upstream.sale.buyer &&
      f.upstream.sale.conclusion.atTime ≤ d.event.occurrence.atTime),
  d.event.scope f.upstream.sale.asOf "Rechtlich einschlägige Ablieferung im Lieferantenkauf" twoYearSource,
  .fact "Ereignis ist die für Fristbeginn relevante Ablieferung dieser Ware durch den Lieferanten"
    d.legalDeliveryOfThatItem [twoYearSource]]

inductive BaseRecourseClock where
  | statutoryExpense (delivery : SupplierDelivery)
  | assessedWarranty (facts : PurchaseDefectRemediesAndLimitation.LimitationCase)
  | unknown | disputed
  deriving Repr

def BaseRecourseClock.scope (base : BaseRecourseClock) (f : SupplyLink) (c : RecourseClaim) : Guard :=
  match base with
  | .statutoryExpense delivery => .all [
    .check "Zweijahresfrist nach § 445b Abs. 1 gehört zum Aufwendungsersatz nach § 445a Abs. 1" (c.kind == .expenses),
    delivery.scope f]
  | .assessedWarranty facts => .all [
    .check "Übernommene Verjährungsberechnung betrifft genau den zugeordneten § 437-Anspruch gegen diesen Lieferanten"
      (c.kind == .supplierWarranty && c.id == facts.claim.id && f.upstream.sale.id == facts.claim.sale &&
        sameSale f.upstream.sale facts.defect.statutory.sale && f.downstream.defect == facts.defect.defect &&
        f.downstream.kind == facts.defect.kind),
    facts.clockGuard]
  | .unknown => .fact "Gesetzlicher Verjährungsablauf des konkreten Lieferantenanspruchs ohne den Zweimonatsschutz" .unknown [buyerFulfillmentSource]
  | .disputed => .fact "Gesetzlicher Verjährungsablauf ohne den Zweimonatsschutz ist streitig" .disputed [buyerFulfillmentSource]

def BaseRecourseClock.boundary : BaseRecourseClock → Option Deadlines.Date
  | .statutoryExpense delivery => after delivery.event.calendar.day (.years 2)
  | .assessedWarranty f => f.finalBoundary
  | _ => none

structure BuyerFulfillment where
  matter : Matter
  buyer : String
  seller : String
  event : DatedOccurrence
  fulfillsTheBuyersRelevantClaims : Evidence := .unknown
  deriving Repr

def BuyerFulfillment.scope (b : BuyerFulfillment) (f : SupplyLink) : Guard :=
  let src := buyerFulfillmentSource
  .all [matterMatches b.matter f.downstream,
    .check "Erfüllung betrifft Käufer und Verkäufer auf dieser Stufe und denselben Mangel"
      (b.buyer == f.downstream.statutory.sale.buyer && b.seller == f.downstream.statutory.sale.seller &&
        f.downstream.reference ≤ b.event.occurrence.atTime),
    b.event.scope f.upstream.sale.asOf "Erfüllung der Ansprüche des Käufers durch den Verkäufer" src,
    .fact "Verkäufer hat im konkret rechtlich maßgeblichen Umfang gerade diese Käuferansprüche erfüllt"
      b.fulfillsTheBuyersRelevantClaims [src]]

inductive SatisfactionHistory where
  | satisfied (buyerFulfillment : BuyerFulfillment)
  | notYetSatisfied (matter : Matter) (verifiedThrough : Tick) (explicitlyNotComplete : Evidence)
  | unknown | disputed
  deriving Repr

inductive ClockAdjustment where
  | originalDeadlinesApply (exhaustive : Evidence)
  | assessedFinalBoundary (claim : String) (original final : Deadlines.Date) (legallyConsolidated : Evidence)
  | unknown | disputed
  deriving Repr

structure RecourseClock where
  supply : SupplyLink
  claim : RecourseClaim
  base : BaseRecourseClock
  settlement : SatisfactionHistory
  evaluatedAt : Moment
  adjustments : ClockAdjustment := .unknown
  deriving Repr

def RecourseClock.scope (f : RecourseClock) (src : String) : Guard := .all [
  f.supply.scope src, f.claim.scope f.supply src,
  match f.evaluatedAt.tick? with
  | some t => .check "Verjährungsbewertung gehört zum Bewertungszeitpunkt dieser Kette" (t == f.supply.upstream.sale.asOf)
  | none => .fact "Rechtlich zugeordnete Kalenderzeit der Verjährungsbewertung" .unknown [src]]

def RecourseClock.notSatisfiedAtReview (f : RecourseClock) (matter : Matter) (verifiedThrough : Tick)
    (explicitlyNotComplete : Evidence) : Guard :=
  let src := buyerFulfillmentSource
  if !(matterMatches matter f.supply.downstream).established || verifiedThrough != f.supply.upstream.sale.asOf then
    .fact "Beleg über die Nichterfüllung muss die maßgeblichen Käuferansprüche am Bewertungszeitpunkt erfassen" .unknown [src]
  else
    .fact "Maßgebliche Käuferansprüche waren bis zum Bewertungszeitpunkt noch nicht erfüllt" explicitlyNotComplete [src]

def RecourseClock.settledGuard (f : RecourseClock) : Guard :=
  match f.settlement with
  | .satisfied b => b.scope f.supply
  | .notYetSatisfied matter verifiedThrough complete =>
    let contrary := f.notSatisfiedAtReview matter verifiedThrough complete
    if contrary.established then .deny contrary
    else if contrary.premises.any (fun p => p.evidence == .disputed) then
      .fact "Nichterfüllung der konkret maßgeblichen Käuferansprüche ist streitig" .disputed [buyerFulfillmentSource]
    else
      .fact "Eintritt und Zeitpunkt vollständiger Erfüllung der konkret maßgeblichen Käuferansprüche" .unknown [buyerFulfillmentSource]
  | .unknown => .fact "Eintritt und Zeitpunkt vollständiger Erfüllung der konkret maßgeblichen Käuferansprüche" .unknown [buyerFulfillmentSource]
  | .disputed => .fact "Erfüllung der konkret maßgeblichen Käuferansprüche ist streitig" .disputed [buyerFulfillmentSource]

def RecourseClock.minimum (f : RecourseClock) : Option Deadlines.Date :=
  match f.settlement with
  | .satisfied b => after b.event.calendar.day (.months 2)
  | _ => none

def RecourseClock.noExpiryFromFloor (f : RecourseClock) : Guard :=
  let src := buyerFulfillmentSource
  match f.settlement with
  | .notYetSatisfied matter verifiedThrough complete => f.notSatisfiedAtReview matter verifiedThrough complete
  | .satisfied _ => .all [f.settledGuard,
      match f.minimum with
      | some boundary => .check (s!"Zweimonatige Untergrenze nach Käufererfüllung ist noch nicht erreicht ({Deadlines.dateText boundary})")
          (dayBefore f.evaluatedAt.day boundary)
      | none => .fact "Zeitgrenze des Zweimonatsschutzes nach Erfüllung" .unknown [src]]
  | .unknown => .fact "Für die gesetzliche Untergrenze einschlägige Erfüllung der Käuferansprüche" .unknown [src]
  | .disputed => .fact "Erfüllung der Käuferansprüche für die gesetzliche Untergrenze ist streitig" .disputed [src]

def RecourseClock.fixedBoundary (f : RecourseClock) : Option Deadlines.Date := do
  let ordinary ← f.base.boundary
  let floorOfProtection ← f.minimum
  let startBoundary := laterDay ordinary floorOfProtection
  match f.adjustments with
  | .originalDeadlinesApply _ => some startBoundary
  | .assessedFinalBoundary _ _ final _ => some final
  | _ => none

def RecourseClock.exactClockGuard (f : RecourseClock) : Guard := .all [
  f.base.scope f.supply f.claim, f.settledGuard,
  match f.base.boundary, f.minimum, f.adjustments with
  | some _, some _, .originalDeadlinesApply complete =>
    .fact "Keine weitere einschlägige Änderung des konkret verknüpften Verjährungsablaufs"
      complete [buyerFulfillmentSource]
  | some base, some floorOfProtection, .assessedFinalBoundary claim orig final legally => .all [
      .check "Gesonderte Beurteilung erfasst dieselbe Ausgangsfrist, Zweimonatsgrenze und denselben Anspruch"
        (claim == f.claim.id && compare orig (laterDay base floorOfProtection) == .eq && !dayBefore final floorOfProtection),
      .fact "Endgültiger Ablauf nach sonstigen einschlägigen Änderungen ist rechtlich bestimmt" legally [buyerFulfillmentSource]]
  | _, _, .disputed => .fact "Einschlägige weitere Änderung des Verjährungsablaufs ist streitig" .disputed [buyerFulfillmentSource]
  | _, _, _ => .fact "Ausgangsgrenze, Untergrenze und weitere Änderungen der Verjährung müssen zusammengeführt werden"
      .unknown [buyerFulfillmentSource]]

def expenseTwoYearsRule (f : RecourseClock) : Branch String :=
  let src := twoYearSource
  let start := match f.base with | .statutoryExpense d => some d.event.occurrence.atTime | _ => none
  branch "expense-recourse-has-two-year-original-clock" [src] f.claim.id
    (match f.base.boundary with
      | some boundary => s!"Die gesetzliche Zweijahresfrist ab Ablieferung hat als erste Ablaufzeitmarke im Grundfall den {Deadlines.dateText boundary}. Der Zweimonatsschutz bleibt getrennt."
      | none => "Die gesetzliche Zweijahresfrist beginnt mit der zugeordneten Ablieferung der Sache.")
    (.all [f.scope src,
      .check "Bewertet wird der Grundfristsatz zu § 445a Absatz 1" (f.claim.kind == .expenses),
      match f.base with
      | .statutoryExpense d => d.scope f.supply
      | .assessedWarranty _ => .bottom
      | _ => .fact "Rechtlich zugeordnete Ablieferung der Ware für die Grundfrist" .unknown [src]]) start

def buyerFulfillmentFloorRule (f : RecourseClock) : Branch String :=
  let src := buyerFulfillmentSource
  branch "buyer-fulfillment-produces-two-month-minimum" [src] f.claim.id
    (match f.minimum with
      | some boundary => s!"Die gesetzliche Zweimonatsgrenze ab erfüllten Käuferansprüchen liegt am {Deadlines.dateText boundary}. Vorher tritt die Verjährung dieses Lieferantenanspruchs nicht ein."
      | none => "Maßgebliche Zweimonatsgrenze ab Erfüllung der zugeordneten Käuferansprüche.")
    (.all [f.scope src, f.settledGuard,
      match f.minimum with
      | some _ => .top
      | none => .fact "Maßgeblicher Kalendertag der Zweimonatsgrenze" .unknown [src]])
    (match f.settlement with | .satisfied b => some b.event.occurrence.atTime | _ => none)

def recourseLimitResultRule (f : RecourseClock) (expired : Bool) : Branch String :=
  let src := buyerFulfillmentSource
  let original := match f.fixedBoundary with
    | some boundary => .check (s!"Der zusammengeführte Ablauf liegt am {Deadlines.dateText boundary}")
        ((!(dayBefore f.evaluatedAt.day boundary)) == expired)
    | none => .fact "Endgültige rechtliche Ablaufgrenze des bezeichneten Rückgriffsanspruchs" .unknown [src]
  let exact := Guard.all [f.exactClockGuard, original]
  branch (if expired then "recourse-period-ended" else "recourse-period-not-ended") [src] f.claim.id
    (if expired then "Die Verjährungsfrist des konkret zugeordneten Lieferantenanspruchs ist abgelaufen."
     else "Die Verjährungsfrist des konkret zugeordneten Lieferantenanspruchs ist bis zum Bewertungszeitpunkt noch nicht abgelaufen.")
    (.all [f.scope src,
      if expired then .all [exact, .deny f.noExpiryFromFloor] else .any [exact, f.noExpiryFromFloor]])

def furtherRecourseClockRule (f : RecourseClock) : Branch String :=
  let src := furtherClockSource
  branch "analogue-recourse-clock-in-further-trader-supply-link" [src] f.claim.id
    "Die entsprechenden Verjährungsregeln einschließlich des Schutzes nach Käufererfüllung gelten für den konkret bezeichneten Lieferantenanspruch in dieser weiteren Lieferstufe."
    (.all [f.scope src, f.supply.forFurtherLink src])

private def dated (name : String) (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal)
    (d : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let cal : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d, 0⟩
  ⟨⟨name, cal.tick?.getD 0, .yes⟩, cal, .yes⟩

private def record (event : α) : Record α := ⟨some event, .yes⟩
private def absent : Record α := { closed := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def review := dated "Bewertung des Rückgriffs" 2028 10 25
private def atReview := review.occurrence.atTime
private def boughtUpstream := dated "Einkauf beim Lieferanten" 2026 8 1
private def boughtRetail := dated "Weiterverkauf an Endkäufer" 2026 8 4
private def supplyDelivery := dated "Ablieferung an Händler" 2026 8 3
private def riskRetail := dated "Gefahrübergang auf Endkäufer" 2026 8 6
private def upstreamSale : Sale := ⟨"Lieferkauf S", "Lieferant L", "Händler H", "Ware W", boughtUpstream.occurrence, atReview, .yes, .no⟩
private def retailSale : Sale := ⟨"Endkauf R", "Händler H", "Käufer B", "Ware W", boughtRetail.occurrence, atReview, .yes, .no⟩
private def upstreamLaw : StatutoryScope := ⟨upstreamSale, some boughtUpstream, .no, .yes⟩
private def retailLaw : StatutoryScope := ⟨retailSale, some boughtRetail, .yes, .yes⟩
private def defect : DefectCase := ⟨retailLaw, "Konkreter Mangel M", .material, riskRetail.occurrence.atTime,
  .external ⟨retailSale.id, retailSale.thing, "Konkreter Mangel M", riskRetail.occurrence.atTime, .material, .yes⟩⟩
private def matter := Matter.from defect
private def endSale : ChainEnd := ⟨"Kette K", retailSale.id, retailSale.thing,
  boughtRetail.occurrence, atReview, .yes, .yes, .goods .yes .yes⟩
private def link : SupplyLink := ⟨endSale.chain, upstreamLaw, defect, endSale, .immediateSeller, .yes, .yes⟩
private def preceding : SupplyLink := { link with
  endpoint := { endSale with contract := "Späterer Endvertrag Z", finalTransaction := (dated "Kauf auf letzter Lieferstufe" 2026 8 6).occurrence }
  tier := .furtherLink .yes }
private def reviewedCommercial : CommercialReview := ⟨upstreamSale.id, upstreamSale.seller, matter,
  (dated "Rechtlich erhebliche rechtzeitige Absendung an Lieferanten festgestellt" 2026 9 2).occurrence, .rightsReserved, .yes⟩
private def commercial := some reviewedCommercial
private def pledgeDefect : DefectCase := { defect with statutory := { retailLaw with consumerGoodsRulesApply := .no } }
private def goodsOfPledge : PledgeAuction := ⟨pledgeDefect, matter, boughtRetail.occurrence, "Pfand P", .yes, .yes, .yes,
  ⟨absent, absent⟩⟩
private def consumerPledge : PledgeAuction := { goodsOfPledge with defect := defect }
private def concealmentAtAuction : PurchasePriceReductionAndWarranties.SellerConduct := ⟨matter, retailSale.seller, .concealment,
  (dated "Arglistiges Verschweigen des konkreten Mangels" 2026 8 4).occurrence, .yes⟩
private def exemptAuction : PledgeAuction := { goodsOfPledge with sellerConduct := ⟨record concealmentAtAuction, absent⟩ }
private def prior : SupplierRisk := ⟨upstreamSale.id, matter, upstreamSale.buyer, supplyDelivery, .yes, .yes⟩
private def updateFailure : MissingUpdate := ⟨upstreamSale.id, matter,
  (dated "Unterlassene erforderliche Aktualisierung" 2026 8 5).occurrence, .yes⟩
private def olderDefect : RecourseGrounds := ⟨record prior, absent⟩
private def updateBreach : RecourseGrounds := ⟨record { prior with concretelyDefectiveByThen := .no }, record updateFailure⟩
private def retailCost : RetailExpense := ⟨matter, "Aufwand A", retailSale.seller,
  (dated "Zugeordneter Nacherfüllungsaufwand getragen" 2026 9 24).occurrence, .requiredCureExpenses, 12000, "Cent", .yes⟩
private def expense : ExpenseRecourse := ⟨link, retailCost, olderDefect, commercial⟩
private def missingCommercial : ExpenseRecourse := { expense with commercial := none }
private def blockedCommercial : CommercialReview := { reviewedCommercial with outcome := .approvalFictionBlocks }
private def nonConsumerRetail : SupplyLink := { link with
  downstream := { defect with statutory := { retailLaw with consumerGoodsRulesApply := .no } }
  endpoint := { endSale with kind := .goods .no .yes } }
private def returned : RequiredReturn := ⟨matter, retailSale.seller,
  (dated "Rücknahme der konkreten Sache wegen des festgestellten Mangels" 2026 10 15).occurrence, .yes⟩
private def returnPath : RecourseDeadline := ⟨link, record returned, none, commercial⟩
private def reducedAt := dated "Erklärung der Minderung geht Händler zu" 2026 10 5
private def retailerRemedies : PurchaseDefectRemediesAndLimitation.WithdrawalConditions := ⟨⟨defect, .yes⟩, .yes, .yes, .yes, .yes, .no,
  .failedAfterAppropriateDeadline (dated "Rechtlich maßgeblicher Fristablauf" 2026 10 2).occurrence .yes⟩
private def buyerReduction : Reduction := ⟨retailerRemedies, ⟨[retailSale.buyer], [retailSale.seller], .yes⟩, "Minderung G", reducedAt,
  [⟨matter, "Minderung G", retailSale.buyer, retailSale.seller, reducedAt.occurrence, .yes⟩], .yes, .yes, .lawfullyUnobstructed .yes⟩
private def reductionPath : RecourseDeadline := ⟨link, absent, some buyerReduction, commercial⟩

private def delivered : SupplierDelivery := ⟨upstreamSale.id, upstreamSale.thing, upstreamSale.buyer, supplyDelivery, .yes⟩
private def directClaim : RecourseClaim := ⟨"Konkreter Aufwendungsersatzanspruch Q", upstreamSale.id, matter, .expenses, .yes⟩
private def fulfilled : BuyerFulfillment := ⟨matter, retailSale.buyer, retailSale.seller,
  dated "Vollständige Erfüllung der Käuferansprüche" 2028 9 10, .yes⟩
private def clock : RecourseClock := ⟨link, directClaim, .statutoryExpense delivered, .satisfied fulfilled, review.calendar,
  .originalDeadlinesApply .yes⟩
private def unsettled : RecourseClock := { clock with settlement := .notYetSatisfied matter atReview .yes }
private def allegedNotSettled (evidence : Evidence) : RecourseClock :=
  { clock with settlement := .notYetSatisfied matter atReview evidence }
private def supplierWarrantyClaim : RecourseClaim := ⟨"Konkreter Gewährleistungsanspruch U", upstreamSale.id, matter, .supplierWarranty, .yes⟩
private def upstreamDefect : DefectCase := { defect with
  statutory := upstreamLaw
  reference := supplyDelivery.occurrence.atTime
  basis := .external ⟨upstreamSale.id, upstreamSale.thing, defect.defect, supplyDelivery.occurrence.atTime, .material, .yes⟩ }
private def upstreamWarrantyClock : PurchaseDefectRemediesAndLimitation.LimitationCase := ⟨upstreamDefect,
  ⟨supplierWarrantyClaim.id, upstreamSale.id, upstreamDefect.defect, .cure, .yes⟩, .ordinary .yes,
  some ⟨supplyDelivery, upstreamSale.id, upstreamSale.thing, .deliveredGoods, .yes⟩, .no, none, .unknown,
  .originalBoundaryApplies .yes, review.calendar⟩
private def warrantyClock : RecourseClock := { clock with claim := supplierWarrantyClaim, base := .assessedWarranty upstreamWarrantyClock }
private def withAssessment (f : SupplyLink) (asOf : Tick) : SupplyLink := { f with
  upstream := { f.upstream with sale := { f.upstream.sale with asOf := asOf } }
  downstream := { f.downstream with statutory := { f.downstream.statutory with sale := { f.downstream.statutory.sale with asOf := asOf } } }
  endpoint := { f.endpoint with assessment := asOf } }
private def firstAfterFloor := dated "Erster Tag nach § 445b Abs. 2" 2028 11 11
private def atBoundary : RecourseClock := { clock with
  supply := withAssessment link firstAfterFloor.occurrence.atTime
  evaluatedAt := firstAfterFloor.calendar }
private def longerBase : RecourseClock := { clock with settlement := .satisfied { fulfilled with
  event := dated "Frühe Erfüllung der Käuferansprüche" 2027 1 4 } }
private def digitalEnd : ChainEnd := { endSale with contract := "Digitale Bereitstellung D", kind := .consumerDigitalProduct .yes }
private def digitalInterface : DigitalRecourseLink := ⟨endSale.chain, digitalEnd.contract, digitalEnd.thing,
  "Vertriebsvereinbarung DD", atReview, .yes⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem pledgeAuctionAndSupplierCostCases :
    (auctionDefectRightsLimitedRule goodsOfPledge).supported = true ∧
    (auctionDefectRightsLimitedRule consumerPledge).guard.established false = true ∧
    (consumerAuctionExemptionRule consumerPledge).supported = true ∧
    (consumerAuctionExemptionRule { consumerPledge with defect := { defect with basis := .unknown } }).supported = true ∧
    (auctionDefectRightsLimitedRule { goodsOfPledge with describedAsPledge := .no }).guard.established false = true ∧
    (auctionDefectExceptionRule exemptAuction).supported = true ∧
    (auctionDefectRightsLimitedRule exemptAuction).guard.established false = true ∧
    (priorDefectGroundRule link olderDefect).supported = true ∧
    (expensesRecourseRule expense).supported = true ∧
    (expensesRecourseRule { expense with grounds := updateBreach }).supported = true ∧
    (missedUpdateGroundRule link updateBreach).supported = true ∧
    (expensesRecourseRule { expense with supply := { link with newlyManufacturedWhenResold := .no } }).guard.established false = true ∧
    (expensesRecourseRule { expense with expense := { retailCost with kind := .consumerAdvance } }).supported = true ∧
    (expensesRecourseRule { expense with expense := { retailCost with kind := .consumerAdvance }, supply := nonConsumerRetail }).guard.established false = true := by decide

set_option maxHeartbeats 4600000 in
set_option maxRecDepth 8192 in
theorem actualConsumerEventsAndCommercialCases :
    (recourseNoDeadlineRule returnPath true).supported = true ∧
    (recourseNoDeadlineRule { returnPath with actualReturn := record { returned with dueToDefectAndLegallyRequired := .no } } true).guard.established false = true ∧
    (recourseNoDeadlineRule reductionPath false).eventAt = some reducedAt.occurrence.atTime ∧
    isOpen (recourseNoDeadlineRule { reductionPath with reduction := none } false) = true ∧
    (furtherRecourseRule { expense with supply := preceding } { returnPath with supply := preceding }).supported = true ∧
    (furtherRecourseRule expense returnPath).guard.established false = true ∧
    (furtherRecourseRule { expense with supply := { preceding with tier := .furtherLink .no } } returnPath).guard.established false = true ∧
    (commercialNoticeRule link commercial true).supported = true ∧
    (commercialNoticeRule link (some blockedCommercial) false).supported = true ∧
    (expensesRecourseRule { expense with commercial := some blockedCommercial }).guard.established false = true ∧
    isOpen (expensesRecourseRule missingCommercial) = true := by decide

private def dateIs (expected : DatedOccurrence) (actual : Option Deadlines.Date) : Bool :=
  match actual with | some day => compare day expected.calendar.day == .eq | none => false

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 8192 in
theorem recourseLimitationAndTwoMonthFloorCases :
    (expenseTwoYearsRule clock).eventAt = some supplyDelivery.occurrence.atTime ∧
    dateIs (dated "Erste Zweijahresgrenze" 2028 8 4) clock.base.boundary = true ∧
    (buyerFulfillmentFloorRule clock).eventAt = some fulfilled.event.occurrence.atTime ∧
    dateIs firstAfterFloor clock.fixedBoundary = true ∧
    (recourseLimitResultRule clock false).supported = true ∧
    (recourseLimitResultRule atBoundary true).supported = true ∧
    (recourseLimitResultRule unsettled false).supported = true ∧
    (recourseLimitResultRule unsettled true).guard.established false = true ∧
    isOpen (buyerFulfillmentFloorRule (allegedNotSettled .unknown)) = true ∧
    isOpen (recourseLimitResultRule (allegedNotSettled .unknown) true) = true ∧
    isOpen (recourseLimitResultRule (allegedNotSettled .unknown) false) = true ∧
    isOpen (recourseLimitResultRule (allegedNotSettled .disputed) true) = true ∧
    isOpen (recourseLimitResultRule (allegedNotSettled .disputed) false) = true ∧
    ((recourseLimitResultRule (allegedNotSettled .disputed) true).guard.gaps.any
      (fun p => p.evidence == .disputed)) = true ∧
    isOpen (recourseLimitResultRule { unsettled with settlement := .notYetSatisfied matter (atReview - 1) .yes } true) = true ∧
    (recourseLimitResultRule warrantyClock false).supported = true ∧
    (buyerFulfillmentFloorRule warrantyClock).supported = true ∧
    dateIs (dated "Späterer Ablieferungsablauf bleibt bestehen" 2028 8 4) longerBase.fixedBoundary = true ∧
    isOpen (recourseLimitResultRule { clock with settlement := .unknown } true) = true ∧
    (furtherRecourseClockRule { clock with supply := preceding }).supported = true ∧
    (furtherRecourseClockRule { clock with supply := { preceding with tier := .furtherLink .no } }).guard.established false = true := by decide

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem digitalEndContractDisplacesOnlyTheAssignedGoodsRoute :
    (digitalGoodsRecourseExcludedRule digitalEnd).supported = true ∧
    (digitalSubstituteRegimeRule digitalEnd).supported = true ∧
    (expensesRecourseRule { expense with supply := { link with endpoint := digitalEnd } }).guard.established false = true ∧
    (digitalGoodsRecourseExcludedRule endSale).guard.established false = true ∧
    (consumerGoodsRecourseInterfaceRule endSale).supported = true ∧
    (consumerGoodsRecourseInterfaceRule { endSale with kind := .goods .no .yes }).guard.established false = true ∧
    (digitalProviderGroundCheckedRule digitalEnd digitalInterface).supported = true ∧
    (digitalProviderGroundCheckedRule digitalEnd { digitalInterface with contract := "Fremder Vertrag" }).guard.established false = true ∧
    isOpen (digitalProviderGroundCheckedRule digitalEnd { digitalInterface with legalRequirementsEstablished := .unknown }) = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (asOf : Tick := atReview) (issues : List String := []) : PackageCase :=
  ⟨"LR-" ++ id, description, findings, some asOf, [], issues⟩

private def recourseCases : List PackageCase := [
  demo "PFAENDLICHER-VERKAUF-OHNE-AUSNAHME" "Die Sache wird wegen des konkreten Pfandrechts öffentlich als Pfand versteigert. Beide Verkäuferausnahmen sind fallbezogen ausdrücklich ausgeschlossen."
    [auctionDefectRightsLimitedRule goodsOfPledge],
  demo "VERSTEIGERUNG-OHNE-BEZEICHNUNG-ALS-PFAND" "Allein der öffentliche Verkauf ist nachgewiesen. Die Sache wurde dort ausdrücklich nicht als Pfand bezeichnet."
    [auctionDefectRightsLimitedRule { goodsOfPledge with describedAsPledge := .no }],
  demo "PFAENDLICHER-VERKAUF-VERBRAUCHER-445-AUSGENOMMEN" "Der Verkauf des Pfands ist im konkreten Fall rechtlich als Verbrauchsgüterkauf innerhalb des einschlägigen Untertitels eingeordnet."
    [auctionDefectRightsLimitedRule consumerPledge, consumerAuctionExemptionRule consumerPledge],
  demo "PFAENDLICHER-VERKAUF-ARGLIST" "Beim öffentlichen Pfandverkauf hat der Verkäufer gerade den geltend gemachten Mangel arglistig verschwiegen."
    [auctionDefectRightsLimitedRule exemptAuction, auctionDefectExceptionRule exemptAuction],
  demo "PFAENDLICHER-VERKAUF-GARANTIE" "Beim ausdrücklich bezeichneten öffentlichen Pfandverkauf hat der Verkäufer eine den konkreten Mangel erfassende Beschaffenheitsgarantie übernommen."
    [auctionDefectExceptionRule { goodsOfPledge with sellerConduct := ⟨absent, record { concealmentAtAuction with kind := .conditionGuarantee }⟩ }],
  demo "NOTWENDIGER-AUFWAND-BEI-FRUEHEM-MANGEL" "Der Verkäufer einer neu hergestellten Sache hat nachweislich zugeordnete Nacherfüllungskosten getragen. Der Mangel bestand bereits beim Gefahrübergang auf diesen Verkäufer."
    [expensesRecourseRule expense, priorDefectGroundRule link olderDefect],
  demo "AUFWAND-BEI-KAUSALER-AKTUALISIERUNGSVERLETZUNG" "Bei Gefahrübergang auf den Verkäufer bestand der Mangel ausdrücklich noch nicht. Anschließend verursacht die festgestellte Verletzung des einschlägigen § 475b Abs. 4 gerade den späteren Mangel."
    [expensesRecourseRule { expense with grounds := updateBreach }, missedUpdateGroundRule link updateBreach,
      priorDefectGroundRule link updateBreach],
  demo "KAUSALITAET-AKTUALISIERUNG-OFFEN" "Eine mögliche Pflichtverletzung wird der Ware zugeordnet. Ihre Kausalität für den konkreten Mangel ist nicht festgestellt."
    [expensesRecourseRule { expense with grounds := { updateBreach with updates := record { updateFailure with applicable475bPara4AndCausal := .unknown } } }],
  demo "AUFWAND-EINBAU" "Für die Nacherfüllung ist ein nach § 439 Abs. 3 rechtlich zugeordneter Einbauaufwand entstanden."
    [expensesRecourseRule { expense with expense := { retailCost with kind := .requiredFittingExpenses } }],
  demo "AUFWAND-RUECKNAHME" "Die bezeichneten Rücknahmekosten nach § 439 Abs. 6 Satz 2 wurden als Aufwand der qualifizierten Nachlieferung rechtlich festgestellt."
    [expensesRecourseRule { expense with expense := { retailCost with kind := .sellerTakebackCosts } }],
  demo "AUFWAND-VERBRAUCHERVORSCHUSS" "Der Verkäufer schuldete in demselben fortgeführten Verbrauchsgüterkauf den konkret zugeordneten Vorschuss nach § 475 Abs. 5."
    [expensesRecourseRule { expense with expense := { retailCost with kind := .consumerAdvance } }],
  demo "VORSCHUSS-KEIN-VERBRAUCHSGUETERKAUF" "Der konkret geprüfte Weiterverkauf war kein Verbrauchsgüterkauf. Die Aufwandsart ist als besonderer Verbrauchervorschuss angegeben."
    [expensesRecourseRule { expense with expense := { retailCost with kind := .consumerAdvance }, supply := nonConsumerRetail }],
  demo "WARE-NICHT-NEU-HERGESTELLT" "Der konkret geprüfte Kauf betrifft eine rechtlich nicht neu hergestellte Sache."
    [expensesRecourseRule { expense with supply := { link with newlyManufacturedWhenResold := .no } }],
  demo "FREMDER-LIEFERANTENKAUF" "Die Akte zum angeblichen Lieferantenkauf verzeichnet eine andere Ware."
    [expensesRecourseRule { expense with supply := { link with upstream := { upstreamLaw with sale := { upstreamSale with thing := "Andere Ware F" } } } }],
  demo "RUECKNAHME-RECHTLICH-GEBOTEN" "Die konkrete Ware musste als Folge desselben Mangels rechtlich zurückgenommen werden und wurde tatsächlich zurückgenommen."
    [recourseNoDeadlineRule returnPath true],
  demo "FREIWILLIGE-RUECKNAHME" "Die Ware wurde aus Kulanz zurückgenommen. Gerade diese Rücknahme war ausdrücklich nicht rechtlich geboten."
    [recourseNoDeadlineRule { returnPath with actualReturn := record { returned with dueToDefectAndLegallyRequired := .no } } true],
  demo "TATSAECHLICH-AUSGEUEBTE-MINDERUNG" "Der Endkäufer hat die Minderung wegen desselben Mangels rechtswirksam ausgeübt. Der Befund zur Frist zählt den Zeitpunkt der konkreten Minderung."
    [recourseNoDeadlineRule reductionPath false],
  demo "MINDERUNG-AUSUEBUNG-OFFEN" "Ein Kompensationswunsch ist bekannt. Ob die Minderung wirksam ausgeübt wurde, ist nicht festgestellt."
    [recourseNoDeadlineRule { reductionPath with reduction := none } false],
  demo "ANALOGE-STUFE-UNTERNEHMER" "Auf der konkret zugeordneten vorgelagerten Stufe ist der Rückgriffsschuldner Unternehmer. Aufwand und notwendige Rücknahme betreffen diese Stufe."
    [furtherRecourseRule { expense with supply := preceding } { returnPath with supply := preceding }],
  demo "ANALOGE-STUFE-SCHULDNER-KEIN-UNTERNEHMER" "Der Schuldner der weiteren Lieferstufe ist rechtlich ausdrücklich kein Unternehmer."
    [furtherRecourseRule { expense with supply := { preceding with tier := .furtherLink .no } } returnPath],
  demo "HGB-ANZEIGE-WAHRT-RECHTE" "Der geprüfte § 377 HGB lässt die kaufrechtlichen Rechte in diesem Handelsgeschäft wegen der rechtzeitig abgesandten konkreten Anzeige bestehen."
    [commercialNoticeRule link commercial true],
  demo "HGB-GENEHMIGUNGSFOLGE" "Wegen einer nach § 377 HGB rechtlich beachtlichen Unterlassung greift die konkret zugeordnete Genehmigungsfolge ein."
    [commercialNoticeRule link (some blockedCommercial) false,
      expensesRecourseRule { expense with commercial := some blockedCommercial }],
  demo "HGB-EINSCHLAEGIGKEIT-OFFEN" "Die Lieferantenakte enthält keine vollständige Prüfung des § 377 HGB. Die handelsrechtliche Wirkung bleibt als ausdrückliche Voraussetzung offen."
    [commercialNoticeRule link none true, expensesRecourseRule missingCommercial]]

private def clockCases : List PackageCase := [
  demo "ZWEI-JAHRE-AB-ABLIEFERUNG-AN-VERKAEUFER" "Ablieferung an den Verkäufer erfolgte am 3. August 2026. Die Frist des konkreten Aufwendungsersatzanspruchs beginnt erst mit genau diesem Ereignis."
    [expenseTwoYearsRule clock],
  demo "ZWEI-MONATE-NACH-ERFUELLUNG" "Käuferansprüche wurden am 10. September 2028 vollständig erfüllt. Trotz früheren Auslaufs der Zweijahresfrist liegt der Bewertungstag 25. Oktober innerhalb des Zweimonatsschutzes."
    [buyerFulfillmentFloorRule clock, recourseLimitResultRule clock false],
  demo "ERSTER-TAG-NACH-ZWEIMONATSSCHUTZ" "Die Grundfrist ist bereits abgelaufen. Nun ist bei vollständiger, zeitlich zugeordneter Erfüllung auch die spätere Untergrenze am 11. November 2028 erreicht."
    [recourseLimitResultRule atBoundary true] firstAfterFloor.occurrence.atTime,
  demo "KAUEFERANSPRUCH-NOCH-NICHT-ERFUELLT" "Bis zum Bewertungszeitpunkt ist positiv belegt, dass die konkret maßgeblichen Käuferansprüche weiterhin nicht vollständig erfüllt sind."
    [recourseLimitResultRule unsettled false, recourseLimitResultRule unsettled true],
  demo "NICHTERFUELLUNG-NACH-GRUNDFRIST-UNBELEGT" "Nach Ablauf der Zweijahresgrenze enthält die Akte eine unbelegte Behauptung, die Käuferansprüche seien bis zum Bewertungstag unerfüllt. Der endgültige Friststatus bleibt in beide Richtungen offen."
    [expenseTwoYearsRule (allegedNotSettled .unknown), buyerFulfillmentFloorRule (allegedNotSettled .unknown),
      recourseLimitResultRule (allegedNotSettled .unknown) true, recourseLimitResultRule (allegedNotSettled .unknown) false],
  demo "NICHTERFUELLUNG-NACH-GRUNDFRIST-STREITIG" "Nach Ablauf der Zweijahresgrenze ist das Ausbleiben der Erfüllung für genau diese Käuferansprüche streitig. Der Streit bleibt bei beiden möglichen Fristständen sichtbar."
    [recourseLimitResultRule (allegedNotSettled .disputed) true, recourseLimitResultRule (allegedNotSettled .disputed) false],
  demo "KAUEFERANSPRUCH-ERFUELLUNG-OFFEN" "Die Zweijahresgrenze ist bekannt. Erfüllung der Käuferansprüche und damit die mögliche Untergrenze sind nicht vollständig bestimmt."
    [buyerFulfillmentFloorRule { clock with settlement := .unknown }, recourseLimitResultRule { clock with settlement := .unknown } true],
  demo "LAENGERE-GRUNDFRIST-BLEIBT-BESTEHEN" "Bei früher Erfüllung der Käuferansprüche liegt das Zweimonatsminimum vor dem Ablauf der Zweijahresfrist. Die spätere gesetzliche Grundgrenze bleibt maßgeblich."
    [buyerFulfillmentFloorRule longerBase, expenseTwoYearsRule longerBase, recourseLimitResultRule longerBase true],
  demo "UNTERGRENZE-AUCH-FUER-437-ANSPRUCH" "Es geht um den gesondert nach § 438 ermittelten Nacherfüllungsanspruch des Verkäufers gegen seinen Lieferanten. Der Zweimonatsschutz wird auch auf diesen konkreten Anspruch angewandt."
    [buyerFulfillmentFloorRule warrantyClock, recourseLimitResultRule warrantyClock false],
  demo "VERJAEHRUNGSVORSCHRIFTEN-WEITERE-STUFE" "Die weitere Lieferstufe betrifft dieselbe neu hergestellte Sache und einen rechtlich eingeordneten Unternehmer als Schuldner."
    [furtherRecourseClockRule { clock with supply := preceding }],
  demo "VERJAEHRUNGSVORSCHRIFTEN-WEITERE-STUFE-NICHTERFASST" "Auf der vorgelagerten Stufe ist der konkret geprüfte Schuldner ausdrücklich kein Unternehmer."
    [furtherRecourseClockRule { clock with supply := { preceding with tier := .furtherLink .no } }]]

private def digitalCases : List PackageCase := [
  demo "LETZTER-VERTRAG-DIGITALES-PRODUKT" "Der Endvertrag der konkret bezeichneten Kette ist für genau diese Leistung ein rechtlich eingeordneter Verbrauchervertrag über Bereitstellung digitaler Produkte."
    [digitalGoodsRecourseExcludedRule digitalEnd, digitalSubstituteRegimeRule digitalEnd,
      expensesRecourseRule { expense with supply := { link with endpoint := digitalEnd } }],
  demo "WARE-MIT-DIGITALEN-ELEMENTEN" "Das konkret geprüfte Endgeschäft ist rechtlich ein Verbrauchsgüterkauf über die Ware, auch wenn Teile digitale Elemente verwenden."
    [digitalGoodsRecourseExcludedRule endSale, consumerGoodsRecourseInterfaceRule endSale, expensesRecourseRule expense],
  demo "DIGITALREGRESS-ZUGEORDNETER-ANSCHLUSS" "Die tatbestandliche Prüfung des Anspruchs nach § 327u ist für genau den Endvertrag und den dazu gehörenden vorgelagerten Bereitstellungsvertrag vorgegeben."
    [digitalProviderGroundCheckedRule digitalEnd digitalInterface],
  demo "DIGITALREGRESS-ZUGEORDNETER-ANSPRUCH-OFFEN" "Der Wechsel des Regelungsbereichs ist belegt. Ob die eigenen gesetzlichen Voraussetzungen beim digitalen Vertriebspartner erfüllt sind, bleibt offen."
    [digitalSubstituteRegimeRule digitalEnd,
      digitalProviderGroundCheckedRule digitalEnd { digitalInterface with legalRequirementsEstablished := .unknown }],
  demo "LETZTER-VERTRAG-RECHTLICH-OFFEN" "Ob die zugeordnete Endleistung kaufrechtlich oder als selbständige digitale Bereitstellung zu beurteilen ist, bleibt ausdrücklich offen."
    [digitalGoodsRecourseExcludedRule { digitalEnd with kind := .unknown }]]

def package : Package := {
  id := "purchase-supplier-recourse"
  title := "Pfandverkauf und Lieferantenrückgriff (§§ 445–445c BGB)"
  cases := recourseCases ++ clockCases ++ digitalCases
}

end GermanLegalLean.BGB.PurchaseSupplierRecourse
