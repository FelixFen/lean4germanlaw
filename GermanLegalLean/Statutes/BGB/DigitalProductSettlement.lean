import GermanLegalLean.Statutes.BGB.DigitalProductDefectRemedies
import GermanLegalLean.Statutes.BGB.PerformanceDetermination

namespace GermanLegalLean.BGB.DigitalProductSettlement

open DigitalProductScope (Duty UnitRef ConsumerNotice)

abbrev SupplyContext := DigitalProductScope.Context
open DigitalProductConformity (Interval)
open DigitalProductDefectRemedies (EndingAssessment EndingExtent CaseContext)
open PerformanceBreach (Occurrence Record)
open PerformanceDetermination (ExactAmount)

abbrev reductionDeclarationId := "bgb.327n.1.1.reduction-declaration"
abbrev minorExceptionId := "bgb.327n.1.2.minor-defect-still-allows-reduction"
abbrev reductionFormId := "bgb.327n.1.3.corresponding-declaration-and-parties"
abbrev valuationId := "bgb.327n.2.1.objective-ratio-at-provision"
abbrev proportionalId := "bgb.327n.2.2.reduction-only-for-defective-period"
abbrev estimateId := "bgb.327n.3.1.estimate-if-required"
abbrev excessId := "bgb.327n.4.1.refund-excess"
abbrev refundPromptId := "bgb.327n.4.2.refund-promptly"
abbrev refundLimitId := "bgb.327n.4.2.refund-within-fourteen-days"
abbrev refundAnchorId := "bgb.327n.4.3.period-starts-at-receipt"
abbrev paymentMeansId := "bgb.327n.4.4.original-means-or-free-express-agreement"
abbrev refundCostsId := "bgb.327n.4.5.no-recovery-of-refund-costs"
abbrev terminationDeclarationId := "bgb.327o.1.1.termination-declaration"
abbrev terminationPartiesId := "bgb.327o.1.2.exercise-by-and-against-all"
abbrev refundEndingId := "bgb.327o.2.1.refund-of-payments"
abbrev futurePriceId := "bgb.327o.2.2.price-claim-for-discharged-performance"
abbrev pastPriceId := "bgb.327o.3.1.price-claim-for-defective-past-period"
abbrev refundPastId := "bgb.327o.3.2.refund-of-defective-past-period"
abbrev analogousRefundId := "bgb.327o.4.1.analogous-refund-modalities"
abbrev carrierReturnId := "bgb.327o.5.1.prompt-return-on-timely-demand"
abbrev carrierCostsId := "bgb.327o.5.2.trader-pays-return-costs"
abbrev reciprocalReturnId := "bgb.327o.5.3.concurrent-carrier-return-and-costs"
abbrev stopConsumerUseId := "bgb.327p.1.1.no-further-use-or-sharing"
abbrev blockUseId := "bgb.327p.1.2.trader-can-prevent-product-use"
abbrev preserveAccessId := "bgb.327p.1.3.preserve-right-to-content"
abbrev stopTraderUseId := "bgb.327p.2.1.no-further-use-of-consumer-content"
abbrev isolatedContentId := "bgb.327p.2.2.1.no-use-outside-product-context"
abbrev useOnlyContentId := "bgb.327p.2.2.2.related-exclusively-to-consumer-use"
abbrev aggregatedContentId := "bgb.327p.2.2.3.inseparable-or-disproportionate-aggregation"
abbrev jointContentId := "bgb.327p.2.2.4.joint-creation-and-other-consumer-use"
abbrev contentDemandId := "bgb.327p.3.1.supply-content-on-request"
abbrev limitedContentId := "bgb.327p.3.2.content-exceptions-one-to-three"
abbrev contentDeliveryId := "bgb.327p.3.3.free-unhindered-timely-and-readable"

private def premise (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def identified (label : String) (id : String) : Guard := .check label !id.isEmpty
private def finding (id subject outcome : String) (sources : List String) (qualifies : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, qualifies, if qualifies.established then time else none⟩

inductive EndingOrigin where
  | defect | omission | wholeDamagesForOmission | traderRecoveryForDefect | absent | openRecord
  deriving BEq, Repr

structure EndingAnchor where
  event : Occurrence
  unit : UnitRef
  extent : EndingExtent
  deriving Repr

structure DeclarationParties where
  representedConsumers : List String
  affectedTraders : List String
  allConsumersExercise : Evidence := .unknown
  allTradersAddressed : Evidence := .unknown
  ceasedForOneBeneficiary : Evidence := .unknown
  deriving Repr

def DeclarationParties.applies (p : DeclarationParties) (c : SupplyContext) (source : String) : Guard :=
  .all [.check "Die Akte nennt jedenfalls den tatsächlichen Verbraucher und Unternehmer"
      (p.representedConsumers.contains c.contract.customer && p.affectedTraders.contains c.contract.business),
    premise source "Alle im Fall berechtigten Beteiligten haben ausgeübt" p.allConsumersExercise,
    premise source "Die Ausübung erfolgte gegenüber allen im Fall erforderlichen Beteiligten" p.allTradersAddressed,
    .deny (premise source "Das Recht ist für mindestens einen der Berechtigten erloschen" p.ceasedForOneBeneficiary)]

structure TerminationFacts where
  remedies : EndingAssessment
  omission : Option DigitalProductScope.Facts := none
  origin : EndingOrigin := .openRecord
  endingParties : Option DeclarationParties := none
  deriving Repr

def TerminationFacts.caseContext (f : TerminationFacts) : CaseContext := f.remedies.facts.ctx

def TerminationFacts.context (f : TerminationFacts) : SupplyContext := f.caseContext.quality.context

def TerminationFacts.duty (f : TerminationFacts) : Duty := f.caseContext.quality.duty

def TerminationFacts.now (f : TerminationFacts) : Tick := f.context.asOf

def TerminationFacts.unit (f : TerminationFacts) : UnitRef := f.duty.ref

def TerminationFacts.sameContract (f : TerminationFacts) (other : DigitalProductScope.Facts) : Guard :=
  .check "Nichtbereitstellungsakte und Abwicklungsakte betreffen dieselbe Pflicht, denselben Vertrag und dieselben Parteien"
    (other.duty.ref == f.unit && other.context.contract.id == f.context.contract.id &&
      other.context.product.id == f.context.product.id && other.context.contract.customer == f.context.contract.customer &&
      other.context.contract.business == f.context.contract.business && other.context.contract.atTime == f.context.contract.atTime &&
      other.context.asOf == f.now && other.context.price == f.context.price)

def TerminationFacts.anchor (f : TerminationFacts) : Option EndingAnchor :=
  match f.origin with
  | .defect => f.remedies.facts.termination.selected.map fun action =>
      ⟨action.declaration.notice.event, f.unit, action.extent⟩
  | .omission => f.omission.bind (·.termination.selected.map fun action =>
      ⟨action.notice.event, f.unit, .digitalComponent⟩)
  | .wholeDamagesForOmission => f.omission.bind (·.compensation.wholePerformanceClaim.selected.map fun action =>
      ⟨action.event, f.unit, .digitalComponent⟩)
  | .traderRecoveryForDefect => f.remedies.facts.compensation.claimed.selected.map fun action =>
      ⟨action.notice.event, f.unit, .digitalComponent⟩
  | .absent | .openRecord => none

def TerminationFacts.parties (f : TerminationFacts) : Guard :=
  match f.endingParties with
  | some p => p.applies f.context terminationPartiesId
  | none => unresolved terminationPartiesId "Alle zur Beendigung notwendigen Beteiligten und Fortbestand ihres Gestaltungsrechts"

def TerminationFacts.cause (f : TerminationFacts) : Guard :=
  match f.origin with
  | .defect => .all [f.remedies.effective, f.parties]
  | .omission => match f.omission with
      | some supply => .all [f.sameContract supply, f.duty.scope f.context, supply.terminationEffective, f.parties]
      | none => unresolved terminationDeclarationId "Zugeordnete Nichtbereitstellungsakte"
  | .wholeDamagesForOmission => match f.omission with
      | some supply => .all [f.sameContract supply, f.duty.scope f.context, supply.wholePerformanceDamagesDemanded]
      | none => unresolved terminationDeclarationId "Bezeichnetes Verlangen von Schadensersatz statt der gesamten Leistung bei Nichtbereitstellung"
  | .traderRecoveryForDefect => f.remedies.facts.restitutionInPlaceOfWholePerformance
  | .absent => premise terminationDeclarationId "Vollständig erfasste Akte ohne Abwicklungsgrund" .no
  | .openRecord => unresolved terminationDeclarationId "Grund und Reichweite der Abwicklung"

def TerminationFacts.basedOn (f : TerminationFacts) (label : String) : Guard :=
  .all [f.cause, match f.anchor with
    | some anchor => .all [identified "Abwicklungsbegründende Erklärung ist bezeichnet" anchor.event.name,
        anchor.event.observed f.now label [terminationDeclarationId],
        .check "Abwicklungsgrund gehört zu diesem Vertrag und Produkt" (anchor.unit == f.unit)]
    | none => unresolved terminationDeclarationId "Konkrete abwicklungsbegründende Erklärung oder konkreter Zugang"]

def TerminationFacts.ends (f : TerminationFacts) : Guard :=
  match f.origin with
  | .defect | .omission => f.basedOn "Beendigungserklärung"
  | .openRecord => unresolved terminationDeclarationId "Wirksame Beendigung in derzeit offener Abwicklungsakte"
  | _ => .bottom

def TerminationFacts.fullSettlement (f : TerminationFacts) : Guard :=
  .all [.check "Rechtsgrund kann die allgemeine Abwicklung in diesem Umfang auslösen" (f.origin != .traderRecoveryForDefect),
    f.basedOn "Abwicklungsbegründende Erklärung"]

def TerminationFacts.withAnchor (f : TerminationFacts) (source : String) (k : EndingAnchor → Guard) : Guard :=
  match f.anchor with
  | some anchor => k anchor
  | none => unresolved source "Abwicklungsanker und Umfang"

def TerminationFacts.covers (f : TerminationFacts) (unit : UnitRef) (withinWholeExtent : Evidence)
    (anchor : EndingAnchor) (source : String) : Guard :=
  .all [unit.identified, .check "Abzuwickelnde Position gehört zu demselben Vertrag" (anchor.unit.contract == unit.contract),
    if unit == f.unit then .top else match anchor.extent with
    | .digitalComponent => .bottom
    | .wholeBundle | .wholeLinkedContract => premise source "Die Position ist in den wirksam beendeten erweiterten Vertragsumfang einbezogen"
        withinWholeExtent]

structure ReductionDeclaration where
  notice : ConsumerNotice
  defect : String
  expressesDecisionToReducePrice : Evidence := .unknown
  parties : DeclarationParties
  deriving Repr

inductive PriorAdjustmentKind where
  | termination | damagesInsteadOfPerformance | otherReduction
  deriving BEq, Repr

structure PriorAdjustment where
  event : Occurrence
  unit : UnitRef
  kind : PriorAdjustmentKind
  effectiveAndIncompatibleInThisExtent : Evidence := .unknown
  deriving Repr

def PriorAdjustment.beforeDeclaration (p : PriorAdjustment) (f : TerminationFacts) (atTime : Tick) : Guard :=
  .all [.check "Früherer Gestaltungsakt gehört zur gleichen Einzelpflicht" (p.unit == f.unit),
    .check "Abweichender Akt war vor oder am Zugang der Minderung wirksam" (p.event.atTime ≤ atTime),
    p.event.observed f.now "Frühere Rechtsausübung" [reductionDeclarationId],
    premise reductionDeclarationId "Dieser tatsächlich wirksame Gestaltungsakt sperrt die spätere Minderung im selben Umfang"
      p.effectiveAndIncompatibleInThisExtent]

structure ReductionFacts where
  declaration : Record ReductionDeclaration := {}
  incompatibleActs : Record PriorAdjustment := {}
  deriving Repr

def ReductionFacts.parties (r : ReductionFacts) (f : TerminationFacts) : Guard :=
  r.declaration.guard "Erforderliche Beteiligung an der Minderung" [reductionFormId] (fun d =>
    .all [d.notice.received f.context f.duty f.now reductionFormId,
      d.parties.applies f.context reductionFormId])

def ReductionFacts.effective (r : ReductionFacts) (f : TerminationFacts) : Guard :=
  r.declaration.guard "Wirksame Minderungserklärung des Verbrauchers" [reductionDeclarationId, reductionFormId] (fun d =>
    let t := d.notice.event.atTime
    let priorEnding := .all [f.fullSettlement, f.withAnchor reductionDeclarationId fun anchor =>
      .check "Abwicklungsgrund liegt bereits bei Zugang der Minderung vor" (anchor.event.atTime ≤ t)]
    .all [d.notice.received f.context f.duty f.now reductionDeclarationId,
      .check "Ausübung betrifft den in der Akte bezeichneten Mangel" (d.defect == f.caseContext.defect.label),
      premise reductionDeclarationId "Der Verbraucher hat seine Entscheidung zur Preisminderung erklärt" d.expressesDecisionToReducePrice,
      d.parties.applies f.context reductionFormId,
      f.remedies.facts.priceReductionRightAt t,
      .deny priorEnding,
      .deny (r.incompatibleActs.guard "Früherer inkompatibler Gestaltungsakt" [reductionDeclarationId]
        (fun earlier => earlier.beforeDeclaration f t))])

private def encloses (outer inner : Interval) : Bool :=
  outer.starts ≤ inner.starts && inner.endsBefore ≤ outer.endsBefore

private def periodLength (p : Interval) : Nat := p.endsBefore - p.starts

structure DefectiveSpan where
  unit : UnitRef
  interval : Interval
  qualifiesForThisReduction : Evidence := .unknown
  deriving Repr

structure PricePeriod where
  span : Interval
  defectiveSpans : List DefectiveSpan
  spansComplete : Evidence := .unknown
  uniformLegalTimeWeight : Evidence := .unknown
  deriving Repr

private def nonOverlapping : List Interval → Bool
  | [] => true
  | first :: rest => (rest.all (fun later => !first.intersects later)) && nonOverlapping rest

def PricePeriod.qualifies (p : PricePeriod) (f : TerminationFacts) : Guard :=
  .all [match f.caseContext.quality.mode with
      | .continuous contract _ => .check "Preiszeitraum liegt im Vertragszeitraum dauerhafter Bereitstellung" (encloses contract p.span)
      | .atPoint _ => .bottom
      | _ => unresolved proportionalId "Vertrag über dauerhafte Bereitstellung und Preiszeitraum",
    .check "Preiszeitraum ist zeitlich bestimmt" p.span.wellFormed,
    premise proportionalId "Die bezeichneten Mangelzeitabschnitte dieses Preiszeitraums sind vollständig festgestellt" p.spansComplete,
    premise proportionalId "Die Zeitanteile der Preisperiode entsprechen im beschriebenen Vertrag ihrer rechtlichen Preisgewichtung"
      p.uniformLegalTimeWeight,
    .all (p.defectiveSpans.map fun item => .all [
      .check "Mangelzeitabschnitt ist dem geprüften Digitalprodukt und dem Preiszeitraum zugeordnet"
        (item.unit == f.unit && item.interval.wellFormed && encloses p.span item.interval && item.interval.endsBefore ≤ f.now),
      premise proportionalId "Gerade dieser Zeitraum ist für die konkrete Preisminderung mangelhaft" item.qualifiesForThisReduction]),
    .check "Mangelzeitabschnitte überschneiden sich nicht"
      (nonOverlapping (p.defectiveSpans.map (·.interval)))]

def PricePeriod.defectiveDuration (p : PricePeriod) : Nat :=
  p.defectiveSpans.foldl (fun sum item => sum + periodLength item.interval) 0

inductive ValuationMethod where
  | determined | estimate (necessary : Evidence) | unknown | disputed
  deriving Repr

structure Valuation where
  unit : UnitRef
  assessedAtProvision : Tick
  hypotheticalConforming : Nat
  actual : Nat
  comparativeUnit : String
  method : ValuationMethod
  valuesLegallyEstablished : Evidence := .unknown
  deriving Repr

def Valuation.estimates (v : Valuation) : Guard :=
  match v.method with
  | .estimate necessary => premise estimateId "Eine Schätzung der Minderung ist im Fall erforderlich" necessary
  | .determined => .bottom
  | .unknown => unresolved estimateId "Erforderlichkeit einer Schätzung"
  | .disputed => premise estimateId "Erforderlichkeit einer Schätzung ist streitig" .disputed

def Valuation.qualifies (v : Valuation) (f : TerminationFacts) : Guard :=
  let basis := f.remedies.facts.limitation.periods.provision
  .all [basis.verified f.caseContext f.now,
    match basis.time f.caseContext with
    | some time => .check "Objektiver Vergleich wurde auf den Zeitpunkt der konkreten Bereitstellung bezogen"
        (time == v.assessedAtProvision && v.unit == f.unit)
    | none => unresolved valuationId "Rechtlich erheblicher Bereitstellungszeitpunkt",
    .check "Vergleichswerte sind in derselben bezeichneten Einheit und haben einen positiven Referenzwert"
      (!v.comparativeUnit.isEmpty && 0 < v.hypotheticalConforming && v.actual ≤ v.hypotheticalConforming),
    premise valuationId "Vergleichswerte sind als objektive Werte dieses Produkts zum bezeichneten Zeitpunkt rechtlich tragfähig" v.valuesLegallyEstablished,
    match v.method with
    | .determined => .top
    | _ => v.estimates]

structure QuotedPrice where
  unit : UnitRef
  amount : Nat
  currencyOrRepresentation : String
  allocatedAndEffectiveInThisExtent : Evidence := .unknown
  deriving Repr

def QuotedPrice.qualifies (p : QuotedPrice) (f : TerminationFacts) (source : String) : Guard :=
  .all [.check "Betrag und Währung oder Wertdarstellung betreffen die gerade geprüfte Preisposition"
      (p.unit == f.unit && !p.currencyOrRepresentation.isEmpty && 0 < p.amount),
    f.context.price.hasPrice,
    premise source "Bezeichneter Betrag ist der für diesen Preisumfang wirksam vereinbarte Preis" p.allocatedAndEffectiveInThisExtent]

structure ReductionAmount where
  valuation : Valuation
  original : QuotedPrice
  continuous : Option PricePeriod := none
  deriving Repr

def ReductionAmount.duration (a : ReductionAmount) (f : TerminationFacts) : Guard :=
  match a.continuous with
  | some period => period.qualifies f
  | none => match f.caseContext.quality.mode with
    | .atPoint _ => .top
    | .continuous .. => unresolved proportionalId "Preiszeitraum und geklärte zeitanteilige Mangelabschnitte"
    | _ => unresolved proportionalId "Einzelbereitstellung oder dauerhafte Bereitstellung"

def ReductionAmount.qualifies (a : ReductionAmount) (f : TerminationFacts) : Guard :=
  .all [a.valuation.qualifies f, a.original.qualifies f valuationId, a.duration f]

private def exact (numerator denominator : Nat) (unit : String) : ExactAmount :=
  let divisor := numerator.gcd denominator
  ⟨Int.ofNat (numerator / divisor), denominator / divisor, unit⟩

def ReductionAmount.reducedPrice (a : ReductionAmount) : ExactAmount :=
  let total := a.continuous.elim 1 (fun period => periodLength period.span)
  let defective := a.continuous.elim 1 PricePeriod.defectiveDuration
  let undamaged := a.valuation.hypotheticalConforming
  let denominator := total * undamaged
  let numerator := a.original.amount * (denominator - defective * (undamaged - a.valuation.actual))
  exact numerator denominator a.original.currencyOrRepresentation

structure PaidPrice where
  event : Occurrence
  unit : UnitRef
  position : String
  amount : Nat
  currencyOrRepresentation : String
  method : String
  payer : String
  payee : String
  dischargedContractDebt : Evidence := .unknown
  deriving Repr

def PaidPrice.qualifies (p : PaidPrice) (f : TerminationFacts) (unit : UnitRef) (position valueUnit : String) : Guard :=
  .all [.check "Zahlungsbeleg betrifft diese Preisposition derselben Parteien"
      (p.unit == unit && !position.isEmpty && p.position == position && p.currencyOrRepresentation == valueUnit &&
        p.payer == f.context.contract.customer && p.payee == f.context.contract.business && 0 < p.amount),
    p.event.observed f.now "Zahlung des Verbrauchers an den Unternehmer" [refundEndingId],
    premise refundEndingId "Zahlung wurde zur Erfüllung genau der bezeichneten Vertragsschuld erbracht" p.dischargedContractDebt]

structure ReductionAccount where
  id : String
  values : ReductionAmount
  payment : Record PaidPrice := {}
  entirePaymentForThisPricePosition : Evidence := .unknown
  deriving Repr

def ReductionAccount.excess (a : ReductionAccount) (p : PaidPrice) : ExactAmount :=
  let remaining := a.values.reducedPrice
  exact (p.amount * remaining.denominator - remaining.numerator.toNat)
    remaining.denominator p.currencyOrRepresentation

def ReductionAccount.paidExcess (a : ReductionAccount) (r : ReductionFacts) (f : TerminationFacts) : Guard :=
  .all [r.effective f, a.values.qualifies f,
    a.payment.guard "Überzahlung des geminderten Preises" [excessId] (fun payment => .all [
      (match r.declaration.selected with
        | some d => .check "Zahlung wurde spätestens bis zur Erklärung dieser Minderung bewirkt" (payment.event.atTime ≤ d.notice.event.atTime)
        | none => unresolved excessId "Zahlung und Zugang der Minderungserklärung sind zeitlich zugeordnet"),
      payment.qualifies f a.values.original.unit a.id a.values.original.currencyOrRepresentation,
      premise excessId "Erbrachter Preis für diese Minderungsrechnung ist in diesem Beleg vollständig zugeordnet" a.entirePaymentForThisPricePosition,
      .check "Geleisteter Preis übersteigt den geminderten Preis" (0 < (a.excess payment).numerator)])]

inductive PricePerformance where
  | individual (noLongerOwedDueToExit : Evidence)
  | earlierContinuous (period : Interval) (performanceRendered defective : Evidence)
  | excusedFutureContinuous (period : Interval) (noLongerOwedDueToExit : Evidence)
  | unknown | disputed
  deriving Repr

structure TerminationAccount where
  id : String
  unit : UnitRef
  valueUnit : String
  payment : Record PaidPrice := {}
  performance : PricePerformance := .unknown
  legallyAllocated : Evidence := .unknown
  withinWholeExtent : Evidence := .unknown
  deriving Repr

def TerminationAccount.belongs (a : TerminationAccount) (f : TerminationFacts) (anchor : EndingAnchor) : Guard :=
  .all [f.covers a.unit a.withinWholeExtent anchor refundEndingId,
    .check "Preisposition und Einheit des Erfüllungsbetrags sind bezeichnet" (!a.id.isEmpty && !a.valueUnit.isEmpty),
    f.context.price.hasPrice,
    premise refundEndingId "Preisposition und Betrag sind dem bezeichneten Leistungsumfang rechtlich zugeteilt" a.legallyAllocated]

def TerminationAccount.continuous (a : TerminationAccount) (f : TerminationFacts) (p : Interval) (source : String) : Guard :=
  .all [.check "Preiszeitraum hat bestimmte Grenzen" p.wellFormed,
    if a.unit == f.unit then match f.caseContext.quality.mode with
      | .continuous contract _ => .all [f.caseContext.quality.mode.continuousAgreed f.context,
          .check "Preisposition liegt innerhalb des vertraglichen Dauerzeitraums" (encloses contract p)]
      | .atPoint _ => .bottom
      | _ => unresolved source "Vertrag über dauerhafte Bereitstellung"
    else unresolved source "Eigenständige Zeitordnung des anderen Bestandteils im beendeten Vertrag"]

def TerminationAccount.individualPrice (a : TerminationAccount) (f : TerminationFacts) : Guard :=
  if a.unit != f.unit then .top else match f.caseContext.quality.mode with
  | .atPoint _ => .top
  | .continuous .. => .bottom
  | _ => unresolved refundEndingId "Einzelne Leistung mit eigenständig zugeordnetem Preis"

def TerminationAccount.future (a : TerminationAccount) (f : TerminationFacts) (anchor : EndingAnchor) : Guard :=
  match a.performance with
  | .individual discharged => .all [a.individualPrice f,
      premise futurePriceId "Unternehmer muss die der Position zugeordnete Leistung aufgrund der Abwicklung nicht mehr erbringen" discharged]
  | .excusedFutureContinuous p discharged => .all [a.continuous f p futurePriceId,
      .check "Künftiger Leistungszeitraum beginnt am oder nach dem Abwicklungsstichtag" (anchor.event.atTime ≤ p.starts),
      premise futurePriceId "Unternehmer muss diese Leistung aufgrund der Abwicklung nicht mehr erbringen" discharged]
  | .earlierContinuous .. => .bottom
  | .unknown => unresolved futurePriceId "Leistungspflicht und Entfall in dieser Position"
  | .disputed => premise futurePriceId "Entfall der Leistungspflicht ist streitig" .disputed

def TerminationAccount.defectivePast (a : TerminationAccount) (f : TerminationFacts) (anchor : EndingAnchor) : Guard :=
  match a.performance with
  | .earlierContinuous p performed defective => .all [a.continuous f p pastPriceId,
      premise pastPriceId "Unternehmer hat gerade diesen Dauerabschnitt wie für den Abwicklungszweig vorausgesetzt bereits erbracht" performed,
      .check "Der vollständig erbrachte Preisabschnitt endet spätestens am Abwicklungsstichtag" (p.endsBefore ≤ anchor.event.atTime),
      premise pastPriceId "Gerade in dem vergüteten bereits erbrachten Zeitraum war das Digitalprodukt mangelhaft" defective]
  | .individual .. | .excusedFutureContinuous .. => .bottom
  | .unknown => unresolved pastPriceId "Vor dem Abwicklungsstichtag erbrachter Dauerabschnitt und Mangelhaftigkeit"
  | .disputed => premise pastPriceId "Leistungsabschnitt und Mangelhaftigkeit sind streitig" .disputed

def TerminationAccount.priceRemoved (a : TerminationAccount) (f : TerminationFacts) (past : Bool) : Guard :=
  .all [f.fullSettlement, f.withAnchor (if past then pastPriceId else futurePriceId) fun anchor =>
    .all [a.belongs f anchor, if past then a.defectivePast f anchor else a.future f anchor]]

def TerminationAccount.refunds (a : TerminationAccount) (f : TerminationFacts) (past : Bool) : Guard :=
  .all [f.fullSettlement, f.withAnchor (if past then refundPastId else refundEndingId) fun anchor =>
      .all [a.belongs f anchor, if past then a.defectivePast f anchor else match a.performance with
        | .individual .. => a.individualPrice f
        | .excusedFutureContinuous .. => a.future f anchor
        | .earlierContinuous .. => .bottom
        | .unknown => unresolved refundEndingId "Einzelleistung oder Vorauszahlung für entfallene künftige Dauerleistung"
        | .disputed => premise refundEndingId "Zuordnung der Zahlung zum Leistungsabschnitt ist streitig" .disputed],
    a.payment.guard "Geleistete Zahlung dieser Preisposition" [if past then refundPastId else refundEndingId] (fun p =>
      .all [p.qualifies f a.unit a.id a.valueUnit, f.withAnchor refundEndingId fun anchor =>
        .check "Die abgewickelte Zahlung wurde bis zum Zugang der abwicklungsbegründenden Erklärung bewirkt"
          (p.event.atTime ≤ anchor.event.atTime)])]

inductive RefundOrigin where
  | reduction | endOrdinary | endPastPeriod
  deriving BEq, Repr

structure RefundBasis where
  origin : RefundOrigin
  id : String
  unit : UnitRef
  anchor : Option Occurrence
  payment : Option PaidPrice
  amount : Option ExactAmount
  entitlement : Guard
  deriving Repr

def RefundBasis.reduced (f : TerminationFacts) (r : ReductionFacts) (a : ReductionAccount) : RefundBasis :=
  ⟨.reduction, a.id, f.unit, r.declaration.selected.map (·.notice.event),
    a.payment.selected, a.payment.selected.map a.excess, a.paidExcess r f⟩

def RefundBasis.ended (f : TerminationFacts) (a : TerminationAccount) (past : Bool) : RefundBasis :=
  ⟨if past then .endPastPeriod else .endOrdinary, a.id, a.unit, f.anchor.map (·.event),
    a.payment.selected, a.payment.selected.map (fun payment => exact payment.amount 1 payment.currencyOrRepresentation), a.refunds f past⟩

inductive DeadlinePurpose where
  | reductionRefund | terminationRefund | carrierDemand
  deriving BEq, Repr

structure Deadline where
  unit : UnitRef
  position : String
  anchorId : String
  anchorTime : Tick
  purpose : DeadlinePurpose
  lastAllowed : Tick
  legallyCalculated : Evidence := .unknown
  deriving Repr

def Deadline.qualifies (d : Deadline) (unit : UnitRef) (position : String) (anchor : Occurrence)
    (purpose : DeadlinePurpose) (source : String) : Guard :=
  if d.unit == unit && d.position == position && d.anchorId == anchor.name && d.anchorTime == anchor.atTime && d.purpose == purpose then
    .all [.check "Das rechtliche Fristende liegt am oder nach dem Fristbeginn" (anchor.atTime ≤ d.lastAllowed),
      premise source s!"Die letzte zulässige Zeitmarke t={d.lastAllowed} ist für die gesetzliche 14-Tage-Frist kalendarisch bestimmt"
        d.legallyCalculated]
  else unresolved source "Dieser Fristbeleg gehört zu einem anderen Ereignis. Maßgebliches Fristende bleibt offen"

def Deadline.withMatch (d : Deadline) (unit : UnitRef) (position : String) (anchor : Occurrence)
    (purpose : DeadlinePurpose) (source : String) (k : Deadline → Guard) : Guard :=
  let qualification := d.qualifies unit position anchor purpose source
  if qualification.established then .all [qualification, k d] else qualification

def DeadlinePurpose.forRefund (origin : RefundOrigin) : DeadlinePurpose :=
  match origin with
  | .reduction => .reductionRefund
  | .endOrdinary | .endPastPeriod => .terminationRefund

structure AlternatePaymentMeans where
  event : Occurrence
  unit : UnitRef
  position : String
  means : String
  expressAgreementByBoth : Evidence := .unknown
  noConsumerCost : Evidence := .unknown
  deriving Repr

def AlternatePaymentMeans.allows (a : AlternatePaymentMeans) (base : RefundBasis) (method : String) (atTime : Tick) : Guard :=
  .all [.check "Ausdrückliche Abrede bezieht sich auf ebendiese Erstattungszahlung und dasselbe alternative Zahlungsmittel"
      (a.unit == base.unit && a.position == base.id && a.means == method),
    a.event.observed atTime "Ausdrückliche Vereinbarung zur Erstattungsart" [paymentMeansId],
    premise paymentMeansId "Verbraucher und Unternehmer vereinbarten dieses Zahlungsmittel ausdrücklich" a.expressAgreementByBoth,
    premise paymentMeansId "Dem Verbraucher entstehen dadurch keine Kosten" a.noConsumerCost]

structure Repayment where
  event : Occurrence
  unit : UnitRef
  position : String
  amount : Nat
  valueUnit : String
  method : String
  payer : String
  payee : String
  towardsPreciselyThisRefund : Evidence := .unknown
  promptly : Evidence := .unknown
  deriving Repr

def Repayment.relates (p : Repayment) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  .all [.check "Erstattung betrifft diese Preisposition und diese Parteien"
      (p.unit == base.unit && p.position == base.id && p.payer == f.context.contract.business && p.payee == f.context.contract.customer),
    p.event.observed f.now "Unternehmer hat dem Verbraucher eine Erstattung geleistet" [refundLimitId],
    (match base.anchor, base.payment with
      | some start, some paid => .check "Erstattung der ausgewiesenen Zahlung nach dem Abwicklungsgrund"
          (start.atTime ≤ p.event.atTime && paid.event.atTime ≤ p.event.atTime && p.valueUnit == paid.currencyOrRepresentation && 0 < p.amount)
      | _, _ => unresolved refundLimitId "Zahlungsposition und maßgebliche Ereignisse"),
    premise refundLimitId "Der konkrete Vorgang dient dieser Rückzahlungspflicht" p.towardsPreciselyThisRefund]

def Repayment.qualifies (p : Repayment) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  .all [p.relates f base, match base.amount with
    | some amount => .check "Erstattung erreicht den vollständigen geschuldeten Betrag"
        (p.valueUnit == amount.unit && amount.numerator ≤ Int.ofNat (p.amount * amount.denominator))
    | none => unresolved refundLimitId "Höhe der geschuldeten Erstattung"]

structure RefundPerformance where
  deadline : Option Deadline := none
  actual : Record Repayment := {}
  proposedMethod : Option String := none
  alternative : Record AlternatePaymentMeans := {}
  unfulfilledAndUnjustifiablyDelayed : Evidence := .unknown
  deriving Repr

def RefundPerformance.dueTime (r : RefundPerformance) (base : RefundBasis) (k : Deadline → Guard) : Guard :=
  match r.deadline, base.anchor with
  | some d, some start => d.withMatch base.unit base.id start (.forRefund base.origin) refundLimitId k
  | _, _ => unresolved refundLimitId "Rechtlich bestimmte letzte Marke der Erstattungsfrist ab Zugang"

def RefundPerformance.completed (r : RefundPerformance) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  r.actual.guard "Tatsächlich erfüllte Erstattung" [refundLimitId] (fun payment => payment.qualifies f base)

def RefundPerformance.missedLimit (r : RefundPerformance) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  .all [base.entitlement,
    r.dueTime base fun d => .all [.check "Letzte zulässige Marke ist verstrichen" (d.lastAllowed < f.now),
      .deny (r.actual.guard "Vollständige Erstattung bis zur kalendarischen Grenze" [refundLimitId] (fun payment =>
        .all [payment.qualifies f base, .check "Erstattung bei oder vor Ablauf" (payment.event.atTime ≤ d.lastAllowed)]))]]

def RefundPerformance.missedPromptness (r : RefundPerformance) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  .all [base.entitlement, .any [
    r.actual.guard "Erstattung war verspätet gemessen an Unverzüglichkeit" [refundPromptId] (fun payment =>
      .all [payment.qualifies f base, .deny (premise refundPromptId "Tatsächlich erfolgte Zahlung war unverzüglich" payment.promptly)]),
    .all [.deny (r.completed f base), premise refundPromptId "Noch ausstehende Zahlung ist nach dem konkreten Fall unentschuldigt verzögert"
      r.unfulfilledAndUnjustifiablyDelayed]]]

def RefundPerformance.allowedMethod (r : RefundPerformance) (f : TerminationFacts) (base : RefundBasis) : Guard :=
  let original := match base.payment with
    | some payment => if payment.method.isEmpty then none else some payment.method
    | none => none
  let (method, atTime, actualMatches) := match r.actual.selected with
    | some payment => (some payment.method, payment.event.atTime, payment.relates f base)
    | none => (r.proposedMethod, f.now, Guard.top)
  .all [base.entitlement, actualMatches, match method with
    | some choice => .all [identified "Vorgesehenes Zahlungsmittel ist bezeichnet" choice,
      .any [match original with
        | some first => .check "Originales Zahlungsmittel wird verwendet" (first == choice)
        | none => unresolved paymentMeansId "Zahlungsmittel der ursprünglichen Zahlung",
        r.alternative.guard "Ausdrückliche kostenfreie Erstattungsalternative" [paymentMeansId]
          (fun agreement => agreement.allows base choice atTime)]]
    | none => unresolved paymentMeansId "Tatsächliches oder vorgesehenes Zahlungsmittel der Rückzahlung"]

def RefundPerformance.rules (r : RefundPerformance) (f : TerminationFacts) (base : RefundBasis) : List (Branch String) :=
  let analog := if base.origin == .reduction then [] else [analogousRefundId]
  let render (id outcome : String) (source : String) (condition : Guard) (t : Option Tick := none) :=
    finding id base.id outcome (source :: analog) condition t
  [render "refund-starts-at-access" "Die Frist beginnt mit dem rechtlich maßgeblichen Zugang der Erklärung" refundAnchorId
      base.entitlement (base.anchor.map (·.atTime)),
   render "refund-promptly-required" "Unternehmer muss den Erstattungsbetrag unverzüglich leisten" refundPromptId base.entitlement,
   render "refund-fourteen-day-outer-limit" "Die Zahlung ist spätestens innerhalb der gesetzlichen 14-Tage-Frist zu erstatten" refundLimitId base.entitlement,
   render "refund-fourteen-day-limit-missed" "Die 14-Tage-Frist ist ohne vollständige Erstattung verstrichen" refundLimitId (r.missedLimit f base),
   render "refund-promptness-missed" "Die eigenständige Anforderung der unverzüglichen Zahlung ist verletzt" refundPromptId (r.missedPromptness f base),
   render "refund-method-constraint" "Die Erstattung muss mit dem ursprünglichen Zahlungsmittel oder aufgrund einer ausdrücklich vereinbarten und für den Verbraucher kostenfreien Alternative erfolgen"
      paymentMeansId base.entitlement,
   render "refund-method-complies" "Für dieses Zahlungsmittel ist eine gesetzlich passende Rückzahlungsart belegt" paymentMeansId (r.allowedMethod f base),
   render "refund-cost-recovery-excluded" "Der Unternehmer trägt seine eigenen Erstattungskosten ohne Ersatzanspruch gegen den Verbraucher"
      refundCostsId base.entitlement]

structure CarrierDemand where
  event : Occurrence
  unit : UnitRef
  carrier : String
  fromTrader : String
  toConsumer : String
  legallyReceived : Evidence := .unknown
  actuallyRequestsReturn : Evidence := .unknown
  deriving Repr

structure CarrierFacts where
  id : String
  unit : UnitRef
  provider : String
  deliveredByTrader : Record Occurrence := {}
  physicalMediumForThisDigitalProduct : Evidence := .unknown
  demand : Record CarrierDemand := {}
  deadline : Option Deadline := none
  deriving Repr

def CarrierFacts.covered (c : CarrierFacts) (f : TerminationFacts) (anchor : EndingAnchor) : Guard :=
  .all [.check "Datenträger ist dem betroffenen Produkt und dem Unternehmer zugeordnet"
      (!c.id.isEmpty && c.unit == f.unit && c.provider == f.context.contract.business),
    premise carrierReturnId "Körperlicher Datenträger trägt das vertragsgegenständliche Digitalprodukt" c.physicalMediumForThisDigitalProduct,
    c.deliveredByTrader.guard "Unternehmer hat den körperlichen Träger tatsächlich bereitgestellt" [carrierReturnId] (fun first =>
      .all [first.observed f.now "Bereitstellung des Datenträgers" [carrierReturnId],
        .check "Träger wurde bis zu dem maßgeblichen Abwicklungsstichtag bereitgestellt" (first.atTime ≤ anchor.event.atTime)])]

def CarrierFacts.mustReturn (c : CarrierFacts) (f : TerminationFacts) : Guard :=
  .all [f.basedOn "Abwicklung für die Rücksendung des Datenträgers",
    f.withAnchor carrierReturnId fun anchor => .all [c.covered f anchor,
      c.demand.guard "Rechtzeitiges Verlangen nach Rücksendung" [carrierReturnId] (fun demand => .all [
        .check "Rücksendungsverlangen ist an den Verbraucher des bezeichneten Produkts gerichtet"
          (demand.unit == f.unit && demand.carrier == c.id && demand.fromTrader == f.context.contract.business &&
            demand.toConsumer == f.context.contract.customer),
        demand.event.observed f.now "Verlangen nach Rücksendung ging zu" [carrierReturnId],
        .check "Rücksendungsverlangen ist am oder nach dem Abwicklungsgrund erfolgt" (anchor.event.atTime ≤ demand.event.atTime),
        premise carrierReturnId "Rücksendungsverlangen ist rechtlich zugegangen" demand.legallyReceived,
        premise carrierReturnId "Vom Unternehmer wird die Rücksendung dieses Datenträgers verlangt" demand.actuallyRequestsReturn,
        match c.deadline with
          | some endTime => endTime.withMatch f.unit c.id anchor.event .carrierDemand carrierReturnId fun qualified =>
              .check "Verlangen ging spätestens an der rechtlich bestimmten letzten Marke zu" (demand.event.atTime ≤ qualified.lastAllowed)
          | none => unresolved carrierReturnId "Rechtlich bestimmte 14-Tage-Frist für das Verlangen"] )]]

def CarrierFacts.rules (c : CarrierFacts) (f : TerminationFacts) : List (Branch String) :=
  let due := c.mustReturn f
  [finding "carrier-return-required" c.id "Der Verbraucher muss den Datenträger auf das rechtzeitige Verlangen hin unverzüglich zurücksenden"
      [carrierReturnId] due (c.demand.selected.map (·.event.atTime)),
   finding "trader-pays-carrier-return" c.id "Der Unternehmer trägt die Kosten dieser Rücksendung" [carrierCostsId] due,
   finding "carrier-return-and-costs-concurrent" c.id "Rücksendung und die entsprechenden Kostenpflichten sind nach § 348 Zug um Zug zu erfüllen"
      [reciprocalReturnId] due]

inductive ContentOrigin where
  | suppliedByConsumer (jointCreationByConsumer : Evidence)
  | createdByConsumer | jointlyCreatedByConsumer | other | unknown | disputed
  deriving BEq, Repr

structure ConsumerContent where
  id : String
  unit : UnitRef
  actor : String
  event : Occurrence
  origin : ContentOrigin
  derivedFromUsingTradersProduct : Evidence := .unknown
  containsPersonalData : Evidence := .unknown
  precedesEndingAtSameTime : Evidence := .unknown
  noUseOutsideProductContext : Evidence := .unknown
  relatesOnlyToConsumersUse : Evidence := .unknown
  traderAggregatedWithOtherData : Evidence := .unknown
  separationImpossible : Evidence := .unknown
  separationOnlyDisproportionately : Evidence := .unknown
  otherConsumersCanContinueToUse : Evidence := .unknown
  deriving Repr

def ContentOrigin.qualifies (kind : ContentOrigin) : Guard :=
  match kind with
  | .suppliedByConsumer _ | .createdByConsumer | .jointlyCreatedByConsumer => .top
  | .other => .bottom
  | .unknown => unresolved stopTraderUseId "Verbraucher hat den Inhalt bereitgestellt oder erstellt"
  | .disputed => premise stopTraderUseId "Herkunft des Inhalts ist streitig" .disputed

def ContentOrigin.joint (kind : ContentOrigin) : Guard :=
  match kind with
  | .jointlyCreatedByConsumer => .top
  | .suppliedByConsumer joint => premise jointContentId "Der bereitgestellte Inhalt wurde vom Verbraucher gemeinsam mit anderen erzeugt" joint
  | .unknown => unresolved jointContentId "Gemeinsame Erstellung dieses Inhalts mit anderen Personen"
  | .disputed => premise jointContentId "Gemeinsame Entstehung des Inhalts ist streitig" .disputed
  | _ => .bottom

def ConsumerContent.inScope (c : ConsumerContent) (f : TerminationFacts) : Guard :=
  .all [f.fullSettlement,
    f.withAnchor stopTraderUseId fun anchor => .all [
      .check "Inhalt stammt aus der Nutzung des betroffenen Produkts durch diesen Verbraucher"
        (!c.id.isEmpty && c.unit == f.unit && c.actor == f.context.contract.customer),
      if c.event.atTime == anchor.event.atTime then premise stopTraderUseId
        "Die Bereitstellung oder Erstellung lag trotz gleicher Zeitmarke vor dem Abwicklungsereignis" c.precedesEndingAtSameTime
      else .check "Erstellung oder Bereitstellung durch den Verbraucher liegt vor dem Abwicklungsereignis" (c.event.atTime < anchor.event.atTime),
      c.event.observed f.now "Verbraucherinhalte wurden bei Nutzung bereitgestellt oder erstellt" [stopTraderUseId],
      c.origin.qualifies,
      premise stopTraderUseId "Verbraucher stellte den Inhalt bei der Nutzung des vom Unternehmer bereitgestellten Produkts bereit oder erstellte ihn dabei"
        c.derivedFromUsingTradersProduct,
      .deny (premise stopTraderUseId "Inhalt besteht aus oder enthält personenbezogene Daten" c.containsPersonalData)]]

inductive UseException where
  | isolated | useOnly | aggregated | joint
  deriving BEq, Repr

def contentExceptions : List UseException := [.isolated, .useOnly, .aggregated, .joint]

def UseException.source : UseException → String
  | .isolated => isolatedContentId | .useOnly => useOnlyContentId | .aggregated => aggregatedContentId | .joint => jointContentId

def UseException.id : UseException → String
  | .isolated => "isolated-content" | .useOnly => "use-only-content" | .aggregated => "aggregated-content" | .joint => "joint-content"

def UseException.reading (kind : UseException) (c : ConsumerContent) : Guard :=
  match kind with
  | .isolated => premise kind.source "Inhalt hat außerhalb des Kontextes dieses Produkts keinen Nutzen" c.noUseOutsideProductContext
  | .useOnly => premise kind.source "Inhalt hängt ausschließlich mit der Nutzung dieses Produkts durch den Verbraucher zusammen"
      c.relatesOnlyToConsumersUse
  | .aggregated => .all [premise kind.source "Unternehmer hat gerade diesen Inhalt mit anderen Daten aggregiert" c.traderAggregatedWithOtherData,
      .any [premise kind.source "Inhalt kann aus der Aggregierung nicht getrennt werden" c.separationImpossible,
        premise kind.source "Inhalt kann nur mit unverhältnismäßigem Aufwand getrennt werden" c.separationOnlyDisproportionately]]
  | .joint => .all [c.origin.joint,
      premise kind.source "Andere Verbraucher können den gemeinsam erzeugten Inhalt weiterhin nutzen" c.otherConsumersCanContinueToUse]

def ConsumerContent.exception (c : ConsumerContent) (f : TerminationFacts) (kind : UseException) : Guard :=
  .all [c.inScope f, kind.reading c]

def ConsumerContent.useProhibited (c : ConsumerContent) (f : TerminationFacts) : Guard :=
  .all [c.inScope f, .deny (.any (contentExceptions.map (fun kind => kind.reading c)))]

def ConsumerContent.recoveryExclusion (c : ConsumerContent) : Guard :=
  .any ([UseException.isolated, .useOnly, .aggregated].map (·.reading c))

def ConsumerContent.recoverable (c : ConsumerContent) (f : TerminationFacts) : Guard :=
  .all [c.inScope f, .deny c.recoveryExclusion]

structure ContentDemand where
  notice : ConsumerNotice
  content : String
  specificallyAsksForItsProvision : Evidence := .unknown
  deriving Repr

def ContentDemand.received (d : ContentDemand) (f : TerminationFacts) (c : ConsumerContent) : Guard :=
  .all [d.notice.received f.context f.duty f.now contentDemandId,
    .check "Verlangen bezieht sich auf den bezeichneten Inhalt" (d.content == c.id),
    premise contentDemandId "Verbraucher hat gerade die Bereitstellung dieses Inhalts verlangt" d.specificallyAsksForItsProvision,
    f.withAnchor contentDemandId fun anchor => .check "Das geprüfte Bereitstellungsverlangen liegt ab dem Abwicklungsstichtag"
      (anchor.event.atTime ≤ d.notice.event.atTime)]

structure ContentDelivery where
  event : Occurrence
  unit : UnitRef
  content : String
  fromTrader : String
  toConsumer : String
  actualProvision : Evidence := .unknown
  freeOfCharge : Evidence := .unknown
  unhinderedByTrader : Evidence := .unknown
  inReasonableTime : Evidence := .unknown
  commonlyUsedFormat : Evidence := .unknown
  machineReadableFormat : Evidence := .unknown
  deriving Repr

def ContentDelivery.qualifies (d : ContentDelivery) (f : TerminationFacts) (c : ConsumerContent) (requestedAt : Tick) : Guard :=
  .all [.check "Bereitstellung richtet sich an den Verbraucher des bezeichneten Produkts und Inhalts"
      (d.unit == f.unit && d.content == c.id && d.fromTrader == f.context.contract.business && d.toConsumer == f.context.contract.customer),
    d.event.observed f.now "Konkrete Bereitstellung der Inhalte" [contentDeliveryId],
    .check "Gewürdigte Bereitstellung erfolgte bei oder nach dem Verlangen" (requestedAt ≤ d.event.atTime),
    premise contentDeliveryId "Der konkrete Inhalt wurde dem Verbraucher tatsächlich bereitgestellt" d.actualProvision]

def ContentDelivery.modalities (d : ContentDelivery) : Guard := .all [
  premise contentDeliveryId "Diese Bereitstellung ist unentgeltlich" d.freeOfCharge,
  premise contentDeliveryId "Die Bereitstellung ist frei von Behinderungen durch den Unternehmer" d.unhinderedByTrader,
  premise contentDeliveryId "Die Bereitstellung erfolgt innerhalb der rechtlich angemessenen Frist" d.inReasonableTime,
  premise contentDeliveryId "Es wird ein gängiges Format verwendet" d.commonlyUsedFormat,
  premise contentDeliveryId "Das Format ist maschinenlesbar" d.machineReadableFormat]

structure ProductRestriction where
  product : String
  unit : UnitRef
  actor : String
  measure : String
  preventsThisConsumersUseOfProduct : Evidence := .unknown
  preservesProvisionOfThisContent : Evidence := .unknown
  deriving Repr

def ProductRestriction.consistent (r : ProductRestriction) (f : TerminationFacts) (c : ConsumerContent) : Guard :=
  .all [f.fullSettlement,
    .check "Geprüfte Sperre betrifft diesen Verbraucher, den bezeichneten Unternehmer und das bezeichnete Produkt"
      (r.product == f.context.product.id && r.unit == f.unit && r.actor == f.context.contract.business && !r.measure.isEmpty),
    premise blockUseId "Diese Maßnahme unterbindet gerade die Produktnutzung des Verbrauchers" r.preventsThisConsumersUseOfProduct,
    .any [.deny (c.recoverable f),
      premise preserveAccessId "Die Maßnahme lässt die Bereitstellung dieses geschützten Inhalts uneingeschränkt möglich"
        r.preservesProvisionOfThisContent]]

structure UseFacts where
  content : ConsumerContent
  demand : Record ContentDemand := {}
  delivery : Record ContentDelivery := {}
  measure : Option ProductRestriction := none
  deriving Repr

def UseFacts.rightToDelivery (u : UseFacts) (f : TerminationFacts) : Guard :=
  .all [u.content.recoverable f, u.demand.guard "Rechtlich zugegangenes Bereitstellungsverlangen" [contentDemandId]
    (fun request => request.received f u.content)]

def UseFacts.deliveryCompliant (u : UseFacts) (f : TerminationFacts) : Guard :=
  .all [u.rightToDelivery f,
    u.demand.guard "Maßgebliches Verlangen vor der Inhaltserfüllung" [contentDemandId] (fun request =>
      .all [request.received f u.content,
        u.delivery.guard "Ausführung der konkreten Inhaltspflicht" [contentDeliveryId] (fun delivery =>
          .all [delivery.qualifies f u.content request.notice.event.atTime, delivery.modalities])])]

def UseFacts.rules (u : UseFacts) (f : TerminationFacts) : List (Branch String) :=
  let product := f.context.product.id
  let subject := u.content.id
  let applicability := f.fullSettlement
  let grounds := f.anchor.map (·.event.atTime)
  let deliver := u.rightToDelivery f
  [finding "consumer-use-prohibited" product "Die weitere Nutzung des digitalen Produkts durch diesen Verbraucher ist untersagt"
      [stopConsumerUseId] applicability grounds,
   finding "consumer-third-party-access-prohibited" product "Der Verbraucher darf Dritten das digitale Produkt nach dem Abwicklungsgrund nicht zur Verfügung stellen"
      [stopConsumerUseId] applicability grounds,
   finding "trader-can-block-product-use" product "Der Unternehmer darf die weitere Nutzung des Produkts durch den Verbraucher unterbinden"
      [blockUseId] applicability grounds,
   finding "specific-block-preserves-content-access" subject "Die bezeichnete Produktsperre ist mit dem Anspruch auf diesen gesonderten Inhalt vereinbar"
      [preserveAccessId, blockUseId] (match u.measure with
        | some detail => detail.consistent f u.content
        | none => unresolved preserveAccessId "Auswirkung einer konkreten Sperrmaßnahme auf die zu prüfenden Inhalte"),
   finding "trader-content-use-prohibited" subject "Der Unternehmer darf den bezeichneten Inhalt weiterhin nicht nutzen"
      [stopTraderUseId] (u.content.useProhibited f) grounds,
   finding "content-excluded-from-delivery" subject "Dieser Inhalt ist nach Nummer 1 bis 3 vom Bereitstellungsanspruch ausgenommen"
      [limitedContentId] (.all [u.content.inScope f, u.content.recoveryExclusion]),
   finding "trader-must-provide-content" subject "Der Unternehmer muss den bezeichneten Inhalt auf das wirksame Verlangen bereitstellen"
      [contentDemandId] deliver (u.demand.selected.map (·.notice.event.atTime)),
   finding "content-delivery-must-be-free-unhindered-timely-and-readable" subject
      "Die Bereitstellung muss kostenlos, ohne Behinderung, fristgerecht, in einem gängigen und maschinenlesbaren Format erfolgen"
      [contentDeliveryId] deliver,
   finding "actual-content-delivery-complies" subject "Die tatsächliche Bereitstellung erfüllt alle vier Modalitäten des § 327p Absatz 3 Satz 3"
      [contentDeliveryId] (u.deliveryCompliant f) (u.delivery.selected.map (·.event.atTime))] ++
  contentExceptions.map fun kind => finding ("exception-" ++ kind.id) subject
    "Diese gesetzliche Ausnahme trägt die Weiterverwendung des konkreten Inhalts im geprüften Umfang" [kind.source] (u.content.exception f kind)

structure PositionRefund where
  id : String
  origin : RefundOrigin
  facts : RefundPerformance
  deriving Repr

structure Facts where
  termination : TerminationFacts
  reduction : ReductionFacts := {}
  reductionAccount : Option ReductionAccount := none
  endingAccounts : List TerminationAccount := []
  refunds : List PositionRefund := []
  carrier : Option CarrierFacts := none
  uses : Option UseFacts := none
  deriving Repr

def Facts.refundFacts (f : Facts) (base : RefundBasis) : RefundPerformance :=
  match f.refunds.filter (fun payment => payment.id == base.id && payment.origin == base.origin) with
  | [payment] => payment.facts
  | _ => {}

def Facts.reductionRules (f : Facts) : List (Branch String) :=
  let t := f.termination
  let applies := f.reduction.effective t
  let product := t.context.product.id
  let when := f.reduction.declaration.selected.map (·.notice.event.atTime)
  let part := finding "reduction-participation" product "Für die Minderung ist die entsprechende Anwendung von § 327o Absatz 1 einschließlich § 351 erfüllt"
    [reductionFormId] (f.reduction.parties t) when
  [finding "effective-price-reduction" product "Der Verbraucher hat den Preis im bezeichneten Umfang durch rechtswirksame Erklärung gemindert"
      [reductionDeclarationId, reductionFormId] applies when,
   finding "minor-defect-still-allows-reduction" product "Ein unerheblicher Mangel schließt die Preisminderung bei bestehendem Preisweg nicht aus"
      [minorExceptionId] (.all [applies, t.remedies.facts.grounds.severity.minor]) when,
   part] ++ match f.reductionAccount with
   | none => [finding "adjusted-price" product "Die Höhe des geminderten Preises ist bestimmbar" [valuationId]
       (.all [applies, unresolved valuationId "Ausgangspreis und objektive Wertfeststellungen"])]
   | some account =>
     let values := account.values
     let quantified := .all [applies, values.qualifies t]
     let base := RefundBasis.reduced t f.reduction account
     [finding "adjusted-price" account.id (if quantified.established then s!"Der geminderte Preis beträgt {values.reducedPrice.render}"
        else "Die Höhe des geminderten Preises ist bestimmbar")
         [valuationId] quantified when,
      finding "continuous-reduction-prorated" account.id "Nur der festgestellte Anteil des mangelhaften Dauerzeitraums geht in die Minderung ein"
         [proportionalId] (.all [quantified, .check "Beim Minderungsbetrag wurde der gesetzliche Dauerzeitraum einbezogen" values.continuous.isSome]),
      finding "reduction-estimated" account.id "Der Betrag beruht auf einer ausdrücklich als erforderlich festgestellten Schätzung"
         [estimateId] (.all [quantified, values.valuation.estimates]),
      finding "refund-overpayment" account.id
         (base.amount.elim "Ein Mehrbetrag aus der bezeichneten Überzahlung ist zu erstatten" (fun value => if base.entitlement.established then s!"Der Mehrbetrag {value.render} ist zu erstatten" else "Ein Mehrbetrag aus der bezeichneten Überzahlung ist zu erstatten"))
         [excessId] base.entitlement when] ++ (f.refundFacts base).rules t base

def Facts.endingRules (f : Facts) : List (Branch String) :=
  let t := f.termination
  let product := t.context.product.id
  let atTime := t.anchor.map (·.event.atTime)
  let status := t.ends
  let required := match t.origin with
    | .defect => t.remedies.facts.termination.guard "Nach § 351 erforderliche Beteiligung" [terminationPartiesId]
        (fun action => .all [action.declaration.notice.received t.context t.duty t.now terminationPartiesId,
          premise terminationPartiesId "Die nach § 351 erforderliche Beteiligung ist bei dieser Beendigung gewahrt"
            action.declaration.requiredParticipantsCovered])
    | .omission => match t.omission with
        | some supply => .all [t.sameContract supply, supply.termination.guard "Beteiligung bei Nichtbereitstellungsbeendigung" [terminationPartiesId]
            (fun action => .all [action.notice.received t.context t.duty t.now terminationPartiesId,
              premise terminationPartiesId "Die nach § 351 erforderliche Beteiligung ist bei dieser Beendigung gewahrt" action.requiredParticipantsCovered])]
        | none => unresolved terminationPartiesId "Beteiligte dieser Nichtbereitstellungsakte"
    | .openRecord => unresolved terminationPartiesId "Rollen und Ausübung der Beendigungserklärung"
    | _ => .bottom
  [finding "contract-effectively-ended" product "Die Beendigungserklärung gegenüber dem Unternehmer wirkt für den bezeichneten Umfang"
      [terminationDeclarationId] status atTime,
   finding "termination-participation" product "Für die Beendigung ist die entsprechend § 351 erforderliche gemeinsame Ausübung belegt"
      [terminationPartiesId] (.all [required, t.parties]) atTime] ++
  f.endingAccounts.flatMap fun account =>
    let normal := RefundBasis.ended t account false
    let past := RefundBasis.ended t account true
    [finding "ordinary-termination-refund" account.id
       (normal.amount.elim "Die dieser Leistungsposition zugeordnete Zahlung ist zurückzuerstatten" (fun amount => s!"Die Zahlung {amount.render} ist zurückzuerstatten"))
       [refundEndingId] normal.entitlement atTime,
     finding "future-performance-price-claim-extinguished" account.id "Der vereinbarte Preisanspruch für die aufgrund der Abwicklung entfallene Leistung erlischt"
       [futurePriceId] (account.priceRemoved t false) atTime,
     finding "past-defective-period-price-claim-extinguished" account.id
       "Der Preisanspruch erlischt für den bezeichneten bereits erbrachten, aber mangelhaften Dauerabschnitt"
       [pastPriceId] (account.priceRemoved t true) atTime,
     finding "past-defective-period-refund" account.id
       (past.amount.elim "Der gezahlte Preis des mangelhaften Dauerabschnitts ist zu erstatten" (fun amount => s!"Für den bezeichneten Dauerabschnitt sind {amount.render} zu erstatten"))
       [refundPastId] past.entitlement atTime] ++
     let base := match account.performance with | .earlierContinuous .. => past | _ => normal
     (f.refundFacts base).rules t base

def Facts.rules (f : Facts) : List (Branch String) :=
  f.reductionRules ++ f.endingRules ++ (f.carrier.toList.flatMap (·.rules f.termination)) ++
    (f.uses.toList.flatMap (·.rules f.termination))

def state (branches : List (Branch String)) (id : String) : Option Evidence :=
  (branches.find? (·.id == id)).map fun branch =>
    if branch.supported then .yes else if branch.guard.established false then .no else .unknown

-- A calendar witness for another occurrence carries neither a positive nor a negative time finding.
theorem mismatched_deadline_does_not_decide (d : Deadline) (unit : UnitRef) (position : String)
    (anchor : Occurrence) (kind : DeadlinePurpose) (source : String) (consequence : Deadline → Guard)
    (differentPosition : (d.position == position) = false) :
    (d.withMatch unit position anchor kind source consequence).established = false ∧
      (d.withMatch unit position anchor kind source consequence).established false = false := by
  simp [Deadline.withMatch, Deadline.qualifies, differentPosition, unresolved, premise, Guard.fact, Guard.established]

namespace Examples
open DigitalProductDefectRemedies (DefectEvidence TerminationGrounds TraderCurePosition)

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def occurred (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def unit : UnitRef := ⟨"Vertrag-Grafik", "Grafikarchiv", "Pflicht-1", none⟩
private def anotherUnit : UnitRef := { unit with item := "Pflicht-2" }
private def customer := "Iris"
private def trader := "Atelier N"
private def c : SupplyContext := {
  contract := {
    id := unit.contract, customer, business := trader, atTime := 1, concluded := .yes, otherwiseEffective := .yes,
    customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes },
  asOf := 60, product := {
    id := unit.product, kind := .service { enablesStorage := .yes }, objectOfPromisedSupplyByTrader := .yes,
    carrier := .noPhysicalCarrier }, price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no }, financialService := .no,
    software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }
private def duty : Duty := {
  ref := unit, specificallyOwed := .yes, timing := .agreed ⟨some 8, .yes, .yes⟩ }
private def access : DigitalProductScope.Delivery := {
  event := occurred "Bereitstellung des Grafikarchivs" 10, ref := unit, attributedToTrader := .yes,
  recipient := .directlyTo customer, provided := .accessibleService .yes, quantity := .complete }
private def quality : DigitalProductConformity.Facts := { context := c, duty, mode := .atPoint (.digital access .yes) }
private def notice (label : String) (time : Tick) : ConsumerNotice := ⟨occurred label time, unit, customer, trader, .yes⟩
private def defect := "Falsche Farbausgabe"
private def legalDefect : DefectEvidence := {
  checkedEvent := ⟨occurred "Beleg des Farbfehlers" 12, unit, defect, .yes⟩,
  basis := .separatelyEstablished .yes, stillLegallyRelevant := .yes, updateLiability := .assessedForThisDefect .no }
private def refusal : TraderCurePosition := ⟨⟨occurred "Ordnungsgemäße Nacherfüllung verweigert" 17, unit, defect, .yes⟩, .yes⟩
private def grounds : TerminationGrounds := {
  severity := ⟨.no, .no⟩, refusal := recorded refusal, afterAttempt := noEvent, obviousFutureFailure := noEvent }
private def remedies : DigitalProductDefectRemedies.Facts := {
  ctx := ⟨quality, ⟨unit, defect, .product⟩⟩, defect := legalDefect,
  limitation := { invocationInquiryComplete := .yes, hypotheticalExceptionDefinitelyInapplicable := .yes },
  grounds, termination := noEvent, priorReductionPrecludesTermination := .no,
  cure := {
    options := ⟨[⟨"Belegte Nacherfüllungsart", .yes, .yes, .yes, .yes, .yes⟩], .yes⟩
    information := noEvent, request := noEvent, completion := noEvent, improperConduct := noEvent } }
private def allActors : DeclarationParties := ⟨[customer], [trader], .yes, .yes, .no⟩
private def base : TerminationFacts := { remedies := { facts := remedies }, origin := .absent, endingParties := some allActors }
private def adjustment : ReductionDeclaration := ⟨notice "Minderung-A" 25, defect, .yes, allActors⟩
private def reduction : ReductionFacts := ⟨recorded adjustment, noEvent⟩
private def price : QuotedPrice := ⟨unit, 10000, "Cent", .yes⟩
private def value : Valuation := ⟨unit, 10, 100, 75, "Vergleichseinheiten", .determined, .yes⟩
private def payment (position : String) (amount : Nat) : PaidPrice :=
  ⟨occurred ("Zahlung " ++ position) 15, unit, position, amount, "Cent", "Karte A", customer, trader, .yes⟩
private def account : ReductionAccount := ⟨"Preis A", ⟨value, price, none⟩, recorded (payment "Preis A" 10000), .yes⟩
private def legalDeadline (position : String) (event : Occurrence) (kind : DeadlinePurpose) (last : Tick) : Deadline :=
  ⟨unit, position, event.name, event.atTime, kind, last, .yes⟩
private def reductionDeadline : Deadline := legalDeadline account.id adjustment.notice.event .reductionRefund 39
private def outstandingRefund : RefundPerformance := {
  deadline := some reductionDeadline, actual := noEvent, proposedMethod := some "Karte A", alternative := noEvent,
  unfulfilledAndUnjustifiablyDelayed := .yes }
private def refundFor (a : RefundPerformance) : PositionRefund := ⟨account.id, .reduction, a⟩
private def baseReduction : Facts := ⟨base, reduction, some account, [], [refundFor outstandingRefund], none, none⟩
private def minorReduction : Facts := { baseReduction with termination := {
  base with remedies := { facts := { remedies with grounds := { grounds with severity := ⟨.no, .yes⟩ } } } } }
private def dataOnly : Facts := { baseReduction with termination := {
  base with remedies := { facts := { remedies with ctx := { remedies.ctx with quality := {
    quality with context := { c with price := .noPrice, data := ⟨.no, .yes, .no, .yes⟩ } } } } } } }
private def changedDeclaration (d : ReductionDeclaration) : Facts := { baseReduction with reduction := { reduction with declaration := recorded d } }
private def wrongRecipient := changedDeclaration { adjustment with notice := { adjustment.notice with toParty := "Auskunft D" } }
private def ambiguousAccess := changedDeclaration { adjustment with notice := { adjustment.notice with legallyEffectiveReceipt := .unknown } }
private def lostRight := changedDeclaration { adjustment with parties := { allActors with ceasedForOneBeneficiary := .yes } }
private def onlyComplaint := changedDeclaration { adjustment with expressesDecisionToReducePrice := .no }
private def earlyExercise := changedDeclaration { adjustment with notice := notice "Frühe Minderungswahl" 15 }
private def incompatible : Facts :=
  let other := ⟨occurred "Frühere bindende Wahl" 23, unit, PriorAdjustmentKind.otherReduction, Evidence.yes⟩
  { baseReduction with reduction := { reduction with incompatibleActs := recorded other } }
private def withValues (v : Valuation) : Facts := { baseReduction with reductionAccount := some {
  account with values := { account.values with valuation := v } } }
private def misplacedValuation := withValues { value with assessedAtProvision := 1 }
private def zeroReference := withValues { value with hypotheticalConforming := 0, actual := 0 }
private def estimated := withValues { value with method := .estimate .yes }
private def unassessedEstimate := withValues { value with method := .estimate .unknown }
private def partialPayment : Facts := { baseReduction with reductionAccount := some {
  account with payment := recorded (payment account.id 5000) } }
private def ongoingQuality : DigitalProductConformity.Facts := { quality with mode := .continuous ⟨8, 48⟩ .yes }
private def ongoingRemedies : DigitalProductDefectRemedies.Facts := { remedies with
  ctx := { remedies.ctx with quality := ongoingQuality },
  limitation := { remedies.limitation with periods := {
    remedies.limitation.periods with provision := ⟨some ⟨access.event, unit, .yes⟩⟩ } } }
private def period : PricePeriod := ⟨⟨8, 48⟩, [⟨unit, ⟨12, 22⟩, .yes⟩], .yes, .yes⟩
private def ongoingAccount : ReductionAccount := { account with values := { account.values with continuous := some period } }
private def ongoingReduction : Facts := {
  baseReduction with
  termination := { base with remedies := { facts := ongoingRemedies } }
  reductionAccount := some ongoingAccount }
private def unknownPeriod : Facts := { ongoingReduction with reductionAccount := some {
  ongoingAccount with values := { ongoingAccount.values with continuous := some { period with spansComplete := .unknown } } } }
private def overlappingPeriods : Facts := { ongoingReduction with reductionAccount := some {
  ongoingAccount with values := { ongoingAccount.values with continuous := some { period with
    defectiveSpans := period.defectiveSpans ++ [⟨unit, ⟨20, 23⟩, .yes⟩] } } } }
private def reductionAt (t : Tick) : Facts := { baseReduction with termination := {
  base with remedies := { facts := { remedies with ctx := { remedies.ctx with quality := { quality with context := { c with asOf := t } } } } } } }
private def refundAt (t : Tick) : Repayment :=
  ⟨occurred "Erstattung" t, unit, account.id, 2500, "Cent", "Karte A", trader, customer, .yes, .yes⟩
private def bankAgreement : AlternatePaymentMeans :=
  ⟨occurred "Andere Methode vereinbart" 31, unit, account.id, "Überweisung", .yes, .yes⟩
private def refundVia (agreed : Record AlternatePaymentMeans) : Facts := { baseReduction with refunds := [refundFor {
  outstandingRefund with proposedMethod := some "Überweisung", alternative := agreed }] }
private def lateRefund : Facts := { baseReduction with refunds := [refundFor {
  outstandingRefund with actual := recorded { (refundAt 40) with promptly := .no } }] }
private def onlyPartialRefund : Facts := { baseReduction with refunds := [refundFor {
  outstandingRefund with actual := recorded { (refundAt 39) with amount := 1000 } }] }
private def refundOnDeadline : Facts := { baseReduction with refunds := [refundFor {
  outstandingRefund with actual := recorded (refundAt 39) }] }
private def misanchoredRefund : Facts := { baseReduction with refunds := [refundFor {
  outstandingRefund with deadline := some { reductionDeadline with anchorId := "Andere Erklärung", lastAllowed := 100 } }] }
private def terminationNotice (time : Tick) : DigitalProductDefectRemedies.DefectTermination :=
  ⟨⟨notice "Vertrag beenden" time, .yes, .yes⟩, .digitalComponent, defect⟩
private def endedBase (starting : DigitalProductDefectRemedies.Facts) (time : Tick) : TerminationFacts := { base with
  remedies := { facts := { starting with termination := recorded (terminationNotice time) } }, origin := .defect }
private def ending : TerminationFacts := endedBase remedies 30
private def oneCharge : TerminationAccount := ⟨"Preis A", unit, "Cent", recorded (payment "Preis A" 10000), .individual .yes, .yes, .no⟩
private def ordinaryRefund : RefundPerformance := {
  outstandingRefund with deadline := some (legalDeadline oneCharge.id (terminationNotice 30).declaration.notice.event .terminationRefund 44) }
private def ordinaryEnd : Facts := {
  termination := ending
  endingAccounts := [oneCharge]
  refunds := [⟨oneCharge.id, .endOrdinary, ordinaryRefund⟩] }
private def prematureEnd : Facts := { ordinaryEnd with termination := endedBase remedies 15 }
private def missingParty : Facts := { ordinaryEnd with termination := { ending with endingParties := some {
  allActors with allTradersAddressed := .no } } }
private def endedContinuous : Facts := { ordinaryEnd with termination := endedBase ongoingRemedies 30 }
private def periodCharge (performance : PricePerformance) : TerminationAccount := {
  oneCharge with performance, payment := recorded (payment "Preis A" 2500) }
private def pastDefective : Facts := { endedContinuous with endingAccounts := [periodCharge (.earlierContinuous ⟨12, 22⟩ .yes .yes)] }
private def pastPerformanceOpen : Facts := { endedContinuous with endingAccounts := [periodCharge (.earlierContinuous ⟨12, 22⟩ .unknown .yes)] }
private def pastConforming : Facts := { endedContinuous with endingAccounts := [periodCharge (.earlierContinuous ⟨12, 22⟩ .yes .no)] }
private def futureDischarged : Facts := { endedContinuous with endingAccounts := [periodCharge (.excusedFutureContinuous ⟨30, 48⟩ .yes)] }
private def crossingPeriod : Facts := { endedContinuous with endingAccounts := [periodCharge (.earlierContinuous ⟨25, 35⟩ .yes .yes)] }
private def anotherContract : Facts := { ordinaryEnd with endingAccounts := [{ oneCharge with unit := { unit with contract := "Anderer Vertrag" } }] }
private def wrongAdvanceTime : Facts := { ordinaryEnd with endingAccounts := [{ oneCharge with payment := recorded {
  (payment oneCharge.id 10000) with event := occurred "Neu und zu spät bezahlt" 32 } }] }
private def omission : DigitalProductScope.Facts := {
  context := c, duty, delivery := ⟨[], some 60, .yes⟩,
  nonSupply := { refusal := recorded ⟨occurred "Bereitstellung verweigert" 17, unit, .yes⟩ },
  limitation := ⟨.no, .no, .no⟩, termination := recorded ⟨notice "Aufhebung wegen Nichtbereitstellung" 30, .yes, .yes⟩ }
private def omitted : Facts := { ordinaryEnd with termination := { ending with origin := .omission, omission := some omission } }
private def wholeOmissionDamage : Facts := {
  omitted with termination := {
    omitted.termination with
    origin := .wholeDamagesForOmission
    omission := some {
      omission with
      termination := noEvent
      compensation := {
        responsibleForOmission := .yes
        lossTimingConsistentWithNonSupply := .yes
        loss := { harm := .yes, causedByBreach := .yes, observedAt := some 22, kind := .inLieu }
        wholePerformanceClaim := recorded (notice "Ersatz statt der gesamten Bereitstellung" 30)
        correspondsToEntirePerformance := .yes } } } }
private def omissionOtherDuty : Facts := { omitted with termination := { omitted.termination with omission := some {
  omission with duty := { duty with ref := anotherUnit } } } }
private def authorizedDamages : DigitalProductDefectRemedies.CompensationFacts := {
  breach := recorded ⟨occurred "Vertretene Pflichtverletzung" 12, unit, defect, .yes⟩,
  traderResponsible := .yes, loss := { harm := .yes, causedByBreach := .yes, observedAt := some 18, kind := .inLieu },
  lossArisesFromThisDeficiency := .yes,
  claimed := recorded ⟨notice "Ersatz statt der gesamten Leistung" 30, .whole, defect, .yes⟩,
  previousPerformanceSubjectToRestitution := .yes }
private def recoverOnly : Facts := { ordinaryEnd with termination := {
  base with
  origin := .traderRecoveryForDefect
  remedies := { facts := { remedies with compensation := authorizedDamages } } } }

private def dataCarrier : CarrierFacts := {
  id := "Medium M", unit, provider := trader, deliveredByTrader := recorded (occurred "Medium erhalten" 10),
  physicalMediumForThisDigitalProduct := .yes, demand := recorded {
    event := occurred "Rücksendung des Mediums verlangt" 44, unit, carrier := "Medium M", fromTrader := trader,
    toConsumer := customer, legallyReceived := .yes, actuallyRequestsReturn := .yes },
  deadline := some (legalDeadline "Medium M" (terminationNotice 30).declaration.notice.event .carrierDemand 44) }
private def carrierRequested : Facts := { ordinaryEnd with carrier := some dataCarrier }
private def carryDemandAt (t : Tick) : Record CarrierDemand := dataCarrier.demand.selected.elim noEvent fun d =>
  recorded { d with event := { d.event with atTime := t } }
private def carrierLate : Facts := { ordinaryEnd with carrier := some { dataCarrier with demand := carryDemandAt 45 } }
private def carrierNotRequested : Facts := { ordinaryEnd with carrier := some { dataCarrier with demand := noEvent } }
private def carrierDifferentMedium : Facts := { ordinaryEnd with carrier := some { dataCarrier with unit := anotherUnit } }
private def carrierUnknownDeadline : Facts := { ordinaryEnd with carrier := some { dataCarrier with deadline := some {
  (legalDeadline "Medium M" (terminationNotice 30).declaration.notice.event .carrierDemand 35) with anchorTime := 27 } } }
private def recoveryCarrier : Facts := { recoverOnly with carrier := some {
  dataCarrier with deadline := some (legalDeadline "Medium M" (notice "Ersatz statt der gesamten Leistung" 30).event .carrierDemand 44) } }

private def ownContent : ConsumerContent := {
  id := "Skizzenentwurf", unit, actor := customer, event := occurred "Datei im Dienst erstellt" 14, origin := .createdByConsumer,
  derivedFromUsingTradersProduct := .yes, containsPersonalData := .no, noUseOutsideProductContext := .no,
  relatesOnlyToConsumersUse := .no, traderAggregatedWithOtherData := .no, separationImpossible := .no,
  separationOnlyDisproportionately := .no, otherConsumersCanContinueToUse := .no }
private def requestedContent : ContentDemand := ⟨notice "Export der Skizzen angefordert" 34, ownContent.id, .yes⟩
private def exportedContent : ContentDelivery :=
  ⟨occurred "Export ausgeführt" 37, unit, ownContent.id, trader, customer, .yes, .yes, .yes, .yes, .yes, .yes⟩
private def userBlocking : ProductRestriction := ⟨unit.product, unit, trader, "Produktkonto deaktiviert", .yes, .yes⟩
private def accessFacts : UseFacts := ⟨ownContent, recorded requestedContent, recorded exportedContent, some userBlocking⟩
private def contentAccess : Facts := { ordinaryEnd with uses := some accessFacts }
private def changedContent (content : ConsumerContent) : Facts := { contentAccess with uses := some { accessFacts with content } }
private def isolatedContent := changedContent { ownContent with noUseOutsideProductContext := .yes }
private def useOnlyContent := changedContent { ownContent with relatesOnlyToConsumersUse := .yes }
private def aggregatedOnly := changedContent { ownContent with traderAggregatedWithOtherData := .yes }
private def aggregatedCannot := changedContent { ownContent with traderAggregatedWithOtherData := .yes, separationImpossible := .yes }
private def aggregatedExcessive := changedContent { ownContent with traderAggregatedWithOtherData := .yes, separationOnlyDisproportionately := .yes }
private def jointlyReusable := changedContent { ownContent with origin := .jointlyCreatedByConsumer, otherConsumersCanContinueToUse := .yes }
private def suppliedJointOpen := changedContent { ownContent with origin := .suppliedByConsumer .unknown, otherConsumersCanContinueToUse := .yes }
private def jointlyOthersCannot := changedContent { ownContent with origin := .jointlyCreatedByConsumer, otherConsumersCanContinueToUse := .no }
private def openException := changedContent { ownContent with noUseOutsideProductContext := .unknown }
private def personalContent := changedContent { ownContent with containsPersonalData := .yes }
private def unknownPersonalContent := changedContent { ownContent with containsPersonalData := .unknown }
private def otherContentUnit := changedContent { ownContent with unit := anotherUnit }
private def noContentRequest : Facts := { contentAccess with uses := some { accessFacts with demand := noEvent } }
private def sameMarkContent := changedContent { ownContent with event := occurred "Erstellung möglicherweise gleichzeitig" 30 }
private def blockingBar : Facts := { contentAccess with uses := some { accessFacts with
  measure := some { userBlocking with preservesProvisionOfThisContent := .no } } }
private def unreadableExport : Facts := { contentAccess with uses := some { accessFacts with
  delivery := recorded { exportedContent with machineReadableFormat := .no } } }

private def reductionStatus (f : Facts) := state f.reductionRules
private def endingStatus (f : Facts) := state f.endingRules
private def useStatus (f : Facts) := state (f.uses.toList.flatMap (·.rules f.termination))
private def carrierStatus (f : Facts) := state (f.carrier.toList.flatMap (·.rules f.termination))
private def effectTime (branches : List (Branch String)) (id : String) : Option Tick :=
  (branches.find? (·.id == id)).bind Branch.eventAt

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem effect_requires_declared_choice_and_correct_recipient :
    reductionStatus minorReduction "effective-price-reduction" = some .yes ∧
    reductionStatus minorReduction "minor-defect-still-allows-reduction" = some .yes ∧
    reductionStatus dataOnly "effective-price-reduction" = some .no ∧
    reductionStatus onlyComplaint "effective-price-reduction" = some .no ∧
    reductionStatus wrongRecipient "effective-price-reduction" = some .no ∧
    reductionStatus ambiguousAccess "effective-price-reduction" = some .unknown := by decide

theorem collective_exercise_and_entitlement_at_access :
    reductionStatus baseReduction "reduction-participation" = some .yes ∧
    reductionStatus lostRight "reduction-participation" = some .no ∧
    reductionStatus lostRight "effective-price-reduction" = some .no ∧
    reductionStatus earlyExercise "effective-price-reduction" = some .no ∧
    reductionStatus incompatible "effective-price-reduction" = some .no ∧
    effectTime baseReduction.reductionRules "effective-price-reduction" = some 25 := by decide

theorem statutory_price_ratio_uses_the_provision_time :
    account.values.reducedPrice = ⟨7500, 1, "Cent"⟩ ∧
    reductionStatus baseReduction "adjusted-price" = some .yes ∧
    reductionStatus misplacedValuation "effective-price-reduction" = some .yes ∧
    reductionStatus misplacedValuation "adjusted-price" = some .no ∧
    reductionStatus zeroReference "adjusted-price" = some .no := by decide

theorem continuous_reduction_uses_only_defective_share :
    ongoingAccount.values.reducedPrice = ⟨9375, 1, "Cent"⟩ ∧
    reductionStatus ongoingReduction "continuous-reduction-prorated" = some .yes ∧
    reductionStatus unknownPeriod "adjusted-price" = some .unknown ∧
    reductionStatus overlappingPeriods "adjusted-price" = some .no := by decide

theorem estimation_requires_a_legally_assessed_need :
    reductionStatus estimated "reduction-estimated" = some .yes ∧
    reductionStatus estimated "adjusted-price" = some .yes ∧
    reductionStatus unassessedEstimate "reduction-estimated" = some .unknown := by decide

theorem refund_amount_requires_an_actual_excess_payment :
    account.excess (payment account.id 10000) = ⟨2500, 1, "Cent"⟩ ∧
    reductionStatus baseReduction "refund-overpayment" = some .yes ∧
    reductionStatus baseReduction "refund-promptly-required" = some .yes ∧
    reductionStatus baseReduction "refund-fourteen-day-outer-limit" = some .yes ∧
    reductionStatus partialPayment "refund-overpayment" = some .no := by decide

theorem fixed_limit_and_promptness_are_distinct :
    effectTime baseReduction.reductionRules "refund-starts-at-access" = some 25 ∧
    reductionStatus (reductionAt 34) "refund-promptness-missed" = some .yes ∧
    reductionStatus (reductionAt 34) "refund-fourteen-day-limit-missed" = some .no ∧
    reductionStatus lateRefund "refund-fourteen-day-limit-missed" = some .yes ∧
    reductionStatus refundOnDeadline "refund-fourteen-day-limit-missed" = some .no ∧
    reductionStatus onlyPartialRefund "refund-fourteen-day-limit-missed" = some .yes ∧
    reductionStatus misanchoredRefund "refund-fourteen-day-limit-missed" = some .unknown := by decide

theorem original_means_or_express_cost_free_alternative :
    reductionStatus baseReduction "refund-method-complies" = some .yes ∧
    reductionStatus onlyPartialRefund "refund-method-complies" = some .yes ∧
    reductionStatus (refundVia (recorded bankAgreement)) "refund-method-complies" = some .yes ∧
    reductionStatus (refundVia (recorded { bankAgreement with noConsumerCost := .no })) "refund-method-complies" = some .no ∧
    reductionStatus (refundVia noEvent) "refund-method-complies" = some .no ∧
    reductionStatus baseReduction "refund-cost-recovery-excluded" = some .yes := by decide

theorem evaluated_termination_is_required_for_ordinary_refund :
    endingStatus ordinaryEnd "contract-effectively-ended" = some .yes ∧
    endingStatus ordinaryEnd "termination-participation" = some .yes ∧
    endingStatus ordinaryEnd "ordinary-termination-refund" = some .yes ∧
    endingStatus ordinaryEnd "future-performance-price-claim-extinguished" = some .yes ∧
    endingStatus prematureEnd "ordinary-termination-refund" = some .no ∧
    endingStatus missingParty "contract-effectively-ended" = some .no ∧
    endingStatus anotherContract "ordinary-termination-refund" = some .no ∧
    endingStatus wrongAdvanceTime "ordinary-termination-refund" = some .no := by decide

theorem past_defective_and_discharged_future_periods_are_different :
    endingStatus pastDefective "past-defective-period-price-claim-extinguished" = some .yes ∧
    endingStatus pastDefective "past-defective-period-refund" = some .yes ∧
    endingStatus pastDefective "ordinary-termination-refund" = some .no ∧
    endingStatus pastConforming "past-defective-period-refund" = some .no ∧
    endingStatus pastPerformanceOpen "past-defective-period-refund" = some .unknown ∧
    endingStatus futureDischarged "future-performance-price-claim-extinguished" = some .yes ∧
    endingStatus futureDischarged "ordinary-termination-refund" = some .yes ∧
    endingStatus crossingPeriod "past-defective-period-refund" = some .no := by decide

theorem in_termination_refund_period_starts_with_termination_access :
    effectTime ordinaryEnd.endingRules "refund-starts-at-access" = some 30 ∧
    endingStatus ordinaryEnd "refund-fourteen-day-limit-missed" = some .yes ∧
    endingStatus ordinaryEnd "refund-cost-recovery-excluded" = some .yes := by decide

theorem omission_and_trader_recovery_each_preserve_their_scope :
    endingStatus omitted "contract-effectively-ended" = some .yes ∧
    endingStatus omitted "ordinary-termination-refund" = some .yes ∧
    endingStatus omissionOtherDuty "ordinary-termination-refund" = some .no ∧
    endingStatus wholeOmissionDamage "contract-effectively-ended" = some .no ∧
    endingStatus wholeOmissionDamage "ordinary-termination-refund" = some .yes ∧
    endingStatus recoverOnly "contract-effectively-ended" = some .no ∧
    endingStatus recoverOnly "ordinary-termination-refund" = some .no ∧
    carrierStatus recoveryCarrier "carrier-return-required" = some .yes := by decide

theorem timely_carrier_demand_is_required_for_return_and_its_costs :
    carrierStatus carrierRequested "carrier-return-required" = some .yes ∧
    carrierStatus carrierRequested "trader-pays-carrier-return" = some .yes ∧
    carrierStatus carrierRequested "carrier-return-and-costs-concurrent" = some .yes ∧
    carrierStatus carrierLate "carrier-return-required" = some .no ∧
    carrierStatus carrierDifferentMedium "carrier-return-required" = some .no ∧
    carrierStatus carrierUnknownDeadline "carrier-return-required" = some .unknown ∧
    carrierStatus carrierNotRequested "carrier-return-required" = some .no ∧
    endingStatus carrierNotRequested "ordinary-termination-refund" = some .yes := by decide

theorem product_block_remains_distinct_from_content_provision :
    useStatus contentAccess "consumer-use-prohibited" = some .yes ∧
    useStatus contentAccess "consumer-third-party-access-prohibited" = some .yes ∧
    useStatus contentAccess "trader-can-block-product-use" = some .yes ∧
    useStatus contentAccess "trader-must-provide-content" = some .yes ∧
    useStatus contentAccess "specific-block-preserves-content-access" = some .yes ∧
    useStatus blockingBar "trader-can-block-product-use" = some .yes ∧
    useStatus blockingBar "specific-block-preserves-content-access" = some .no := by decide

theorem first_three_exceptions_apply_to_both_content_questions :
    useStatus isolatedContent "exception-isolated-content" = some .yes ∧
    useStatus isolatedContent "trader-content-use-prohibited" = some .no ∧
    useStatus isolatedContent "content-excluded-from-delivery" = some .yes ∧
    useStatus useOnlyContent "exception-use-only-content" = some .yes ∧
    useStatus useOnlyContent "trader-must-provide-content" = some .no ∧
    useStatus aggregatedCannot "exception-aggregated-content" = some .yes ∧
    useStatus aggregatedExcessive "content-excluded-from-delivery" = some .yes ∧
    useStatus aggregatedOnly "trader-must-provide-content" = some .yes ∧
    useStatus openException "trader-must-provide-content" = some .unknown := by decide

theorem joint_work_can_remain_usable_and_recoverable :
    useStatus jointlyReusable "exception-joint-content" = some .yes ∧
    useStatus jointlyReusable "content-excluded-from-delivery" = some .no ∧
    useStatus jointlyReusable "trader-must-provide-content" = some .yes ∧
    useStatus suppliedJointOpen "trader-must-provide-content" = some .yes ∧
    useStatus suppliedJointOpen "trader-content-use-prohibited" = some .unknown ∧
    useStatus jointlyOthersCannot "trader-content-use-prohibited" = some .yes := by decide

theorem content_identity_and_actual_export_modalities :
    useStatus contentAccess "content-delivery-must-be-free-unhindered-timely-and-readable" = some .yes ∧
    useStatus contentAccess "actual-content-delivery-complies" = some .yes ∧
    useStatus unreadableExport "actual-content-delivery-complies" = some .no ∧
    useStatus personalContent "trader-must-provide-content" = some .no ∧
    useStatus unknownPersonalContent "trader-must-provide-content" = some .unknown ∧
    useStatus otherContentUnit "trader-must-provide-content" = some .no ∧
    useStatus noContentRequest "trader-must-provide-content" = some .no ∧
    useStatus sameMarkContent "trader-must-provide-content" = some .unknown := by decide

private def demo (suffix description : String) (f : Facts) (findings : List (Branch String)) : PackageCase := {
  id := "DIGI-S-" ++ suffix, description, findings, asOf := some f.termination.now,
  issues := ["Die Fallprüfung gilt für die bezeichnete Pflicht und Zahlungsposition. Werturteile, gesetzlich bestimmte Fristgrenzen, Zugänge sowie Rechtsfolgen aus weiteren Normen beruhen auf den jeweils ausgewiesenen Prämissen."] }
private def reduce (id description : String) (f : Facts) := demo id description f f.reductionRules
private def finish (id description : String) (f : Facts) := demo id description f f.endingRules
private def sendBack (id description : String) (f : Facts) :=
  demo id description f (f.endingRules ++ f.carrier.toList.flatMap (·.rules f.termination))
private def exportCase (id description : String) (f : Facts) := demo id description f (f.uses.toList.flatMap (·.rules f.termination))

def cases : List PackageCase := [
  reduce "PRICE" "Minderung geht t25 zu. Preis 10000, Vergleichswerte 100 zu 75 bei Bereitstellung t10. Voll gezahlt vor der Erklärung." baseReduction,
  reduce "MINOR" "Unerheblicher Mangel mit Verweigerung gesetzeskonformer Nacherfüllung und t25 zugegangener Minderung." minorReduction,
  reduce "ONLY-DATA" "Der Verbraucher stellt zu weiteren Zwecken personenbezogene Daten zur Verfügung. Ein Preis ist ausdrücklich ausgeschlossen." dataOnly,
  reduce "WRONG-RECIPIENT" "Minderung wird allein einer anderen Person erklärt." wrongRecipient,
  reduce "ACCESS-OPEN" "Der rechtlich wirksame Zugang der bestimmten Minderungserklärung ist offen." ambiguousAccess,
  reduce "COLLECTIVE-RIGHT-LOST" "Die Parteiakte weist Erlöschen des Rechts für einen bereits identifizierten Berechtigten aus." lostRight,
  reduce "ONLY-COMPLAINT" "Der Verbraucher meldet den Mangel. Die Erklärung enthält nach Fallprämisse keine Minderungswahl." onlyComplaint,
  reduce "PREMATURE-REDUCTION" "Minderung soll t15 zugegangen sein. Der erste gestützte Tatbestand der zweiten Stufe liegt t17." earlyExercise,
  reduce "PRIOR-INCOMPATIBLE-ACT" "Eine wirksame frühere Wahl im gleichen Umfang sperrt die beabsichtigte spätere Minderung." incompatible,
  reduce "VALUATION-AT-CONCLUSION" "Vergleichswerte beziehen sich auf Vertragsschluss t1, die rechtliche Bereitstellung lag t10." misplacedValuation,
  reduce "ZERO-COMPARATOR" "Die Bewertungsakte gibt null als hypothetischen mangelfreien Wert an." zeroReference,
  reduce "ESTIMATE" "Erforderlichkeit und objektive Tragfähigkeit einer Schätzung sind belegt." estimated,
  reduce "ESTIMATE-OPEN" "Die Notwendigkeit der vorgeschlagenen Schätzung ist offen." unassessedEstimate,
  reduce "PARTIAL-PAYMENT" "Gezahlt sind 5000. Der Minderungsbetrag ergibt einen neuen Preis von 7500." partialPayment,
  reduce "CONTINUOUS-PRORATION" "Dauerpreis für t8–48 bei Mangel t12–22, festgestellt gleicher Zeitwert. Wertverhältnis 75 zu 100." ongoingReduction,
  reduce "CONTINUOUS-PERIODS-OPEN" "Vollständigkeit der festgestellten mangelhaften Zeitabschnitte ist offen." unknownPeriod,
  reduce "CONTINUOUS-PERIODS-OVERLAP" "Zwei vorgeschlagene Mangelabschnitte überschneiden sich in der Preisakte." overlappingPeriods,
  reduce "PROMPTNESS-BEFORE-FIXED-LIMIT" "t34 fehlt nach dem konkreten Befund unverzügliche Zahlung, während die kalendarische Grenze t39 noch läuft." (reductionAt 34),
  reduce "REFUND-LATE" "Erst t40 wird vollständig gezahlt. Letzte zulässige Zeit der 14-Tage-Frist ist t39." lateRefund,
  reduce "REFUND-AT-LIMIT" "Erstattung exakt an der kalendarisch bestimmten letzten Zeitmarke t39." refundOnDeadline,
  reduce "REFUND-ONLY-PARTIAL" "Unternehmer erstattet an der letzten Zeitmarke t39 nur 1000 des geschuldeten Mehrbetrags 2500 mit demselben Zahlungsmittel." onlyPartialRefund,
  reduce "REFUND-WRONG-ANCHOR" "Der angebotene Fristbeleg betrifft den Zugang einer anderen Erklärung." misanchoredRefund,
  reduce "ALTERNATIVE-PAYMENT-AGREED" "Kartenersatz durch ausdrücklich vereinbarte kostenfreie Überweisung." (refundVia (recorded bankAgreement)),
  reduce "ALTERNATIVE-PAYMENT-COSTS" "Die vereinbarte Überweisung verursacht Kosten beim Verbraucher." (refundVia (recorded { bankAgreement with noConsumerCost := .no })),
  reduce "ALTERNATIVE-PAYMENT-NOT-AGREED" "Für die abweichende Überweisung fehlt eine entsprechende ausdrückliche Vereinbarung." (refundVia noEvent),
  finish "END-ON-DEFECT" "Beendigung t30 nach verweigerter Nacherfüllung. Zugeordnete Zahlung wurde vorher zur Vertragserfüllung geleistet." ordinaryEnd,
  finish "END-TOO-EARLY" "Beendigungszugang t15 liegt vor Entstehung der Befugnis in t17." prematureEnd,
  finish "END-PARTY-NOT-ADDRESSED" "Eine erforderliche weitere Adressierung für die Beendigung fehlt ausdrücklich." missingParty,
  finish "PAST-DEFECTIVE" "Beendigung t30 nach Dauerbereitstellung. Bereits erbrachter Leistungsabschnitt t12–22 war mangelhaft und ist mit 2500 bezahlt." pastDefective,
  finish "PAST-PERFORMANCE-OPEN" "Preisabschnitt t12–22 ist als mangelhaft bezeichnet. Ob der Unternehmer diesen Dauerabschnitt im gesetzlich vorausgesetzten Sinn erbracht hat, bleibt offen." pastPerformanceOpen,
  finish "PAST-CONFORMING" "Bereits erbrachter und gezahlter Abschnitt t12–22 war vertragsgemäß." pastConforming,
  finish "FUTURE-PREPAYMENT" "Vorauszahlung 2500 auf die infolge der Beendigung entfallene Dauerleistung im Abschnitt t30–48." futureDischarged,
  finish "UNSPLIT-PERIOD" "Als Vergangenheit angesetzter ungeteilter Preisabschnitt t25–35 reicht über den Beendigungsstichtag t30 hinaus." crossingPeriod,
  finish "UNRELATED-PAYMENT" "Der geltend gemachte Preis gehört zu einem anderen Vertrag." anotherContract,
  finish "LATER-PAYMENT" "Zahlung wurde nach dem für diese Abwicklung maßgeblichen Stichtag bewirkt." wrongAdvanceTime,
  finish "END-ON-NON-SUPPLY" "Zugeordnete Nichtbereitstellungsakte trägt wirksame Beendigung um t30." omitted,
  finish "WHOLE-DAMAGES-ON-NON-SUPPLY" "Statt der gesamten ausgebliebenen Bereitstellung wird wirksam Schadensersatz verlangt. Die passende Abwicklung wird gemäß § 327c Absatz 4 Satz 2 entsprechend geprüft." wholeOmissionDamage,
  finish "OMISSION-FOR-OTHER-DUTY" "Die vorgelegte Nichtbereitstellungsakte betrifft eine andere Einzelpflicht." omissionOtherDuty,
  sendBack "CARRIER-ON-LAST-DAY" "Unternehmer fordert Rücksendung seines Mediums bei festgestellter gesetzlicher letzter Zeitmarke t44." carrierRequested,
  sendBack "CARRIER-TOO-LATE" "Rücksendungsverlangen geht erst t45 nach der gesetzlichen Grenze t44 zu." carrierLate,
  sendBack "CARRIER-UNREQUESTED" "Unternehmer verlangt laut vollständiger Fallakte keine Rücksendung." carrierNotRequested,
  sendBack "CARRIER-OTHER-PRODUCT" "Das angesprochene körperliche Medium gehört zu einer anderen Bereitstellung." carrierDifferentMedium,
  sendBack "CARRIER-WRONG-DEADLINE" "Ein Fristnachweis zu einer früheren Erklärung t27 ist dem Verlangen beigefügt." carrierUnknownDeadline,
  sendBack "RECOVERY-INSTEAD-OF-PERFORMANCE" "Wirksames Verlangen nach Schadensersatz statt der gesamten Leistung wegen Mangels. Unternehmer macht Rückforderungsrecht für sein Medium geltend." recoveryCarrier,
  exportCase "CONTENT-AVAILABLE" "Vom Verbraucher im Dienst erstellter nicht personenbezogener Inhalt. Verlangen t34 und gesetzeskonformer Export t37. Getrennter Exportweg bleibt nach Produktsperre offen." contentAccess,
  exportCase "CONTENT-ISOLATED" "Inhalt hat außerhalb des Kontextes des Produkts keinen Nutzen." isolatedContent,
  exportCase "CONTENT-USE-ONLY" "Der Inhalt hängt ausschließlich mit der eigenen Nutzung des Produkts zusammen." useOnlyContent,
  exportCase "CONTENT-AGGREGATED-ONLY" "Der Unternehmer hat den Inhalt aggregiert. Eine verhältnismäßige Trennung bleibt möglich." aggregatedOnly,
  exportCase "CONTENT-NOT-SEPARABLE" "Aggregierter Inhalt kann nicht disaggregiert werden." aggregatedCannot,
  exportCase "CONTENT-EXCESSIVE-SEPARATION" "Verbindung mit anderen Daten ist nur mit unverhältnismäßigem Aufwand umkehrbar." aggregatedExcessive,
  exportCase "CONTENT-JOINT" "Gemeinsam erstellter Inhalt kann von anderen Verbrauchern weiter genutzt werden." jointlyReusable,
  exportCase "CONTENT-SUPPLIED-JOINT-OPEN" "Verbraucher hat den Inhalt bereitgestellt. Gemeinsame Erzeugung ist offen. Die drei vom Export ausschließenden Ausnahmen sind ausdrücklich widerlegt." suppliedJointOpen,
  exportCase "CONTENT-JOINT-BUT-NO-USE" "Gemeinsame Erstellung ist belegt. Andere Verbraucher können den Inhalt nicht weiternutzen." jointlyOthersCannot,
  exportCase "CONTENT-EXCEPTION-OPEN" "Der Nutzen des Inhalts außerhalb des Produktkontextes ist offen." openException,
  exportCase "CONTENT-PERSONAL" "Der bezeichnete Inhalt enthält personenbezogene Daten." personalContent,
  exportCase "CONTENT-PERSONAL-OPEN" "Die rechtlich erhebliche Personenbeziehbarkeit des Inhalts ist offen." unknownPersonalContent,
  exportCase "CONTENT-OTHER-DUTY" "Inhalt stammt aus einem anderen digitalen Leistungsteil." otherContentUnit,
  exportCase "CONTENT-NOT-REQUESTED" "Es wurde laut vollständiger Fallakte kein Export verlangt." noContentRequest,
  exportCase "CONTENT-COINCIDENT-TIME" "Dateierstellung und Vertragsbeendigung tragen dieselbe Zeitmarke. Ihre Reihenfolge ist offen." sameMarkContent,
  exportCase "CONTENT-ACCESS-BLOCKED" "Geplante Kontosperre würde auch den geschuldeten gesonderten Inhaltsexport unterbinden." blockingBar,
  exportCase "CONTENT-NOT-MACHINE-READABLE" "Tatsächlicher Export ist gängig und kostenfrei, sein Format ist ausdrücklich nicht maschinenlesbar." unreadableExport]

end Examples

def package : Package :=
  ⟨"digital-product-settlement", "Minderung, Abwicklung und Inhalte digitaler Produkte nach §§ 327n–327p BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductSettlement
