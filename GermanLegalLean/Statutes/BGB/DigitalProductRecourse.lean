import GermanLegalLean.Statutes.BGB.DigitalProductDefectRemedies
import GermanLegalLean.Statutes.BGB.PurchaseSupplierRecourse

namespace GermanLegalLean.BGB.DigitalProductRecourse

open DigitalProductScope (UnitRef ConsumerNotice)
open DigitalProductDefectRemedies (CaseContext DefectRef ProvisionReference DefectShowing)
open DigitalProductConformity (UpdateRef)
open PerformanceBreach (Occurrence Record)
open ConsumerContractScope (RoleEvidence)

abbrev Quality := DigitalProductConformity.Facts
abbrev SupplyContext := DigitalProductScope.Context
abbrev scopeId := "bgb.327t.1.digital-business-supply-chain-scope"
abbrev supplyPartnerId := "bgb.327u.1.1.supplying-contractual-partner"
abbrev omissionId := "bgb.327u.1.1.expenses-caused-by-omission-and-exercise"
abbrev cureExpenseId := "bgb.327u.1.2.required-cure-expenses"
abbrev priorDefectId := "bgb.327u.1.2.defect-at-distributor-supply"
abbrev updateBreachId := "bgb.327u.1.2.distributor-caused-statutory-update-breach"
abbrev sixMonthsId := "bgb.327u.2.1.six-month-limitation"
abbrev omissionStartId := "bgb.327u.2.2.1.clock-starts-at-exercise"
abbrev cureStartId := "bgb.327u.2.2.2.clock-starts-at-cure-fulfilment"
abbrev presumptionId := "bgb.327u.3.1.presumptions-starting-at-consumer-supply"
abbrev priorAgreementId := "bgb.327u.4.1.no-reliance-on-prior-detrimental-agreement"
abbrev circumventionId := "bgb.327u.4.2.protection-against-circumvention"
abbrev commercialNoticeId := "bgb.327u.5.1.commercial-defect-notice-unaffected"
abbrev tierId := "bgb.327u.6.1.corresponding-recourse-through-each-entrepreneur-link"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def unresolved (source label : String) : Guard := premise source label .unknown
private def branch (id subject outcome : String) (sources : List String) (condition : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources, subject, outcome, condition, if condition.established then t else none⟩

private def toEvidence (condition : Guard) : Evidence :=
  if condition.established then .yes else if condition.established false then .no else
  if condition.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

inductive ProviderContractTime where
  | from2022 | earlier | unknown | disputed
  deriving Repr

def ProviderContractTime.applicable (value : ProviderContractTime) : Guard :=
  premise scopeId "Dieser Unternehmervertrag wurde nach Art. 229 § 57 Absatz 4 EGBGB ab dem 1. Januar 2022 geschlossen" (match value with
    | .from2022 => .yes | .earlier => .no | .unknown => .unknown | .disputed => .disputed)

structure ConsumerEndpoint where
  chain : String
  quality : Quality
  finalTransaction : Occurrence
  finalForThisProductInChain : Evidence := .unknown
  transitionForSection445c : Evidence := .unknown
  deriving Repr

def ConsumerEndpoint.contract (e : ConsumerEndpoint) : String := e.quality.context.contract.id

def ConsumerEndpoint.product (e : ConsumerEndpoint) : String := e.quality.context.product.id

def ConsumerEndpoint.unit (e : ConsumerEndpoint) : UnitRef := e.quality.duty.ref

def ConsumerEndpoint.retailer (e : ConsumerEndpoint) : String := e.quality.context.contract.business

def ConsumerEndpoint.now (e : ConsumerEndpoint) : Tick := e.quality.context.asOf

def ConsumerEndpoint.identifies (e : ConsumerEndpoint) (source : String) : Guard :=
  .all [.check "Lieferkette, Endvertrag und bestimmte digitale Pflicht sind bezeichnet" (!e.chain.isEmpty && !e.finalTransaction.name.isEmpty),
    .check "Abschlussereignis gehört zu dem bezeichneten Verbrauchervertrag" (e.finalTransaction.atTime == e.quality.context.contract.atTime),
    e.finalTransaction.observed e.now "Abschluss des letzten Verbrauchervertrags der bezeichneten Vertriebskette" [source],
    premise source "Dieser Vertrag ist für diesen Leistungsgegenstand Endvertrag der konkreten Kette" e.finalForThisProductInChain]

def ConsumerEndpoint.scope (e : ConsumerEndpoint) : Guard := .all [e.identifies scopeId, e.quality.scope]

def ConsumerEndpoint.toPurchaseEnd (e : ConsumerEndpoint) : PurchaseSupplierRecourse.ChainEnd := {
  chain := e.chain, contract := e.contract, thing := e.product, finalTransaction := e.finalTransaction, assessment := e.now,
  inThisChain := toEvidence (e.identifies PurchaseSupplierRecourse.digitalExclusionSource), pinnedRegimeApplies := e.transitionForSection445c,
  kind := .consumerDigitalProduct (toEvidence e.quality.scope) }

structure ProviderAgreement where
  id : String
  chain : String
  unit : UnitRef
  creditor : String
  supplier : String
  formed : Occurrence
  creditorCapacity : RoleEvidence := .given .unknown
  supplierCapacity : RoleEvidence := .given .unknown
  dates : ProviderContractTime := .unknown
  effective : Evidence := .unknown
  aidsThisConsumerSupply : Evidence := .unknown
  supplierOwesThisProvision : Evidence := .unknown
  deriving Repr

def ProviderAgreement.belongs (a : ProviderAgreement) (e : ConsumerEndpoint) (creditor : String) : Guard :=
  .all [.check "Anschlussvertrag gehört für diese Pflicht derselben Vertriebskette und genau dem nächstliegenden Abnehmer an"
      (!a.id.isEmpty && a.id != e.contract && a.formed.name == a.id && !a.supplier.isEmpty && a.supplier != creditor &&
        a.unit == e.unit && a.chain == e.chain && a.creditor == creditor),
    a.formed.observed e.now "Abschluss des bezeichneten Unternehmensvertrags" [scopeId],
    premise scopeId "Dieser konkrete Vertrag ist wirksam geschlossen" a.effective,
    premise scopeId "Der konkrete Unternehmervertrag dient der Bereitstellung für den bezeichneten Verbrauchervertrag" a.aidsThisConsumerSupply]

def ProviderAgreement.traders (a : ProviderAgreement) (e : ConsumerEndpoint) : Guard :=
  .all [a.creditorCapacity.guard a.creditor a.id a.formed.atTime e.now false,
    a.supplierCapacity.guard a.supplier a.id a.formed.atTime e.now false]

structure Chain where
  endpoint : ConsumerEndpoint
  levels : List ProviderAgreement
  deriving Repr

private def contiguous (e : ConsumerEndpoint) (buyer : String) (actors contracts : List String) : List ProviderAgreement → Guard
  | [] => .top
  | step :: rest => .all [step.belongs e buyer,
      .check "Die abgegrenzte Folge enthält an dieser Stufe weder einen bereits verwendeten Vertrag noch einen Kreisschluss"
        (!contracts.contains step.id && !actors.contains step.supplier),
      contiguous e step.supplier (step.supplier :: actors) (step.id :: contracts) rest]

def Chain.current (c : Chain) : Option ProviderAgreement := c.levels.getLast?

def Chain.lower (c : Chain) : Option ProviderAgreement :=
  match c.levels.reverse with
  | _ :: lower :: _ => some lower
  | _ => none

def Chain.scope (c : Chain) : Guard :=
  .all [c.endpoint.scope,
    .check "Mindestens ein vorgelagerter Vertrag für denselben Leistungsgegenstand ist bezeichnet" (!c.levels.isEmpty),
    contiguous c.endpoint c.endpoint.retailer [c.endpoint.retailer, c.endpoint.quality.context.contract.customer]
      [c.endpoint.contract] c.levels,
    match c.current with
    | some agreement => .all [agreement.traders c.endpoint, agreement.dates.applicable]
    | none => unresolved scopeId "Unternehmerrollen und zeitliche Zuordnung des bezeichneten Vertriebsvertrags"]

def Chain.provider (c : Chain) : Guard :=
  .all [c.scope, match c.current with
    | some current => premise supplyPartnerId "Vertriebspartner schuldet seinem konkreten Abnehmer genau die bezeichnete Bereitstellung"
        current.supplierOwesThisProvision
    | none => unresolved supplyPartnerId "Vertragspartner mit Pflicht zur digitalen Bereitstellung"]

structure Incident where
  unit : UnitRef
  issue : String
  deriving BEq, Repr

inductive ClaimRoute where
  | omission | cure
  deriving BEq, Repr

structure GroundEvent where
  event : Occurrence
  agreement : String
  issue : Incident
  party : String
  deriving Repr

def GroundEvent.atStep (event : GroundEvent) (c : Chain) (incident : Incident) (source description : String)
    (cutoff : Tick) (supplier : Bool := true) : Guard :=
  match c.current with
  | some step => .all [.check "Vorgang gehört zur konkreten Stufe, digitalen Leistung, Rechtsfrage und zuständigen Person"
        (event.agreement == step.id && event.issue == incident && !incident.issue.isEmpty && !event.event.name.isEmpty &&
         (if supplier then step.supplier else step.creditor) == event.party && c.endpoint.unit == incident.unit),
      event.event.observed cutoff description [source]]
  | none => unresolved source "Vertriebsstufe und Bezug des Vorgangs"

private def sameConsumer (endpoint : ConsumerEndpoint) (c : SupplyContext) (unit : UnitRef) : Guard :=
  let original := endpoint.quality.context
  .all [.check "Verbraucherbefund gehört zum selben Vertrag, Zeitpunkt, Produkt und genau dieser Pflicht"
      (unit == endpoint.unit && c.contract.id == original.contract.id && c.product.id == original.product.id &&
        c.contract.customer == original.contract.customer && c.contract.business == original.contract.business &&
        c.contract.atTime == original.contract.atTime && c.asOf == original.asOf && c.price == original.price),
    endpoint.quality.scope]

structure OmissionCause where
  conduct : GroundEvent
  causedOmissionOfThisSupply : Evidence := .unknown
  deriving Repr

def OmissionCause.qualifies (o : OmissionCause) (c : Chain) (issue : Incident) (endAt : Tick) : Guard :=
  .all [o.conduct.atStep c issue omissionId "Zugeordnete Handlung oder Unterlassung des Vertriebspartners" endAt,
    premise omissionId "Vorgang dieses Vertriebspartners hat die unterbliebene Bereitstellung beim Verbraucher verursacht"
      o.causedOmissionOfThisSupply]

structure ProviderDelivery where
  transaction : GroundEvent
  recipient : String
  legallyProvided : Evidence := .unknown
  sameProductExtentAsConsumerSupply : Evidence := .unknown
  deriving Repr

def ProviderDelivery.qualifies (d : ProviderDelivery) (c : Chain) (issue : Incident) (cutoff : Tick) : Guard :=
  .all [d.transaction.atStep c issue priorDefectId "Tatsächliche Bereitstellung durch diesen Vertriebspartner" cutoff,
    (match c.current with
      | some step => .check "Bereitstellung erfolgte rechtlich gegenüber dem Abnehmer dieser Stufe im bezeichneten Vertrag"
          (d.recipient == step.creditor && step.formed.atTime ≤ d.transaction.event.atTime)
      | none => unresolved priorDefectId "Abnehmer und Vertrag dieser Bereitstellung"),
    premise priorDefectId "Vorgang ist rechtlich maßgebliche Bereitstellung durch genau diesen Vertriebspartner" d.legallyProvided,
    premise priorDefectId "Dieselbe rechtlich erhebliche Leistung und Version gelangen in die geprüfte Verbraucherbereitstellung"
      d.sameProductExtentAsConsumerSupply]

inductive UpdateMode where
  | provision | information
  deriving BEq, Repr

structure UpdateOmission where
  conduct : GroundEvent
  update : UpdateRef
  mode : UpdateMode
  causedThisStatutoryFailure : Evidence := .unknown
  claimedDefectIsThisUpdateFailure : Evidence := .unknown
  deriving Repr

def UpdateOmission.qualifies (failure : UpdateOmission) (c : Chain) (issue : Incident) (cutoff : Tick) : Guard :=
  let q := c.endpoint.quality
  let observedThrough := { q.context with asOf := cutoff }
  .all [failure.conduct.atStep c issue updateBreachId "Rechtlich erheblicher Vorgang für die unterbliebene gesetzliche Aktualisierung" cutoff,
    .check "Update ist der bezeichneten Pflicht des Verbraucherendvertrags zugeordnet" (failure.update.unit == issue.unit && !failure.update.id.isEmpty),
    premise updateBreachId "Vertriebspartner hat gerade diese Verletzung der gesetzlichen Aktualisierungspflicht des Unternehmers verursacht"
      failure.causedThisStatutoryFailure,
    premise updateBreachId "Der geltend gemachte Mangel ist mit dieser gesetzlichen Verletzung rechtlich identisch"
      failure.claimedDefectIsThisUpdateFailure,
    match q.statutoryUpdates.filter (·.update == failure.update) with
    | [update] => .all [update.necessary observedThrough q.duty q.mode q.expectedUpdatePeriod,
        .deny (match failure.mode with
          | .provision => update.providedOnTime observedThrough
          | .information => update.informedOnTime observedThrough)]
    | [] => .all [.deny (premise updateBreachId "Liste der einschlägigen gesetzlichen Aktualisierungen für diesen Vorgang ist vollständig" q.statutoryUpdatesComplete),
        unresolved updateBreachId "Gesetzlicher Aktualisierungstatbestand nach § 327f Absatz 1"]
    | _ => unresolved updateBreachId "Mehrere Feststellungen zum selben gesetzlichen Update sind noch abzugleichen"]

structure ConsumerYearWindow where
  unit : UnitRef
  consumerSupplyTime : Tick
  endsBefore : Tick
  legalCalculation : Evidence := .unknown
  deriving Repr

def ConsumerYearWindow.contains (w : ConsumerYearWindow) (issue : Incident) (start time : Tick) : Guard :=
  if w.unit == issue.unit && w.consumerSupplyTime == start then
    .all [.check "Rechtlich bestimmtes Ende des Vermutungsjahres liegt nach der Bereitstellung an den Verbraucher" (start < w.endsBefore),
      premise presumptionId "Das erste ausgeschlossene Fristende des Jahres ist kalendarisch ermittelt" w.legalCalculation,
      match w.legalCalculation with
      | .yes => .check "Abweichung zeigt sich innerhalb des ab Verbraucherbereitstellung laufenden Jahres"
          (start ≤ time && time < w.endsBefore)
      | _ => unresolved presumptionId "Geprüfte letzte Zeitgrenze des Vermutungsjahres"]
  else unresolved presumptionId "Dieser Jahresbeleg benutzt einen anderen Bereitstellungsbeginn oder Gegenstand"

structure RecoursePresumption where
  showing : Record DefectShowing := {}
  consumerProvision : ProvisionReference := {}
  oneYear : Option ConsumerYearWindow := none
  acceptedCounterproof : Evidence := .unknown
  deriving Repr

def matchesConsumerDefect (ctx : CaseContext) (c : Chain) (incident : Incident) : Guard :=
  .all [sameConsumer c.endpoint ctx.quality.context ctx.quality.duty.ref,
    .check "Verbraucherbefund und Rückgriff betreffen genau denselben geltend gemachten Mangel"
      (ctx.defect.unit == incident.unit && ctx.defect.label == incident.issue)]

inductive PresumptionPath where
  | individual | continuous
  deriving BEq, Repr

def RecoursePresumption.withConsumerWindow (p : RecoursePresumption) (c : Chain) (ctx : CaseContext)
    (issue : Incident) (delivery : ProviderDelivery) (shown : DefectShowing) (route : PresumptionPath) : Guard :=
  let now := c.endpoint.now
  .all [matchesConsumerDefect ctx c issue,
    p.consumerProvision.verified ctx now,
    shown.shown ctx now presumptionId,
    match p.consumerProvision.time ctx with
    | none => unresolved presumptionId "Zeit der tatsächlichen maßgeblichen Bereitstellung an den Verbraucher"
    | some start => .all [delivery.qualifies c issue start,
        match route, ctx.quality.mode with
        | .individual, .atPoint _ => match p.oneYear with
          | some ending => ending.contains issue start shown.event.event.atTime
          | none => unresolved presumptionId "Mit der Bereitstellung an den Verbraucher verbundenes rechtliches Ende des Vermutungsjahres"
        | .continuous, .continuous period _ =>
            .all [ctx.quality.mode.continuousAgreed ctx.quality.context,
              .check "Abweichung zeigt sich während der tatsächlich beim Verbraucher begonnenen und noch andauernden Bereitstellung"
                (start ≤ shown.event.event.atTime && period.contains shown.event.event.atTime)]
        | .individual, .continuous .. | .continuous, .atPoint _ => .bottom
        | _, .unknown => unresolved presumptionId "Für die Vermutung einschlägige Bereitstellungsart"
        | _, .disputed => premise presumptionId "Bereitstellungsart der Verbraucherleistung ist streitig" .disputed]]

def RecoursePresumption.supports (p : RecoursePresumption) (c : Chain) (ctx : CaseContext) (issue : Incident)
    (deliveries : Record ProviderDelivery) (route : PresumptionPath) : Guard :=
  .all [c.provider,
    p.showing.guard "Rechtlich relevante Abweichung im Verbraucherverhältnis" [presumptionId] (fun actual =>
      deliveries.guard "Relevante Bereitstellung durch den Vertriebspartner zum Verbraucherprodukt" [presumptionId] (fun delivered =>
        p.withConsumerWindow c ctx issue delivered actual route)),
    .deny (premise presumptionId "Gegenbeweis hat die für den bezeichneten Befund geprüfte Vermutung entkräftet" p.acceptedCounterproof)]

inductive EarlierDefectEvidence where
  | atSupplierDelivery (defectEstablished : Evidence)
  | proceduralPresumption (legalUseForThisSupplierDelivery : Evidence)
  | unknown | disputed
  deriving Repr

structure CureFulfilment where
  finalEvent : Occurrence
  unit : UnitRef
  defect : String
  allClaimsUnder327lOneSatisfied : Evidence := .unknown
  deriving Repr

def CureFulfilment.qualifies (s : CureFulfilment) (c : Chain) (i : Incident)
    (retail : DigitalProductDefectRemedies.Facts) : Guard :=
  .all [matchesConsumerDefect retail.ctx c i,
    .check "Erfüllung ist diesem Verbraucher, der konkreten digitalen Pflicht und dem selben Mangel zugeordnet"
      (s.unit == i.unit && s.defect == i.issue && !s.finalEvent.name.isEmpty),
    s.finalEvent.observed c.endpoint.now "Vollständige Erfüllung der Ansprüche nach § 327l Absatz 1" [cureStartId],
    retail.cure.requested retail.ctx s.finalEvent.atTime,
    retail.cure.stateRestored retail.ctx s.finalEvent.atTime,
    premise cureStartId "Auch erforderliche Aufwendungen und weitere Ansprüche nach § 327l Absatz 1 sind vollständig erfüllt"
      s.allClaimsUnder327lOneSatisfied]

structure EarlierLeg where
  agreement : String
  path : ClaimRoute
  incident : Incident
  lowerClaimant : String
  liableToLowerClaimant : String
  claimAsserted : Record Occurrence := {}
  claimSatisfied : Record Occurrence := {}
  legallyCorrespondsToSameConsumerRecourse : Evidence := .unknown
  actualOutlayOnThisLegCausedByThatClaim : Evidence := .unknown
  deriving Repr

def EarlierLeg.targets (lower : EarlierLeg) (c : Chain) (i : Incident) (kind : ClaimRoute) : Guard :=
  match c.lower, c.current with
  | some prior, some current => .all [
      .check "Vorstufe ist der unmittelbare beauftragende Vertragspartner in derselben Vertriebskette mit genau diesem Fall"
        (lower.agreement == prior.id && lower.lowerClaimant == prior.creditor && lower.liableToLowerClaimant == current.creditor &&
          lower.incident == i && lower.path == kind),
      premise tierId "Die konkrete Verpflichtung gegenüber dem unmittelbaren Abnehmer entspricht dem bezeichneten Aufwendungsersatz"
        lower.legallyCorrespondsToSameConsumerRecourse,
      premise tierId "Gerade diese Verpflichtung hat den eigenen Aufwand des Rückgriffsgläubigers verursacht"
        lower.actualOutlayOnThisLegCausedByThatClaim]
  | _, _ => unresolved tierId "Für den Anschlussanspruch notwendige Identität der vorgelagerten und nachfolgenden Vertragsstufen"

def EarlierLeg.assertion (lower : EarlierLeg) (c : Chain) (i : Incident) (kind : ClaimRoute) (t : Tick) : Guard :=
  .all [lower.targets c i kind,
    lower.claimAsserted.guard "Geltendmachung durch den unmittelbaren Abnehmer in der unteren Stufe" [tierId]
      (fun act => .all [.check "Die wirksame Geltendmachung auf der Vorstufe ist bezeichnet" !act.name.isEmpty,
        act.observed t "Wirksame Geltendmachung des einschlägigen Anspruchs in der unteren Stufe" [tierId]])]

def EarlierLeg.satisfaction (lower : EarlierLeg) (c : Chain) (i : Incident) (t : Tick) : Guard :=
  .all [lower.targets c i .cure,
    lower.claimSatisfied.guard "Vollständige Erfüllung des Anspruchs des unmittelbaren Abnehmers auf der unteren Stufe" [tierId]
      (fun act => .all [.check "Rechtlich vollständige Erfüllung auf der Vorstufe ist bezeichnet" !act.name.isEmpty,
        act.observed t "Der Anspruch des unmittelbaren Abnehmers auf der unteren Stufe ist tatsächlich rechtlich erfüllt" [tierId],
        lower.assertion c i .cure act.atTime])]

structure Expense where
  transaction : GroundEvent
  id : String
  route : ClaimRoute
  downstreamCreditor : String
  actuallyIncurred : Evidence := .unknown
  legallyRequiredFromThisClaimant : Evidence := .unknown
  amount : Option Nat := none
  valueUnit : String := ""
  amountDetermined : Evidence := .unknown
  deriving Repr

structure ExpenseClaimKey where
  id : String
  creditor : String
  downstreamCreditor : String
  costEvent : String
  incurredAt : Tick
  amount : Option Nat
  valueUnit : String
  deriving BEq, Repr

def Expense.claimKey (expense : Expense) : ExpenseClaimKey :=
  ⟨expense.id, expense.transaction.party, expense.downstreamCreditor,
    expense.transaction.event.name, expense.transaction.event.atTime, expense.amount, expense.valueUnit⟩

def Expense.belongs (expense : Expense) (c : Chain) (i : Incident) (route : ClaimRoute) (source : String) : Guard :=
  .all [expense.transaction.atStep c i source "Dem rückgriffnehmenden Unternehmer entstandener Aufwand" c.endpoint.now false,
    .check "Aufwand gehört zum bezeichneten Anspruchszweig und zur unmittelbaren Abnehmerbeziehung"
      (!expense.id.isEmpty && expense.route == route && expense.downstreamCreditor ==
        (c.lower.elim c.endpoint.quality.context.contract.customer (·.creditor))),
    premise source "Dem Anspruchsteller ist gerade dieser Aufwand rechtlich tatsächlich entstanden" expense.actuallyIncurred,
    premise source "Der Aufwand war im bezeichneten Umfang gegenüber dem konkreten Abnehmer zu tragen" expense.legallyRequiredFromThisClaimant]

def Expense.quantified (expense : Expense) (source : String) : Guard :=
  .all [premise source "Die konkrete Aufwendung ist der Höhe nach in der bezeichneten Einheit rechtlich festgestellt" expense.amountDetermined,
    match expense.amount with
    | some value => .check "Anerkannter Erstattungsbetrag ist positiv und in einer bestimmten Einheit angegeben" (0 < value && !expense.valueUnit.isEmpty)
    | none => unresolved source "Verifizierter Betrag der konkret entstandenen Aufwendung"]

structure CommercialReview where
  review : GroundEvent
  outcome : PurchaseSupplierRecourse.HGBOutcome
  legallyDeterminedHere : Evidence := .unknown
  deriving Repr

def CommercialReview.allows (review : CommercialReview) (c : Chain) (i : Incident) (permitted : Bool) : Guard :=
  .all [review.review.atStep c i commercialNoticeId "Handelsrechtlicher Befund zur konkreten Lieferung und Rechtsfrage"
      c.endpoint.now,
    premise commercialNoticeId (match review.outcome with
      | .noBilateralCommercialSale => "Anwendbarkeit des § 377 HGB im konkret geprüften Fall gesetzlich verneint"
      | .rightsReserved => "Rechte nach Untersuchung oder rechtzeitiger Mangelanzeige für diese Lieferung gewahrt"
      | .sellerCannotRelyBecauseFraud => "Vertriebspartner kann sich wegen konkret zugeordneter Arglist nicht auf § 377 HGB berufen"
      | .approvalFictionBlocks => "Gesetzliche Genehmigungswirkung nach § 377 HGB sperrt diesen Rückgriff wegen des bezeichneten Mangels")
      review.legallyDeterminedHere,
    .check "Die geprüfte Geschäftsfolge entspricht dem konkreten handelsrechtlichen Befund"
      ((review.outcome != .approvalFictionBlocks) == permitted)]

structure ClaimAssertion where
  action : GroundEvent
  respondent : String
  expense : String
  legallyAssertedThisClaim : Evidence := .unknown
  deriving Repr

def ClaimAssertion.qualifies (a : ClaimAssertion) (c : Chain) (issue : Incident) (expense : Expense) (cutoff : Tick) (source : String) : Guard :=
  .all [a.action.atStep c issue source "Geltendmachung des konkreten Aufwendungsersatzanspruchs gegenüber dem Vertriebspartner" cutoff false,
    match c.current with
    | some active => .check "Geltendmachung betrifft gerade den Schuldner und denselben Aufwendungsersatzanspruch"
        (a.respondent == active.supplier && a.expense == expense.id && expense.transaction.event.atTime ≤ a.action.event.atTime)
    | none => unresolved source "Konkreter Anspruchsgegner und Aufwendung",
    premise source "Der Aufwendungsersatzanspruch wurde im konkreten Rechtsverhältnis rechtlich geltend gemacht" a.legallyAssertedThisClaim]

structure Waiver where
  action : GroundEvent
  creditor : String
  expense : String
  actualAgreement : Evidence := .unknown
  restrictsOneToThreeToCreditorDisadvantage : Evidence := .unknown
  beforeAssertionAtSameMark : Evidence := .unknown
  deriving Repr

structure AvoidanceDesign where
  action : GroundEvent
  creditor : String
  expense : String
  circumventsOneToThreeInThisCase : Evidence := .unknown
  beforeAssertionAtSameMark : Evidence := .unknown
  deriving Repr

structure LimitationStart where
  marker : Occurrence
  route : ClaimRoute
  agreement : String
  deriving Repr

structure SixMonths where
  agreement : String
  matter : Incident
  route : ClaimRoute
  claim : ExpenseClaimKey
  anchorId : String
  anchorTime : Tick
  endsBefore : Tick
  legalCalculation : Evidence := .unknown
  generalLimitationLawIncluded : Evidence := .unknown
  deriving Repr

def SixMonths.elapsed (boundary : SixMonths) (issue : Incident) (given : LimitationStart) (claim : ExpenseClaimKey) (cutoff : Tick) : Guard :=
  if boundary.claim == claim && boundary.agreement == given.agreement && boundary.matter == issue && boundary.route == given.route &&
      boundary.anchorId == given.marker.name && boundary.anchorTime == given.marker.atTime then
    .all [.check "Erste ausgeschlossene Zeitmarke liegt nach dem wirksamen Beginn" (given.marker.atTime < boundary.endsBefore),
      premise sixMonthsId "Sechsmonatige Frist kalendarisch für diesen Beginn bestimmt" boundary.legalCalculation,
      premise sixMonthsId "Allgemeine Verjährungsvorschriften sind für diese Aufwendungsposition rechtlich berücksichtigt"
        boundary.generalLimitationLawIncluded,
      if boundary.legalCalculation == .yes && boundary.generalLimitationLawIncluded == .yes then
        .check "Rechtliches Ende der Sechsmonatsfrist ist erreicht" (boundary.endsBefore ≤ cutoff)
      else unresolved sixMonthsId "Rechtlich bindende Grenze unter Berücksichtigung der allgemeinen Verjährung"]
  else unresolved sixMonthsId "Fristbeleg ist einem anderen Aufwendungsanspruch, Fristbeginn oder Vertragsglied zugeordnet"

structure LimitationInvocation where
  action : GroundEvent
  expense : ExpenseClaimKey
  creditor : String
  assertedDefenceForThisClaim : Evidence := .unknown
  remainsEffectiveAfterExpiryDespitePriorInvocation : Evidence := .no
  deriving Repr

def LimitationInvocation.qualifies (reply : LimitationInvocation) (c : Chain) (i : Incident) (expense : Expense) : Guard :=
  .all [reply.action.atStep c i sixMonthsId "Geltend gemachte Verjährungseinrede des konkreten Schuldners" c.endpoint.now,
    match c.current with
    | some active => .check "Einrede betrifft diese Aufwendung und den unmittelbaren Abnehmer der Stufe"
        (reply.expense == expense.claimKey && reply.creditor == active.creditor)
    | none => unresolved sixMonthsId "Konkreter Gläubiger der Forderung und Einredenbezug",
    premise sixMonthsId "Die Einrede betrifft die konkrete Forderung nach § 327u" reply.assertedDefenceForThisClaim]

structure Facts where
  chain : Chain
  incident : Incident
  expense : Expense
  omission : Option DigitalProductScope.Facts := none
  cure : Option DigitalProductDefectRemedies.Facts := none
  omissionCause : Record OmissionCause := {}
  deliveries : Record ProviderDelivery := {}
  earlierDefect : EarlierDefectEvidence := .unknown
  updateCause : Record UpdateOmission := {}
  presumption : RecoursePresumption := {}
  cureFulfilment : Record CureFulfilment := {}
  earlierLeg : Option EarlierLeg := none
  limitation : Option SixMonths := none
  invoked : Record LimitationInvocation := {}
  commercial : Record CommercialReview := {}
  assertion : Record ClaimAssertion := {}
  allegedAgreement : Record Waiver := {}
  avoidance : Record AvoidanceDesign := {}
  deriving Repr

def Facts.now (f : Facts) : Tick := f.chain.endpoint.now

def Facts.consumerExercise (f : Facts) : Guard :=
  match f.omission with
  | some facts =>
      let q := f.chain.endpoint.quality
      .all [sameConsumer f.chain.endpoint facts.context facts.duty.ref, facts.terminationEffective,
        match q.mode, facts.termination.selected with
        | .atPoint point, some exercised =>
          if (point.legal { q.context with asOf := exercised.notice.event.atTime } q.duty).established then
            premise omissionId "Belegte rechtzeitige Bereitstellung im Verbraucherbefund widerspricht der Ausübung wegen vollständiger Nichtbereitstellung" .disputed
          else .top
        | _, _ => .top]
  | none => unresolved omissionId "Wirksame Ausübung nach § 327c Absatz 1 Satz 1 im betroffenen Verbrauchervertrag"

def Facts.exerciseEvent (f : Facts) : Option Occurrence :=
  f.omission.bind (·.termination.selected.map (·.notice.event))

def Facts.consumerCureDuty (f : Facts) : Guard :=
  match f.cure with
  | some retail => .all [matchesConsumerDefect retail.ctx f.chain f.incident,
      retail.cure.request.guard "Verbraucher verlangt Nacherfüllung genau dieses Mangels" [cureExpenseId] (fun request => .all [
        request.demands retail.ctx f.now,
        retail.performCureDutyAt request.notice.event.atTime,
        .check "Der bezifferte Aufwand ist ab dem maßgeblichen Nacherfüllungsverlangen entstanden"
          (request.notice.event.atTime ≤ f.expense.transaction.event.atTime)])]
  | none => unresolved cureExpenseId "Konkrete Nacherfüllungspflicht nach § 327l Absatz 1 und ihre Zuordnung zur Aufwendung"

def Facts.cureDemand (f : Facts) : Option Occurrence := f.cure.bind (·.cure.request.selected.map (·.notice.event))

def Facts.possiblePresumption (f : Facts) (path : PresumptionPath) : Guard :=
  match f.cure with
  | some original => f.presumption.supports f.chain original.ctx f.incident f.deliveries path
  | none => unresolved presumptionId "Verbraucherbefund und Bereitstellungsmodalität des geltend gemachten Mangels"

def Facts.basePriorDefect (f : Facts) : Guard :=
  .all [(match f.cure with
      | some caseData => matchesConsumerDefect caseData.ctx f.chain f.incident
      | none => unresolved priorDefectId "Geltend gemachter Mangel und Verbraucherzuordnung"),
    f.deliveries.guard "Bereitstellung durch den Vertriebspartner für diesen Verbraucherdefekt" [priorDefectId] (fun actual => .all [
      actual.qualifies f.chain f.incident f.now,
      match f.cureDemand with
      | some demand => .check "Für den bereits vorliegenden Mangel relevante Bereitstellung ging dessen Geltendmachung voraus"
          (actual.transaction.event.atTime ≤ demand.atTime)
      | none => unresolved priorDefectId "Zeit der Verbraucherbeanstandung oder des einschlägigen Nacherfüllungsverlangens"]),
    match f.earlierDefect with
    | .atSupplierDelivery known => premise priorDefectId "Genau der vom Verbraucher geltend gemachte Mangel lag bei Bereitstellung durch den Vertriebspartner bereits vor" known
    | .proceduralPresumption used => .all [
        premise presumptionId "Entsprechende Vermutung wird in der konkreten Verfahrenslage für denselben Mangel und die Bereitstellung dieser Stufe herangezogen" used,
        .any [f.possiblePresumption .individual, f.possiblePresumption .continuous]]
    | .unknown => unresolved priorDefectId "Zeitliche Einordnung des bezeichneten Mangels zur Bereitstellung durch den Vertriebspartner"
    | .disputed => premise priorDefectId "Mangel bei Bereitstellung in dieser Stufe ist streitig" .disputed]

def Facts.statutoryUpdateBreach (f : Facts) : Guard :=
  match f.cure, f.cureDemand with
  | some original, some demand => .all [matchesConsumerDefect original.ctx f.chain f.incident,
      .check "Der geltend gemachte Mangel ist als Verletzung der gesetzlichen Aktualisierungspflicht eingeordnet"
        (original.ctx.defect.kind == .statutoryUpdateFailure),
      f.updateCause.guard "Vom Vertriebspartner verursachte gesetzliche Aktualisierungspflichtverletzung" [updateBreachId]
        (fun result => result.qualifies f.chain f.incident demand.atTime)]
  | _, _ => unresolved updateBreachId "Rechtlich erheblicher Zeitpunkt der Verbraucherbeanstandung zur behaupteten Aktualisierungspflichtverletzung"

def Facts.stageExpense (f : Facts) (route : ClaimRoute) : Guard :=
  match f.chain.lower with
  | none => .top
  | some _ => match f.earlierLeg with
    | some lower => .all [lower.assertion f.chain f.incident route f.expense.transaction.event.atTime,
        if route == .omission then match f.exerciseEvent, lower.claimAsserted.selected with
          | some consumer, some directClaim => .check "Geltendmachung auf der Vorstufe liegt bei oder nach der Ausübung des Verbraucherrechts"
              (consumer.atTime ≤ directClaim.atTime)
          | _, _ => unresolved tierId "Zeitliche Zuordnung von Verbraucherrecht und Geltendmachung auf der Vorstufe"
        else .top]
    | none => unresolved tierId "Gleicher Rückgriffsanspruch auf der unmittelbar darunter liegenden Vertragsstufe"

def Facts.omissionReimbursementGround (f : Facts) : Guard :=
  .all [f.chain.provider, f.expense.belongs f.chain f.incident .omission omissionId, f.consumerExercise,
    f.stageExpense .omission,
    match f.exerciseEvent with
    | some effective => .all [.check "Aufwand entstand bei oder nach der wirksamen Ausübung des Verbraucherrechts" (effective.atTime ≤ f.expense.transaction.event.atTime),
        f.omissionCause.guard "Kausale Nichtbereitstellung durch den konkret verpflichteten Vertriebspartner" [omissionId]
          (fun cause => cause.qualifies f.chain f.incident effective.atTime)]
    | none => unresolved omissionId "Ausübungszeit des Verbraucherrechts und Ursache der Nichtbereitstellung"]

def Facts.cureReimbursementGround (f : Facts) : Guard :=
  .all [f.chain.provider, f.expense.belongs f.chain f.incident .cure cureExpenseId,
    f.consumerCureDuty, f.stageExpense .cure,
    .any [f.basePriorDefect, f.statutoryUpdateBreach]]

def Facts.reimbursementGround (f : Facts) : Guard :=
  match f.expense.route with
  | .omission => f.omissionReimbursementGround
  | .cure => f.cureReimbursementGround

def Facts.commercialEffect (f : Facts) (permitted : Bool) : Guard :=
  f.commercial.guard "Zuordnung der handelsrechtlichen Genehmigungs- oder Erhaltungswirkung" [commercialNoticeId]
    (fun review => review.allows f.chain f.incident permitted)

def Facts.expenseClaim (f : Facts) : Guard := .all [f.reimbursementGround, f.commercialEffect true]

def Facts.directFulfilmentValidated (f : Facts) : Guard :=
  match f.cure with
  | some original => f.cureFulfilment.guard "Vollständige Erfüllung der Verbraucheransprüche nach § 327l Absatz 1" [cureStartId]
      (fun act => act.qualifies f.chain f.incident original)
  | none => unresolved cureStartId "Erfüllung der für diesen Verbrauchervertrag bezeichneten Nacherfüllungsansprüche"

def Facts.trigger (f : Facts) : Guard :=
  .all [f.chain.provider, match f.chain.lower with
  | none => match f.expense.route with
    | .omission => f.consumerExercise
    | .cure => f.directFulfilmentValidated
  | some _ => match f.earlierLeg with
    | none => unresolved tierId "Entsprechender Auslösungszeitpunkt auf der unmittelbaren Vorstufe"
    | some lower => match f.expense.route with
      | .omission => .all [f.consumerExercise, lower.assertion f.chain f.incident .omission f.now]
      | .cure => lower.satisfaction f.chain f.incident f.now]

def Facts.anchor (f : Facts) : Option LimitationStart :=
  if f.trigger.established then f.chain.current.bind fun current =>
    let occurrence : Option Occurrence := match f.chain.lower with
      | none => match f.expense.route with
        | .omission => f.exerciseEvent
        | .cure => f.cureFulfilment.selected.map (fun (item : CureFulfilment) => item.finalEvent)
      | some _ => f.earlierLeg.bind fun lower => match f.expense.route with
        | .omission => lower.claimAsserted.selected
        | .cure => lower.claimSatisfied.selected
    occurrence.map fun act => ⟨act, f.expense.route, current.id⟩
  else none

def Facts.elapsed (f : Facts) : Guard :=
  .all [f.reimbursementGround,
    if f.trigger.established then
      match f.anchor, f.limitation with
      | some anchor, some deadline => deadline.elapsed f.incident anchor f.expense.claimKey f.now
      | _, _ => unresolved sixMonthsId "Rechtlich berechneter Sechsmonatsablauf für gerade diesen Fristbeginn und Anspruch"
    else if f.trigger.established false then .bottom
    else unresolved sixMonthsId "Tatsächlicher gesetzlicher Fristauslöser dieser Rückgriffsposition"]

def Facts.barred (f : Facts) : Guard :=
  .all [f.expenseClaim, f.elapsed,
    f.invoked.guard "Geltend gemachte Verjährungseinrede derselben Aufwendung" [sixMonthsId]
      (fun actual => .all [actual.qualifies f.chain f.incident f.expense,
        .any [match f.anchor, f.limitation with
          | some start, some deadline => deadline.elapsed f.incident start f.expense.claimKey actual.action.event.atTime
          | _, _ => unresolved sixMonthsId "Rechtlich erheblicher Fristablauf bei der konkreten Einrede",
          premise sixMonthsId "Früher erhobene Einrede wirkt aus einem rechtlich gesondert belegten Grund nach dem Ablauf fort"
            actual.remainsEffectiveAfterExpiryDespitePriorInvocation]])]

def Facts.precedesAssertion (f : Facts) (when : Tick) (orderedAtSameTick : Evidence) (source : String) : Guard :=
  let claim := f.assertion.guard "Tatsächlich geltend gemachte konkrete Aufwendungsersatzforderung" [source] (fun current =>
    current.qualifies f.chain f.incident f.expense f.now source)
  if claim.established false then .top else
  match f.assertion.selected with
  | some action =>
      if claim.established && f.assertion.closed == .yes then
        let asserted := action.action.event.atTime
        if when == asserted then premise source "Die Gestaltung lag trotz gleicher Zeitmarke vor der Geltendmachung" orderedAtSameTick
        else .check "Gestaltung wurde vor Geltendmachung des konkret betroffenen Aufwendungsersatzanspruchs getroffen" (when < asserted)
      else unresolved source "Rechtlich erhebliche erste Geltendmachung des konkreten Anspruchs in dieser Stufe"
  | none => unresolved source "Geltendmachung und Reihenfolge der konkreten Anspruchsausübung"

def Facts.waiverUnusable (f : Facts) : Guard :=
  .all [f.chain.provider,
    f.allegedAgreement.guard "Vorzeitig vereinbarte nachteilige Abweichung von § 327u Absätzen 1 bis 3" [priorAgreementId] (fun waiver =>
      .all [waiver.action.atStep f.chain f.incident priorAgreementId "Bezeichnete abweichende Abrede des Vertriebspartners" f.now,
        (match f.chain.current with
          | some step => .check "Abrede wurde mit genau diesem Unternehmer für die bezeichnete Aufwendung getroffen"
              (waiver.creditor == step.creditor && waiver.expense == f.expense.id)
          | none => unresolved priorAgreementId "Vertragspartner und konkreter Anspruch"),
        premise priorAgreementId "Vertriebspartner und Unternehmer trafen diese Abrede" waiver.actualAgreement,
        premise priorAgreementId "Abrede weicht zum Nachteil des betroffenen Unternehmers von Absatz 1, 2 oder 3 ab"
          waiver.restrictsOneToThreeToCreditorDisadvantage,
        f.precedesAssertion waiver.action.event.atTime waiver.beforeAssertionAtSameMark priorAgreementId])]

def Facts.avoidanceUnusable (f : Facts) : Guard :=
  .all [f.chain.provider,
    f.avoidance.guard "Anderweitige Gestaltung zur Umgehung der Schutzregelungen" [circumventionId] (fun setup =>
      .all [setup.action.atStep f.chain f.incident circumventionId "Konkret bezeichnete anderweitige Gestaltung" f.now,
        (match f.chain.current with
          | some step => .check "Gestaltung betrifft dieselben Parteien und dieselbe Aufwendung"
              (setup.creditor == step.creditor && setup.expense == f.expense.id)
          | none => unresolved circumventionId "Von der Gestaltung betroffene Parteien und Aufwendung"),
        premise circumventionId "Die konkrete andere Gestaltung umgeht Absatz 1, 2 oder 3 bei diesem Rückgriff"
          setup.circumventsOneToThreeInThisCase,
        f.precedesAssertion setup.action.event.atTime setup.beforeAssertionAtSameMark circumventionId])]

def Facts.toPurchaseLink (f : Facts) : PurchaseSupplierRecourse.DigitalRecourseLink := {
  chain := f.chain.endpoint.chain, contract := f.chain.endpoint.contract, thing := f.chain.endpoint.product,
  providerAgreement := f.chain.current.elim "" (·.id), assessedAt := f.now,
  legalRequirementsEstablished := toEvidence f.expenseClaim }

def Facts.purchaseRules (f : Facts) : List (Branch String) :=
  let endOfChain := f.chain.endpoint.toPurchaseEnd
  [PurchaseSupplierRecourse.digitalGoodsRecourseExcludedRule endOfChain,
   PurchaseSupplierRecourse.digitalSubstituteRegimeRule endOfChain,
   PurchaseSupplierRecourse.digitalProviderGroundCheckedRule endOfChain f.toPurchaseLink]

def Facts.rules (f : Facts) : List (Branch String) :=
  let current := f.chain.current.elim f.chain.endpoint.chain (·.id)
  let issue := f.incident.issue
  let ref := current ++ " / " ++ f.expense.id
  let expenseAt := some f.expense.transaction.event.atTime
  let anchor := f.anchor.map (·.marker.atTime)
  let amountDescription := match f.expense.amount with
    | some amount => s!"Die konkrete erstattungsfähige Aufwendung beträgt {amount} {f.expense.valueUnit}"
    | none => "Die Höhe der bezeichneten Aufwendung ist bestimmt"
  [branch "business-contract-in-digital-subtitle" current "Für den Unternehmervertrag sind ergänzend die Vorschriften zum digitalen Unternehmerrückgriff anzuwenden"
      [scopeId] f.chain.scope,
   branch "immediate-partner-owes-digital-supply" current "Der bestimmte unmittelbare Vertriebspartner schuldet gerade diese digitale Bereitstellung"
      [supplyPartnerId] f.chain.provider,
   branch "omission-expenses-statutory-basis" ref "Die konkret entstandene Aufwendung hat ihren Grund in der vom Vertriebspartner verursachten Nichtbereitstellung und der wirksamen Ausübung des Verbraucherrechts"
      [omissionId] f.omissionReimbursementGround expenseAt,
   branch "cure-expenses-statutory-basis" ref "Die Aufwendung war im Verhältnis zum unmittelbaren Abnehmer nach dem konkret zugeordneten Nacherfüllungszweig zu tragen"
      [cureExpenseId] f.cureReimbursementGround expenseAt,
   branch "same-defect-at-distributor-supply" issue "Derselbe vom Verbraucher geltend gemachte Mangel ist bei Bereitstellung durch den Vertriebspartner belegt"
      [priorDefectId] (.all [f.chain.provider, f.basePriorDefect]) (f.deliveries.selected.map (·.transaction.event.atTime)),
   branch "statutory-update-failure-caused-by-distributor" issue "Der Vertriebspartner verursachte die konkrete Verletzung der gesetzlichen Aktualisierungspflicht des Unternehmers"
      [updateBreachId] (.all [f.chain.provider, f.statutoryUpdateBreach]) (f.updateCause.selected.map (·.conduct.event.atTime)),
   branch "consumer-supply-starts-individual-presumption-window" issue "Die entsprechende Vermutung für Einzelbereitstellung ist auf die Verbraucherbereitstellung und gesetzliche Jahresfrist bezogen"
      [presumptionId] (f.possiblePresumption .individual) (f.cure.bind (fun original => f.presumption.consumerProvision.time original.ctx)),
   branch "consumer-supply-starts-continuous-presumption-window" issue "Für die bisherige Dauer der zugeordneten Verbraucherbereitstellung ist die entsprechende Vermutung gestützt"
      [presumptionId] (f.possiblePresumption .continuous) (f.cure.bind (fun original => f.presumption.consumerProvision.time original.ctx)),
   branch "commercial-review-keeps-recourse-open" issue "Der konkrete § 377-HGB-Befund sperrt diesen Anspruch in der ausgewerteten Stufe nicht"
      [commercialNoticeId] (.all [f.chain.provider, f.commercialEffect true]),
   branch "commercial-review-blocks-recourse" issue "Die festgestellte handelsrechtliche Genehmigungswirkung sperrt den Anspruch wegen desselben Mangels"
      [commercialNoticeId] (.all [f.chain.provider, f.commercialEffect false]),
   branch "specific-expense-claim-supported" ref "Aufwendungsersatz nach § 327u Absatz 1 ist für die konkrete Aufwendung gestützt"
      [supplyPartnerId, commercialNoticeId] f.expenseClaim expenseAt,
   branch "specific-expense-amount-established" ref amountDescription
      [if f.expense.route == .omission then omissionId else cureExpenseId]
      (.all [f.expenseClaim, f.expense.quantified (if f.expense.route == .omission then omissionId else cureExpenseId)]) expenseAt,
   branch "further-link-recourse-supported" ref "Auf der unmittelbar vorgelagerten Stufe greifen die Rückgriffsvorschriften entsprechend ein"
      [tierId] (.all [.check "Eine unmittelbar darunterliegende Vertragsstufe ist nachgewiesen" f.chain.lower.isSome, f.expenseClaim]) expenseAt,
   branch "omission-limitation-starts-at-exercise" ref "Die Sechsmonatsfrist knüpft an den festgestellten Ausübungszeitpunkt an"
      [omissionStartId] (.all [f.trigger, .check "Ausübung betrifft den Zweig der Nichtbereitstellung" (f.expense.route == .omission)]) anchor,
   branch "cure-limitation-starts-at-fulfilment" ref "Die Sechsmonatsfrist knüpft an die nach dem einschlägigen Zweig festgestellte vollständige Erfüllung an"
      [cureStartId] (.all [f.trigger, .check "Erfüllung betrifft den Nacherfüllungszweig" (f.expense.route == .cure)]) anchor,
   branch "six-months-have-elapsed" ref "Die dem konkreten Aufwendungsersatz zugeordnete sechsmonatige Verjährungsfrist ist abgelaufen"
      [sixMonthsId] f.elapsed,
   branch "invoked-limitation-blocks-enforcement" ref "Die für den konkreten Anspruch erhobene Einrede wirkt nach bestimmtem Fristablauf"
      [sixMonthsId] f.barred,
   branch "specific-expense-claim-enforceable" ref "Die konkret ausgewertete Aufwendungsersatzforderung ist nach der geprüften Gegenrechtslage durchsetzbar"
      [sixMonthsId, commercialNoticeId] (.all [f.expenseClaim, .deny f.barred]),
   branch "prior-detrimental-waiver-unusable" ref "Der Vertriebspartner kann sich auf die konkrete vorzeitige und nachteilige Abrede nicht berufen"
      [priorAgreementId] f.waiverUnusable,
   branch "circumvention-does-not-avoid-recourse" ref "Entsprechender Schutz gilt gegenüber der geprüften anderweitigen Gestaltung des Vertriebspartners"
      [circumventionId] f.avoidanceUnusable]

def state (findings : List (Branch String)) (id : String) : Option Evidence :=
  (findings.find? (·.id == id)).map (fun finding => toEvidence finding.guard)

theorem foreign_six_month_boundary_cannot_decide (boundary : SixMonths) (issue : Incident) (start : LimitationStart)
    (claim : ExpenseClaimKey) (t : Tick) (unrelated : (boundary.agreement == start.agreement) = false) :
    (boundary.elapsed issue start claim t).established = false ∧
      (boundary.elapsed issue start claim t).established false = false := by
  simp [SixMonths.elapsed, unrelated, unresolved, premise, Guard.fact, Guard.established]

theorem unrelated_expense_does_not_inherit_the_limitation_boundary (boundary : SixMonths) (issue : Incident)
    (start : LimitationStart) (claim : ExpenseClaimKey) (t : Tick) (different : (boundary.claim == claim) = false) :
    (boundary.elapsed issue start claim t).established = false ∧
      (boundary.elapsed issue start claim t).established false = false := by
  simp [SixMonths.elapsed, different, unresolved, premise, Guard.fact, Guard.established]


namespace Examples
open DigitalProductDefectRemedies (DefectClass)

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def occurred (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def consumer := "Felix"
private def retailer := "Studio K"
private def provider := "Betrieb M"
private def manufacturer := "Betrieb R"
private def unit : UnitRef := ⟨"Vertrag-Grafikspeicher", "Grafikspeicher", "Bereitstellung 1", none⟩
private def context : SupplyContext := {
  contract := {
    id := unit.contract, customer := consumer, business := retailer, atTime := 1, concluded := .yes, otherwiseEffective := .yes,
    customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes },
  asOf := 50, product := {
    id := unit.product, kind := .service { enablesStorage := .yes }, objectOfPromisedSupplyByTrader := .yes,
    carrier := .noPhysicalCarrier }, price := .monetary, transition := .contractFrom2022, linked := .independent,
  exceptions := {
    telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no }, financialService := .no,
    software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no } }
private def duty : DigitalProductScope.Duty := {
  ref := unit, specificallyOwed := .yes, timing := .agreed ⟨some 8, .yes, .yes⟩ }
private def consumerDelivery : DigitalProductScope.Delivery := {
  event := occurred "Grafikspeicher rechtswirksam bereitgestellt" 14, ref := unit, attributedToTrader := .yes,
  recipient := .directlyTo consumer, provided := .accessibleService .yes, quantity := .complete }
private def quality : Quality := { context, duty, mode := .atPoint (.digital consumerDelivery .yes), statutoryUpdatesComplete := .yes }
private def endpoint : ConsumerEndpoint := ⟨"Digitale Vertriebskette G", quality, occurred "Endvertrag" 1, .yes, .yes⟩
private def supplierAgreement : ProviderAgreement := {
  id := "Vertriebsvereinbarung M", chain := endpoint.chain, unit, creditor := retailer, supplier := provider,
  formed := occurred "Vertriebsvereinbarung M" 4, creditorCapacity := .given .yes, supplierCapacity := .given .yes,
  dates := .from2022, effective := .yes, aidsThisConsumerSupply := .yes, supplierOwesThisProvision := .yes }
private def manufacturerAgreement : ProviderAgreement := {
  supplierAgreement with
  id := "Produktvereinbarung R"
  creditor := provider
  supplier := manufacturer
  formed := occurred "Produktvereinbarung R" 5 }
private def chain : Chain := ⟨endpoint, [supplierAgreement]⟩
private def wideChain : Chain := ⟨endpoint, [supplierAgreement, manufacturerAgreement]⟩
private def omissionEndpoint : ConsumerEndpoint := { endpoint with quality := { quality with mode := .atPoint .absent } }
private def omissionChain : Chain := { chain with endpoint := omissionEndpoint }
private def wideOmissionChain : Chain := { wideChain with endpoint := omissionEndpoint }
private def omitted : Incident := ⟨unit, "Unterbliebene Bereitstellung"⟩
private def defective : Incident := ⟨unit, "Export bricht ab"⟩
private def ground (leg : ProviderAgreement) (i : Incident) (who label : String) (time : Tick) : GroundEvent :=
  ⟨occurred label time, leg.id, i, who⟩
private def notice (label : String) (time : Tick) : ConsumerNotice := ⟨occurred label time, unit, consumer, retailer, .yes⟩
private def termination : DigitalProductScope.TerminationDeclaration := ⟨notice "Verbraucher beendet wirksam" 24, .yes, .yes⟩
private def endForOmission : DigitalProductScope.Facts := {
  context, duty, delivery := ⟨[], some 50, .yes⟩,
  nonSupply := { refusal := recorded ⟨occurred "Endgültig verweigerte Bereitstellung" 17, unit, .yes⟩ },
  limitation := ⟨.no, .no, .no⟩, termination := recorded termination }
private def outlay (leg : ProviderAgreement) (i : Incident) (path : ClaimRoute) (creditor : String) (time : Tick) : Expense :=
  ⟨ground leg i leg.creditor "Konkrete entstandene Aufwendung" time, "Aufwendung G", path, creditor, .yes, .yes, some 1700, "Cent", .yes⟩
private def commercialFor (leg : ProviderAgreement) (i : Incident) (outcome : PurchaseSupplierRecourse.HGBOutcome) : CommercialReview :=
  ⟨ground leg i leg.supplier "Handelsrechtliche Feststellung für diese Lieferung" 43, outcome, .yes⟩
private def defaultCommercial (leg : ProviderAgreement) (i : Incident) : Record CommercialReview :=
  recorded (commercialFor leg i .noBilateralCommercialSale)
private def causeOmission : OmissionCause :=
  ⟨ground supplierAgreement omitted provider "Deaktivierung durch Vertriebspartner verursacht Nichtbereitstellung" 13, .yes⟩
private def clockFor (expense : Expense) (anchor : Occurrence) (endsBefore : Tick) : SixMonths :=
  ⟨expense.transaction.agreement, expense.transaction.issue, expense.route, expense.claimKey,
    anchor.name, anchor.atTime, endsBefore, .yes, .yes⟩
private def omissionExpense : Expense := outlay supplierAgreement omitted .omission consumer 31
private def omissionClock : SixMonths := clockFor omissionExpense termination.notice.event 44
private def baseOmission : Facts := {
  chain := omissionChain, incident := omitted, expense := omissionExpense, omission := some endForOmission,
  omissionCause := recorded causeOmission, invoked := noEvent, commercial := defaultCommercial supplierAgreement omitted,
  limitation := some omissionClock, assertion := noEvent, allegedAgreement := noEvent, avoidance := noEvent }
private def withEndpoint (f : Facts) (endpoint : ConsumerEndpoint) : Facts := { f with chain := { f.chain with endpoint } }
private def oldBusiness : Facts := { baseOmission with chain := { omissionChain with levels := [{ supplierAgreement with dates := .earlier }] } }
private def oldConsumer : Facts := {
  (withEndpoint baseOmission { omissionEndpoint with quality := { omissionEndpoint.quality with context := { context with transition := .earlierContract .yes } } }) with
  omission := some { endForOmission with context := { context with transition := .earlierContract .yes } } }
private def noProvisionDuty : Facts := { baseOmission with chain := { omissionChain with levels := [{ supplierAgreement with supplierOwesThisProvision := .no }] } }
private def oldConsumerProvisionUnclear : Facts := { oldConsumer with chain := {
  oldConsumer.chain with endpoint := { oldConsumer.chain.endpoint with quality := {
    omissionEndpoint.quality with context := { context with transition := .earlierContract .unknown } } } } }
private def mismatchedEndContract : Facts := withEndpoint baseOmission { omissionEndpoint with finalForThisProductInChain := .no }
private def physicallyIntegratedGoods : Facts := withEndpoint baseOmission { omissionEndpoint with quality := {
  omissionEndpoint.quality with context := { context with linked := .linked {
    id := "Bildschirm H", relation := .connected, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .no,
    thingAlsoCoveredByThisContract := .yes } } } }
private def separateHardware : Facts := withEndpoint baseOmission { omissionEndpoint with quality := {
  omissionEndpoint.quality with context := { context with linked := .linked {
    id := "Bildschirm H", relation := .connected, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .no,
    thingAlsoCoveredByThisContract := .no } } } }
private def transitionalSwitchOpen : Facts := withEndpoint baseOmission { omissionEndpoint with transitionForSection445c := .unknown }
private def contradictoryEndSupply : Facts := withEndpoint baseOmission endpoint
private def justRightNotExercised : Facts := { baseOmission with omission := some { endForOmission with termination := noEvent } }
private def missingPeriod : Facts := { baseOmission with limitation := none }
private def terminationWrongRecipient : Facts := { baseOmission with omission := some { endForOmission with termination := recorded {
  termination with notice := { termination.notice with toParty := "Auskunft X" } } } }
private def wrongOmissionCause : Facts := { baseOmission with omissionCause := recorded {
  causeOmission with conduct := { causeOmission.conduct with party := "Anderer Händler" } } }
private def otherOutput : Facts := { baseOmission with omissionCause := recorded { causeOmission with causedOmissionOfThisSupply := .no } }
private def notIncurred : Facts := { baseOmission with expense := { baseOmission.expense with actuallyIncurred := .no } }
private def expenseUnknownAmount : Facts := { baseOmission with expense := { baseOmission.expense with amount := none, amountDetermined := .unknown } }
private def falseClock : Facts := { baseOmission with limitation := some { omissionClock with anchorId := "Kostenrechnung" } }
private def clockLater : Facts := { baseOmission with limitation := some { omissionClock with endsBefore := 56 } }
private def additionalExpense := { omissionExpense with
  id := "Weitere Aufwendung F"
  transaction := ground supplierAgreement omitted retailer "Späterer eigenständiger Aufwand" 36
  amount := some 2400 }
private def differentExpenseClock : Facts := { baseOmission with expense := additionalExpense }
private def sameLabelDifferentOutlay : Facts := { differentExpenseClock with
  expense := { additionalExpense with id := omissionExpense.id } }
private def sameOutlayDifferentExtent : Facts := { baseOmission with expense := { omissionExpense with amount := some 2250 } }
private def independentlyTimedExpense : Facts := { differentExpenseClock with
  limitation := some (clockFor additionalExpense termination.notice.event 48) }
private def invokedAt (t : Tick) : LimitationInvocation :=
  ⟨ground supplierAgreement omitted provider "Einrede erklärt" t, omissionExpense.claimKey, retailer, .yes, .no⟩
private def barredAfterExpiry : Facts := { baseOmission with invoked := recorded (invokedAt 46) }
private def earlyInvocationOnly : Facts := { baseOmission with invoked := recorded (invokedAt 38) }
private def validAdvanceInvocation : Facts := { baseOmission with invoked := recorded {
  (invokedAt 38) with remainsEffectiveAfterExpiryDespitePriorInvocation := .yes } }
private def wrongExpenseInvocation : Facts := { independentlyTimedExpense with invoked := recorded (invokedAt 49) }
private def originalDefect : DigitalProductDefectRemedies.DefectEvidence := {
  checkedEvent := ⟨occurred "Mangel beim Verbraucher festgestellt" 18, unit, defective.issue, .yes⟩,
  basis := .separatelyEstablished .yes, stillLegallyRelevant := .yes, updateLiability := .assessedForThisDefect .no }
private def requestedCure : DigitalProductDefectRemedies.DefectNotice := ⟨notice "Verbraucher verlangt Nacherfüllung" 26, defective.issue, .yes, .yes⟩
private def performed : DigitalProductDefectRemedies.CureCompletion := {
  action := ⟨occurred "Vertragsgemäßer Zustand wiederhergestellt" 39, unit, defective.issue, .yes⟩,
  conformingStateRestored := .yes, restorationAttributableToTrader := .yes, withoutSubstantialInconvenience := .yes,
  requiredExpensesBorneByTrader := .yes }
private def cured : DigitalProductDefectRemedies.Facts := {
  ctx := ⟨quality, ⟨unit, defective.issue, .product⟩⟩, defect := originalDefect,
  cure := {
    options := ⟨[⟨"Fehlerbehebung möglich", .yes, .yes, .yes, .yes, .yes⟩], .yes⟩
    request := recorded requestedCure, information := noEvent, completion := recorded performed } }
private def supplied : ProviderDelivery :=
  ⟨ground supplierAgreement defective provider "Bereitstellung durch M" 10, retailer, .yes, .yes⟩
private def fulfilment : CureFulfilment := ⟨occurred "Nacherfüllungsansprüche vollständig erfüllt" 41, unit, defective.issue, .yes⟩
private def cureExpense := outlay supplierAgreement defective .cure consumer 32
private def cureClock := clockFor cureExpense fulfilment.finalEvent 65
private def baseCure : Facts := {
  chain, incident := defective, expense := cureExpense,
  cure := some cured, deliveries := recorded supplied, earlierDefect := .atSupplierDelivery .yes, updateCause := noEvent,
  cureFulfilment := recorded fulfilment, limitation := some cureClock, invoked := noEvent,
  commercial := defaultCommercial supplierAgreement defective, assertion := noEvent, allegedAgreement := noEvent, avoidance := noEvent }
private def defectOnlyLater : Facts := { baseCure with earlierDefect := .atSupplierDelivery .no }
private def providerDistinctVersion : Facts := { baseCure with deliveries := recorded { supplied with sameProductExtentAsConsumerSupply := .no } }
private def notFullCure : Facts := { baseCure with cureFulfilment := recorded { fulfilment with allClaimsUnder327lOneSatisfied := .no } }
private def allegedCompensationNotCure : Facts := { baseCure with expense := { baseCure.expense with legallyRequiredFromThisClaimant := .no } }
private def wrongCureClock : Facts := { baseCure with limitation := some { cureClock with anchorTime := 26, endsBefore := 40 } }
private def validBeforeLimit : Facts := { baseCure with limitation := some { cureClock with endsBefore := 55 } }
private def commercialApproval : Facts := { baseCure with commercial := recorded (commercialFor supplierAgreement defective .approvalFictionBlocks) }
private def preservedCommercialRights : Facts := { baseCure with commercial := recorded (commercialFor supplierAgreement defective .rightsReserved) }
private def supplierFraud : Facts := { baseCure with commercial := recorded (commercialFor supplierAgreement defective .sellerCannotRelyBecauseFraud) }
private def openCommercial : Facts := { baseCure with commercial := {} }
private def wrongSupplierCommercial : Facts := { baseCure with commercial := recorded {
  (commercialFor supplierAgreement defective .rightsReserved) with review := ground supplierAgreement defective "Fremder Händler" "Fremde Feststellung" 43 } }

private def referencedUpdate : UpdateRef := ⟨unit, "Objektives Sicherheitsupdate S"⟩
private def statutoryUpdate : DigitalProductConformity.StatutoryUpdate := {
  update := referencedUpdate, kind := .security, need := occurred "Gesetzlicher Aktualisierungsbedarf" 20,
  necessaryToMaintainConformity := .yes, lastProvision := ⟨some 22, .yes⟩, lastInformation := ⟨some 22, .yes⟩,
  releases := noEvent, notices := noEvent }
private def qualityWith (updates : List DigitalProductConformity.StatutoryUpdate) : Quality := {
  quality with
  statutoryUpdates := updates
  expectedUpdatePeriod := some ⟨⟨14, 90⟩, .yes⟩ }
private def withUpdate (updates : List DigitalProductConformity.StatutoryUpdate) (tracks : UpdateMode) : Facts :=
  let feature := qualityWith updates
  { baseCure with
    earlierDefect := .atSupplierDelivery .no
    chain := { chain with endpoint := { endpoint with quality := feature } }
    cure := some { cured with ctx := { cured.ctx with quality := feature, defect := { cured.ctx.defect with kind := .statutoryUpdateFailure } } }
    updateCause := recorded ⟨ground supplierAgreement defective provider "Vertriebspartner verursacht fehlende Handlung" 22,
      referencedUpdate, tracks, .yes, .yes⟩ }
private def missedUpdate := withUpdate [statutoryUpdate] .provision
private def missedNotice := withUpdate [{ statutoryUpdate with releases := recorded ⟨referencedUpdate, occurred "Update wirksam bereitgestellt" 21, .yes⟩ }] .information
private def onlyAgreedUpdate := withUpdate [] .provision
private def updateNotCaused : Facts := { missedUpdate with updateCause := recorded ⟨
  ground supplierAgreement defective provider "Keine Verursachung durch Vertriebspartner" 22, referencedUpdate, .provision, .no, .yes⟩ }
private def observations (t : Tick) : DefectShowing :=
  ⟨⟨occurred "Abweichung wird sichtbar" t, unit, defective.issue, .yes⟩, .yes, .yes, .yes⟩
private def presumptionFor (t : Tick) : RecoursePresumption := {
  showing := recorded (observations t), oneYear := some ⟨unit, 14, 45, .yes⟩, acceptedCounterproof := .no }
private def inferredDefect : Facts := { baseCure with presumption := presumptionFor 25, earlierDefect := .proceduralPresumption .yes }
private def unsupportedProcedure : Facts := { inferredDefect with earlierDefect := .proceduralPresumption .unknown }
private def afterOneYear : Facts := { inferredDefect with presumption := presumptionFor 45 }
private def beforeConsumerSupply : Facts := { inferredDefect with presumption := presumptionFor 12 }
private def wrongYearAnchor : Facts := { inferredDefect with presumption := {
  (presumptionFor 25) with oneYear := some ⟨unit, 10, 28, .yes⟩ } }
private def acceptedCounterproof : Facts := { inferredDefect with presumption := { (presumptionFor 25) with acceptedCounterproof := .yes } }
private def continuousQuality : Quality := { quality with mode := .continuous ⟨14, 46⟩ .yes }
private def continuousPresumption (t : Tick) : Facts := {
  inferredDefect with
  chain := { chain with endpoint := { endpoint with quality := continuousQuality } }
  cure := some { cured with ctx := { cured.ctx with quality := continuousQuality } }
  presumption := { (presumptionFor t) with consumerProvision := ⟨some ⟨consumerDelivery.event, unit, .yes⟩⟩ } }

private def claimantDemand (t : Tick) : ClaimAssertion :=
  ⟨ground supplierAgreement omitted retailer "§ 327u geltend gemacht" t, provider, baseOmission.expense.id, .yes⟩
private def waiverAt (t : Tick) : Waiver :=
  ⟨ground supplierAgreement omitted provider "Verzichtsabrede des Vertriebspartners" t, retailer, baseOmission.expense.id, .yes, .yes, .unknown⟩
private def asserted : Facts := { baseOmission with assertion := recorded (claimantDemand 36) }
private def adverseBefore : Facts := { asserted with allegedAgreement := recorded (waiverAt 33) }
private def adverseAfter : Facts := { asserted with allegedAgreement := recorded (waiverAt 38) }
private def adverseAtSameMark : Facts := { asserted with allegedAgreement := recorded (waiverAt 36) }
private def adverseOrderedSameMark : Facts := { asserted with allegedAgreement := recorded { (waiverAt 36) with beforeAssertionAtSameMark := .yes } }
private def waiverWithOpenAssertion : Facts := { adverseBefore with assertion := {} }
private def avoidanceAt (issue : Incident) (description : String) : Facts :=
  let design := ⟨ground supplierAgreement issue provider description 34, retailer, baseOmission.expense.id, Evidence.yes, Evidence.unknown⟩
  { asserted with avoidance := recorded design }
private def avoidanceActual := avoidanceAt omitted "Aufwand in Umgehung auf Unternehmer verlagert"
private def avoidanceOtherIssue := avoidanceAt defective "Abrede zu anderer Leistung"
private def lowerOmission : EarlierLeg := {
  agreement := supplierAgreement.id, path := .omission, incident := omitted, lowerClaimant := retailer, liableToLowerClaimant := provider,
  claimAsserted := recorded (occurred "Geltendmachung durch Studio K" 33), legallyCorrespondsToSameConsumerRecourse := .yes,
  actualOutlayOnThisLegCausedByThatClaim := .yes }
private def tierOmissionExpense := outlay manufacturerAgreement omitted .omission retailer 37
private def tierOmission : Facts := {
  baseOmission with
  chain := wideOmissionChain
  expense := tierOmissionExpense
  omissionCause := recorded ⟨ground manufacturerAgreement omitted manufacturer "Herstellervorgang führt zur Verbraucher-Nichtbereitstellung" 13, .yes⟩
  earlierLeg := some lowerOmission
  limitation := some (clockFor tierOmissionExpense (occurred "Geltendmachung durch Studio K" 33) 55)
  commercial := defaultCommercial manufacturerAgreement omitted }
private def upperWrongLower : Facts := { tierOmission with earlierLeg := some { lowerOmission with agreement := "Fremder Liefervertrag" } }
private def withoutUpperBusiness : Facts := { tierOmission with chain := { wideOmissionChain with levels := [supplierAgreement, { manufacturerAgreement with supplierCapacity := .given .no }] } }
private def noContiguous : Facts := { tierOmission with chain := { wideOmissionChain with levels := [supplierAgreement, { manufacturerAgreement with creditor := "Fremder Käufer" }] } }
private def cyclicChain : Facts := { tierOmission with chain := { wideOmissionChain with levels := [supplierAgreement, { manufacturerAgreement with supplier := retailer }] } }
private def lowerBeforeRetail : Facts := { tierOmission with earlierLeg := some { lowerOmission with claimAsserted := recorded (occurred "Verfrühte Geltendmachung auf der Vorstufe" 22) } }
private def lowerCure : EarlierLeg := {
  agreement := supplierAgreement.id, path := .cure, incident := defective, lowerClaimant := retailer, liableToLowerClaimant := provider,
  claimAsserted := recorded (occurred "Aufwand aus Nacherfüllung geltend gemacht" 38),
  claimSatisfied := recorded (occurred "Unmittelbare Vorstufe erfüllt" 45), legallyCorrespondsToSameConsumerRecourse := .yes,
  actualOutlayOnThisLegCausedByThatClaim := .yes }
private def tierCureExpense := outlay manufacturerAgreement defective .cure retailer 46
private def tierCure : Facts := {
  baseCure with
  chain := wideChain
  expense := tierCureExpense
  commercial := defaultCommercial manufacturerAgreement defective
  deliveries := recorded ⟨ground manufacturerAgreement defective manufacturer "Bereitstellung durch R" 8, provider, .yes, .yes⟩
  earlierLeg := some lowerCure
  limitation := some (clockFor tierCureExpense (occurred "Unmittelbare Vorstufe erfüllt" 45) 66) }
private def tierCureNotSatisfied : Facts := { tierCure with earlierLeg := some { lowerCure with claimSatisfied := noEvent } }

private def status (f : Facts) := state f.rules
private def purchase (f : Facts) := state f.purchaseRules
private def timeOf (f : Facts) (id : String) : Option Tick := (f.rules.find? (·.id == id)).bind Branch.eventAt

set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

theorem covered_consumer_end_and_current_business_agreement_are_distinct :
    status baseOmission "business-contract-in-digital-subtitle" = some .yes ∧
    status oldBusiness "business-contract-in-digital-subtitle" = some .no ∧
    status oldConsumer "business-contract-in-digital-subtitle" = some .yes ∧
    status oldConsumerProvisionUnclear "business-contract-in-digital-subtitle" = some .unknown ∧
    status mismatchedEndContract "business-contract-in-digital-subtitle" = some .no ∧
    status noProvisionDuty "business-contract-in-digital-subtitle" = some .yes ∧
    status noProvisionDuty "immediate-partner-owes-digital-supply" = some .no := by decide

theorem omission_requires_actually_exercised_consumer_right_and_supplier_cause :
    status baseOmission "specific-expense-claim-supported" = some .yes ∧
    status justRightNotExercised "omission-expenses-statutory-basis" = some .no ∧
    status terminationWrongRecipient "omission-expenses-statutory-basis" = some .no ∧
    status wrongOmissionCause "omission-expenses-statutory-basis" = some .no ∧
    status otherOutput "omission-expenses-statutory-basis" = some .no ∧
    status notIncurred "omission-expenses-statutory-basis" = some .no ∧
    status contradictoryEndSupply "omission-expenses-statutory-basis" = some .disputed := by decide

theorem expense_existence_is_distinct_from_proof_of_amount :
    status expenseUnknownAmount "specific-expense-claim-supported" = some .yes ∧
    status expenseUnknownAmount "specific-expense-amount-established" = some .unknown ∧
    status baseOmission "specific-expense-amount-established" = some .yes := by decide

theorem cure_expense_depends_on_concrete_duty_and_prior_defect :
    status baseCure "same-defect-at-distributor-supply" = some .yes ∧
    status baseCure "cure-expenses-statutory-basis" = some .yes ∧
    status defectOnlyLater "cure-expenses-statutory-basis" = some .no ∧
    status providerDistinctVersion "same-defect-at-distributor-supply" = some .no ∧
    status allegedCompensationNotCure "cure-expenses-statutory-basis" = some .no := by decide

theorem caused_statutory_update_failure_is_an_independent_ground :
    status missedUpdate "same-defect-at-distributor-supply" = some .no ∧
    status missedUpdate "statutory-update-failure-caused-by-distributor" = some .yes ∧
    status missedUpdate "cure-expenses-statutory-basis" = some .yes ∧
    status missedNotice "cure-expenses-statutory-basis" = some .yes ∧
    status onlyAgreedUpdate "statutory-update-failure-caused-by-distributor" = some .no ∧
    status updateNotCaused "cure-expenses-statutory-basis" = some .no := by decide

theorem consumer_exercise_and_cure_fulfilment_are_separate_clock_events :
    timeOf baseOmission "omission-limitation-starts-at-exercise" = some 24 ∧
    timeOf baseOmission "specific-expense-claim-supported" = some 31 ∧
    baseOmission.expense.transaction.event.atTime = 31 ∧
    timeOf baseCure "cure-limitation-starts-at-fulfilment" = some 41 ∧
    status notFullCure "cure-limitation-starts-at-fulfilment" = some .no ∧
    status notFullCure "specific-expense-claim-supported" = some .yes ∧
    status wrongCureClock "six-months-have-elapsed" = some .unknown ∧
    status validBeforeLimit "six-months-have-elapsed" = some .no := by decide

theorem statutory_limit_and_asserted_defence_are_not_identical :
    status baseOmission "six-months-have-elapsed" = some .yes ∧
    status baseOmission "specific-expense-claim-enforceable" = some .yes ∧
    status barredAfterExpiry "invoked-limitation-blocks-enforcement" = some .yes ∧
    status barredAfterExpiry "specific-expense-claim-enforceable" = some .no ∧
    status earlyInvocationOnly "invoked-limitation-blocks-enforcement" = some .no ∧
    status validAdvanceInvocation "invoked-limitation-blocks-enforcement" = some .yes ∧
    status falseClock "six-months-have-elapsed" = some .unknown ∧
    status missingPeriod "six-months-have-elapsed" = some .unknown ∧
    status clockLater "six-months-have-elapsed" = some .no := by decide

theorem separate_expense_claims_need_their_own_clock_and_defence :
    status baseOmission "six-months-have-elapsed" = some .yes ∧
    status differentExpenseClock "specific-expense-claim-supported" = some .yes ∧
    status differentExpenseClock "six-months-have-elapsed" = some .unknown ∧
    status sameLabelDifferentOutlay "six-months-have-elapsed" = some .unknown ∧
    status sameOutlayDifferentExtent "six-months-have-elapsed" = some .unknown ∧
    status independentlyTimedExpense "six-months-have-elapsed" = some .yes ∧
    status wrongExpenseInvocation "invoked-limitation-blocks-enforcement" = some .no := by decide

theorem individual_presumption_runs_from_consumer_supply_and_remains_rebuttable :
    timeOf inferredDefect "consumer-supply-starts-individual-presumption-window" = some 14 ∧
    status inferredDefect "cure-expenses-statutory-basis" = some .yes ∧
    status afterOneYear "consumer-supply-starts-individual-presumption-window" = some .no ∧
    status beforeConsumerSupply "consumer-supply-starts-individual-presumption-window" = some .no ∧
    status wrongYearAnchor "consumer-supply-starts-individual-presumption-window" = some .unknown ∧
    status acceptedCounterproof "cure-expenses-statutory-basis" = some .no ∧
    status unsupportedProcedure "cure-expenses-statutory-basis" = some .unknown := by decide

theorem ongoing_presumption_requires_the_consumers_ongoing_provision :
    timeOf (continuousPresumption 25) "consumer-supply-starts-continuous-presumption-window" = some 14 ∧
    status (continuousPresumption 25) "consumer-supply-starts-individual-presumption-window" = some .no ∧
    status (continuousPresumption 46) "consumer-supply-starts-continuous-presumption-window" = some .no := by decide

theorem commercial_approval_and_persisting_rights_are_separate :
    status commercialApproval "commercial-review-blocks-recourse" = some .yes ∧
    status commercialApproval "specific-expense-claim-supported" = some .no ∧
    status preservedCommercialRights "specific-expense-claim-supported" = some .yes ∧
    status supplierFraud "specific-expense-claim-supported" = some .yes ∧
    status openCommercial "specific-expense-claim-supported" = some .unknown ∧
    status wrongSupplierCommercial "specific-expense-claim-supported" = some .no := by decide

theorem protective_cutoff_is_the_b2b_claim_not_the_consumers_exercise :
    status adverseBefore "prior-detrimental-waiver-unusable" = some .yes ∧
    status adverseAfter "prior-detrimental-waiver-unusable" = some .no ∧
    status adverseAtSameMark "prior-detrimental-waiver-unusable" = some .unknown ∧
    status adverseOrderedSameMark "prior-detrimental-waiver-unusable" = some .yes ∧
    status waiverWithOpenAssertion "prior-detrimental-waiver-unusable" = some .unknown ∧
    status avoidanceActual "circumvention-does-not-avoid-recourse" = some .yes ∧
    status avoidanceOtherIssue "circumvention-does-not-avoid-recourse" = some .no := by decide

theorem higher_link_preserves_immediate_relation_and_its_own_clock :
    status tierOmission "further-link-recourse-supported" = some .yes ∧
    timeOf tierOmission "omission-limitation-starts-at-exercise" = some 33 ∧
    status upperWrongLower "further-link-recourse-supported" = some .no ∧
    status withoutUpperBusiness "further-link-recourse-supported" = some .no ∧
    status noContiguous "business-contract-in-digital-subtitle" = some .no ∧
    status cyclicChain "business-contract-in-digital-subtitle" = some .no ∧
    status lowerBeforeRetail "further-link-recourse-supported" = some .no ∧
    status tierCure "further-link-recourse-supported" = some .yes ∧
    timeOf tierCure "cure-limitation-starts-at-fulfilment" = some 45 ∧
    status tierCureNotSatisfied "further-link-recourse-supported" = some .yes ∧
    status tierCureNotSatisfied "cure-limitation-starts-at-fulfilment" = some .no := by decide

theorem purchase_switch_does_not_assert_an_expense_claim :
    purchase baseOmission "purchase-recourse-digital-final-contract-excludes-sections-445a-445b-and-478" = some .yes ∧
    purchase noProvisionDuty "purchase-recourse-digital-provider-subtitle-applies-instead" = some .yes ∧
    purchase noProvisionDuty "purchase-recourse-separately-assessed-digital-provider-recourse" = some .no ∧
    purchase baseOmission "purchase-recourse-separately-assessed-digital-provider-recourse" = some .yes ∧
    purchase physicallyIntegratedGoods "purchase-recourse-digital-provider-subtitle-applies-instead" = some .no ∧
    purchase separateHardware "purchase-recourse-digital-provider-subtitle-applies-instead" = some .yes ∧
    purchase transitionalSwitchOpen "purchase-recourse-digital-provider-subtitle-applies-instead" = some .unknown := by decide

private def demo (suffix description : String) (f : Facts) : PackageCase := {
  id := "DIGI-TU-" ++ suffix, description, findings := f.rules ++ f.purchaseRules, asOf := some f.now,
  issues := ["Die Übergangszuordnung der konkreten Verträge, kalendarisch ermittelte Fristgrenzen, Ergebnis der handelsrechtlichen Prüfung und rechtsförmige Geltendmachung werden gesondert ausgewiesen."] }

def cases : List PackageCase := [
  demo "OMISSION" "An den Verbraucher geschuldete Bereitstellung bleibt wegen eines konkreten Vorgangs des Vertriebspartners aus. Beendigung t24, Aufwendung 1700 Cent t31." baseOmission,
  demo "OLD-PROVIDER" "Der geprüfte Unternehmervertrag wurde vor dem 1. Januar 2022 geschlossen. Der Produktendvertrag fällt in den Digitalbereich." oldBusiness,
  demo "OLD-CONSUMER" "Älterer Verbraucherendvertrag mit einschlägiger späterer Bereitstellung. Der Unternehmervertrag wurde ab 2022 geschlossen." oldConsumer,
  demo "OLD-CONSUMER-UNCERTAIN" "Bei dem älteren Verbraucherendvertrag ist der rechtlich erhebliche Beginn späterer Bereitstellung noch offen." oldConsumerProvisionUnclear,
  demo "NOT-END-CONTRACT" "Der vorgelegte Vertrag ist ausdrücklich nicht der Endvertrag des abgegrenzten Leistungsgegenstands." mismatchedEndContract,
  demo "PROVIDER-NO-SUPPLY-DUTY" "Der Vertrag dient der digitalen Leistung, verpflichtet diesen Partner aber nicht zu ihrer konkreten Bereitstellung." noProvisionDuty,
  demo "INTEGRATED-GOODS" "Zum Endvertrag gehört eine Ware, deren Funktionen ohne das geschuldete digitale Element nicht erfüllt werden können." physicallyIntegratedGoods,
  demo "SEPARATE-HARDWARE" "Das digitale Produkt ist mit einer Sache aus einem anderen Vertrag verbunden. Geprüft wird seine eigenständige digitale Pflicht." separateHardware,
  demo "PURCHASE-TEMPORAL-OPEN" "Der sachliche Digitalbereich ist bestätigt. Die konkrete zeitliche Anwendbarkeit des § 445c im Bezug zur Kaufrechtsprüfung ist offen." transitionalSwitchOpen,
  demo "NO-EXERCISE" "Unterbliebene Bereitstellung und die Möglichkeit der Beendigung werden festgestellt. Laut vollständiger Akte hat der Verbraucher das Recht nicht ausgeübt." justRightNotExercised,
  demo "END-OTHER-RECIPIENT" "Beendigung wurde nur gegenüber einem anderen Empfänger erklärt." terminationWrongRecipient,
  demo "END-SUPPLY-DISPUTED" "Eine Quelle belegt rechtlich relevante Verbraucherbereitstellung vor t24. Die andere Akte nimmt für genau diese Pflicht vollständige Nichtbereitstellung an." contradictoryEndSupply,
  demo "OMISSION-DIFFERENT-PROVIDER" "Die behauptete Ursache liegt bei einem anderen Unternehmer als dem vertraglichen Schuldner der ausgewerteten Stufe." wrongOmissionCause,
  demo "OMISSION-NO-CAUSE" "Ein tatsächlicher Vorgang des Vertriebspartners ist festgestellt. Er hat die versäumte Verbraucherbereitstellung ausdrücklich nicht verursacht." otherOutput,
  demo "OMISSION-NO-OUTLAY" "Die Fallakte verneint einen im Verhältnis zum Verbraucher tatsächlich entstandenen Aufwand." notIncurred,
  demo "AMOUNT-OPEN" "Der tatsächlich erforderliche Aufwand ist belegt. Seine konkrete Höhe steht noch nicht fest." expenseUnknownAmount,
  demo "MISSING-LIMIT-BOUNDARY" "Wirksame Ausübung und Aufwendung sind belegt. Die kalendarische Sechsmonatsgrenze ist offen." missingPeriod,
  demo "LIMIT-WRONG-ANCHOR" "Vorgelegte Fristgrenze knüpft an eine Kostenrechnung statt an die wirksame Ausübung an." falseClock,
  demo "LIMIT-OTHER-EXPENSE" "Die weitere Aufwendung hat eine eigene Kennung, einen anderen Aufwandstag und einen anderen Betrag. Der vorgelegte Fristbeleg betrifft den ersten Anspruch." differentExpenseClock,
  demo "LIMIT-DUPLICATED-EXPENSE-LABEL" "Die Kennung wird wiederverwendet, obwohl der Aufwand anhand von Ereignis und Betrag eine andere Position bezeichnet." sameLabelDifferentOutlay,
  demo "LIMIT-DIFFERENT-EXTENT" "Bei unverändertem Ereignis betrifft der zugeordnete Fristbeleg einen anderen bezifferten Forderungsumfang." sameOutlayDifferentExtent,
  demo "LIMIT-EXPENSE-SPECIFIC-PROOF" "Für die neue selbständige Aufwendung ist der Fristablauf mit einem eigenen Beleg zum gleichen gesetzlichen Auslöser bestimmt." independentlyTimedExpense,
  demo "LIMIT-DEFENCE-OTHER-EXPENSE" "Für die weitere Aufwendung ist die Frist belegt abgelaufen. Die konkret erhobene Einrede erfasst allein die ursprüngliche Aufwendung." wrongExpenseInvocation,
  demo "LIMIT-PENDING" "Die rechtlich zutreffende Sechsmonatsgrenze t56 liegt nach der Bewertung t50." clockLater,
  demo "LIMIT-BARRED" "Der Vertriebspartner erhebt t46 nach der kalendarischen Grenze t44 die auf diese Aufwendung bezogene Verjährungseinrede." barredAfterExpiry,
  demo "LIMIT-INVOCATION-TOO-EARLY" "Die konkrete Verjährungseinrede wurde t38 vor Ablauf t44 erhoben. Ein gesonderter Fortwirkungsgrund fehlt." earlyInvocationOnly,
  demo "LIMIT-PRIOR-DEFENCE-EFFECTIVE-AFTER" "Die für den späteren Fristablauf rechtlich wirksam fortgeltende frühere Einrede ist separat belegt." validAdvanceInvocation,
  demo "CURE" "Konkret geltend gemachter Exportmangel war bereits bei Bereitstellung durch den Vertriebspartner t10 vorhanden. Erforderliche Aufwendung entsteht t32. Vollständige Erfüllung t41." baseCure,
  demo "CURE-DEFECT-ONLY-LATER" "Derselbe Mangel lag bei Bereitstellung durch den Vertriebspartner ausdrücklich nicht vor. Eine andere gesetzliche Grundlage im Modell fehlt." defectOnlyLater,
  demo "CURE-DIFFERENT-VERSION" "Vorgelagerte Lieferung betraf eine andere Produktversion im rechtlich erheblichen Umfang." providerDistinctVersion,
  demo "CURE-ONLY-PARTLY-FULFILLED" "Der Unternehmer hat den vertragsgemäßen Zustand wiederhergestellt. Die vollständige Erfüllung der Ansprüche nach § 327l Absatz 1 ist ausdrücklich verneint." notFullCure,
  demo "CURE-COST-UNRELATED" "Der benannte Betrag war nach § 327l Absatz 1 nicht zu tragen." allegedCompensationNotCure,
  demo "CURE-CLOCK-WRONG-START" "Fristbeleg rechnet ab Verlangen t26 statt ab der maßgeblichen vollständigen Leistung t41." wrongCureClock,
  demo "CURE-CLOCK-RUNNING" "Vollständige Erfüllung t41 startet die Sechsmonatsfrist. Ihre erste ausgeschlossene Zeitmarke liegt nach der aktuellen Prüfung." validBeforeLimit,
  demo "UPDATE-OMITTED" "Ein nach § 327f Absatz 1 erforderliches Sicherheitsupdate wurde bis zur maßgeblichen Zeit nicht bereitgestellt. Ausfall ist dem Vertriebspartner kausal zugeordnet." missedUpdate,
  demo "UPDATE-NOTICE-OMITTED" "Gesetzliches Update wurde zur Verfügung gestellt. Der Vertriebspartner verursachte die gesondert geprüfte gesetzliche Informationspflichtverletzung." missedNotice,
  demo "UPDATE-CONTRACTUAL-ONLY" "Akte enthält ausdrücklich kein einschlägiges gesetzlich geschuldetes Update. Vorgetragen wird nur eine vertragliche Aktualisierung." onlyAgreedUpdate,
  demo "UPDATE-NO-DISTRIBUTOR-CAUSE" "Gesetzliches Update wurde unterlassen. Der Vertriebspartner hat diese Verletzung ausdrücklich nicht verursacht." updateNotCaused,
  demo "PRESUMPTION-YEAR" "Tatsächliche Leistung durch den Vertriebspartner t10 und an den Verbraucher t14. Passende Abweichung t25 innerhalb des rechtlich bestimmten Jahres. Gegenbeweis ausdrücklich verneint." inferredDefect,
  demo "PRESUMPTION-OUTSIDE-YEAR" "Der vorgelegte Beleg zeigt die Abweichung erst an der ersten ausgeschlossenen Marke t45." afterOneYear,
  demo "PRESUMPTION-BEFORE-CONSUMER" "Der vorgelegte nach § 327k zu würdigende Beleg liegt t12 vor Verbraucherbereitstellung t14." beforeConsumerSupply,
  demo "PRESUMPTION-WRONG-ANCHOR" "Jahresgrenze knüpft an die Bereitstellung des Vertriebspartners t10 statt an diejenige des Verbrauchers t14 an." wrongYearAnchor,
  demo "PRESUMPTION-REBUTTED" "Gegenbeweis hat die für den konkreten Defekt geltend gemachte Vermutung entkräftet." acceptedCounterproof,
  demo "PRESUMPTION-USE-OPEN" "Zeitliche Voraussetzungen sind belegt. Die rechtliche Verwendung der Vermutung bei der bezeichneten Stufe bleibt offen." unsupportedProcedure,
  demo "PRESUMPTION-CONTINUOUS" "Abweichung t25 während der bei t14 begonnenen und bis t46 laufenden Dauerbereitstellung." (continuousPresumption 25),
  demo "PRESUMPTION-CONTINUOUS-PAST-END" "Der vorgelegte Befund datiert auf die erste Marke nach der laufenden Verbraucherbereitstellung." (continuousPresumption 46),
  demo "HGB-APPROVAL" "Handelsrechtliche Genehmigungswirkung nach § 377 HGB zum exakt zugeordneten Geschäft und Mangel ist festgestellt." commercialApproval,
  demo "HGB-TIMELY" "Der rechtlich einschlägige handelsrechtliche Befund erhält wegen ordnungsgemäßer Rüge gerade diesen Anspruch." preservedCommercialRights,
  demo "HGB-FRAUD" "Vertriebspartner kann sich wegen konkret zugeordneter Arglist nicht auf § 377 HGB berufen." supplierFraud,
  demo "HGB-OPEN" "Handelsrechtliche Gleichordnung und Rechtsfolge sind für die zugeordnete Zahlung offen." openCommercial,
  demo "HGB-WRONG-SUPPLIER" "Die Feststellung zum Handelsgeschäft bezieht sich auf einen anderen Lieferanten." wrongSupplierCommercial,
  demo "WAIVER-BEFORE-ASSERTION" "Verbraucher übt das Beendigungsrecht t24 aus, Abrede t33, Geltendmachung des konkret betroffenen Unternehmerrückgriffs erst t36." adverseBefore,
  demo "WAIVER-AFTER-ASSERTION" "Die Abrede t38 folgt auf die tatsächliche Geltendmachung t36 desselben Aufwendungsersatzanspruchs." adverseAfter,
  demo "WAIVER-ORDER-OPEN" "Abrede und Geltendmachung haben dieselbe Marke. Die tatsächliche Reihenfolge ist offen." adverseAtSameMark,
  demo "WAIVER-ORDER-PROVEN" "Für gleiche Zeitmarke ist die vorangegangene Abrede tatsächlich festgestellt." adverseOrderedSameMark,
  demo "WAIVER-ASSERTION-OPEN" "Die zeitliche Einordnung der Abrede zur Geltendmachung bleibt offen." waiverWithOpenAssertion,
  demo "CIRCUMVENTION" "Eine anderweitige t34 verwirklichte Gestaltung umgeht die gesetzlichen Regeln vor Geltendmachung t36 gerade für diese Aufwendung." avoidanceActual,
  demo "CIRCUMVENTION-OTHER-ISSUE" "Die behauptete Gestaltung betrifft einen anderen konkreten Defekt als den geprüften Ausfall." avoidanceOtherIssue,
  demo "UPSTREAM-OMISSION" "Zusammenhängende Aufwandsstufe. Vorstufe macht ihren konkreten korrespondierenden Anspruch t33 geltend. Der betroffene Vertriebspartner hat den eigenen Aufwand t37." tierOmission,
  demo "UPSTREAM-WRONG-LOWER-AGREEMENT" "Die vorgelegte frühere Geltendmachung gehört zu einem anderen Vertrag der Vorstufe." upperWrongLower,
  demo "UPSTREAM-DEBTOR-NOT-BUSINESS" "Der unmittelbare Schuldner der weiteren Stufe ist für genau diese Geschäftsbeziehung kein Unternehmer." withoutUpperBusiness,
  demo "UPSTREAM-GAP" "Unmittelbarer Abnehmer der vorgelagerten Vereinbarung ist nicht der Partner der zugeordneten unteren Stufe." noContiguous,
  demo "UPSTREAM-CYCLE" "Die benannte Liste führt im selben Produktzweig zum Ausgangsunternehmer zurück." cyclicChain,
  demo "UPSTREAM-CLAIM-BEFORE-CONSUMER" "Vorstufe soll wegen der Nichtbereitstellung schon vor tatsächlicher Ausübung des Verbraucherrechts Aufwendungsersatz geltend gemacht haben." lowerBeforeRetail,
  demo "UPSTREAM-CURE" "Vorangegangener Aufwendungsersatz für Nacherfüllung wird t38 geltend gemacht und auf der unmittelbaren Vorstufe t45 vollständig erfüllt." tierCure,
  demo "UPSTREAM-CURE-PENDING" "Anspruch der Vorstufe ist geltend gemacht und begründet. Vollständige Erfüllung auf ihrer Stufe liegt noch nicht vor." tierCureNotSatisfied]

end Examples

def package : Package :=
  ⟨"digital-product-recourse", "Aufwendungsersatz und Vertriebskette für digitale Produkte nach §§ 327t–327u BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductRecourse
