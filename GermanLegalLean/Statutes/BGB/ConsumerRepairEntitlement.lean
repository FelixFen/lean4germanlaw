import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation
import GermanLegalLean.Statutes.BGB.ConsumerContractScope

namespace GermanLegalLean.BGB.ConsumerRepairEntitlement

open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open PerformanceBreach (Occurrence Record)

abbrev listedSource := "bgb.479a.1.1.listed-eu-product-group"
abbrev consumerSaleSource := "bgb.479a.1.2.bought-by-consumer"
abbrev purchaseRightsSource := "bgb.479a.1.3.no-available-section437-right"
abbrev requestSource := "bgb.479b.1.1.manufacturer-must-repair-on-request"
abbrev restorationSource := "bgb.479b.1.2.repair-and-restore-purpose-within-reasonable-time"
abbrev availabilitySource := "bgb.479b.2.1.within-eu-reparability-obligation"
abbrev impossibilitySource := "bgb.479b.2.2.repair-actually-or-legally-impossible"
abbrev earlierRepairSource := "bgb.479b.2.3.other-persons-earlier-repair-not-sufficient"
abbrev pricingSource := "bgb.479b.3.1.free-or-reasonably-priced-repair"
abbrev acceptanceSource := "bgb.479b.3.2.acceptance-and-corresponding-work-law"
abbrev cureSource := "bgb.479b.4.1.1.cure-under-section635"
abbrev selfHelpSource := "bgb.479b.4.1.2.self-help-and-reimbursement-under-section637"
abbrev reductionSource := "bgb.479b.4.1.3.reduce-payment-under-section638"
abbrev damagesSource := "bgb.479b.4.1.4.damages-under-sections280-and281"
abbrev expensesSource := "bgb.479b.4.1.4.wasted-expenditure-under-section284"
abbrev extendedNoDeadlineSource := "bgb.479b.4.2.section636-for-damages-or-wasted-expenditure"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def question (src label : String) : Guard := fact src label .unknown
private def found (id : String) (srcs : List String) (subject outcome : String) (guard : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"consumer-repair-" ++ id,srcs,subject,outcome,guard,if guard.established then event else none⟩

/-- Current text after the amendment of Art. 229 § 72 EGBGB. The first enactment is
proved separately. Applying the initial transitional provision calls for its own model. -/
def currentRegimeAt (d : DatedOccurrence) (asOf : Tick) : Guard :=
  let firstEnactment := Std.Time.PlainDate.ofYearMonthDayClip 2026 7 23
  let transitionAmendment := Std.Time.PlainDate.ofYearMonthDayClip 2026 10 28
  .all [d.scope asOf "Kalendertag der geprüften rechtlich erheblichen Handlung" listedSource,
    if (compare d.calendar.day firstEnactment).isLT then
      .check "Der Reparaturuntertitel war zu diesem Zeitpunkt noch nicht in Kraft" false
    else if (compare d.calendar.day transitionAmendment).isLT then
      question listedSource "Reichweite des damals geltenden Art. 229 § 72 Satz 1 EGBGB für diesen konkreten historischen Vorgang"
    else
      .check "Erstverkündung und spätere Fassung des Übergangsrechts sind am bezeichneten Kalendertag in Kraft" true]

structure GoodsRef where
  purchase : String
  product : String
  buyer : String
  seller : String
  deriving BEq, Repr

structure GoodsIssue where
  goods : GoodsRef
  failure : String
  deriving BEq, Repr

structure Matter where
  sale : Sale
  buyerRole : ConsumerContractScope.RoleEvidence := .given .unknown
  failure : String
  datedRegime : Evidence := .unknown
  isGoodUnderThisSubtitle : Evidence := .unknown
  reviewedRegimeEvent : Option DatedOccurrence := none
  deriving Repr

def Matter.goods (m : Matter) : GoodsRef := ⟨m.sale.id,m.sale.thing,m.sale.buyer,m.sale.seller⟩

def Matter.issue (m : Matter) : GoodsIssue := ⟨m.goods,m.failure⟩

def Matter.subject (m : Matter) : String := m.sale.subject ++ ", Reparaturanlass " ++ m.failure

def Matter.context (m : Matter) (t : Tick) (src : String) : Guard := .all [
  .check "Reparaturanlass ist bezeichnet und bezieht sich auf einen beobachteten Zeitpunkt nach Kauf"
    (!m.failure.isEmpty && m.sale.conclusion.atTime ≤ t && t ≤ m.sale.asOf),
  fact src "Die geprüfte Fassung dieses Untertitels ist sachlich und zeitlich für diesen Vorgang anwendbar" m.datedRegime,
  (match m.reviewedRegimeEvent with
   | some d => if d.occurrence.atTime == t then currentRegimeAt d m.sale.asOf else .top
   | none => .top),
  fact src "Der bezeichnete Kaufgegenstand ist im konkreten Sachverhalt eine erfasste Ware" m.isGoodUnderThisSubtitle]

def Matter.consumerPurchase (m : Matter) (t : Tick) : Guard := .all [
  m.context t consumerSaleSource, m.sale.scope consumerSaleSource,
  m.buyerRole.guard m.sale.buyer m.sale.id m.sale.conclusion.atTime m.sale.asOf true]

structure ProofTimes where
  firstIncluded : Tick
  lastInclusive : Tick
  boundsLegallyDetermined : Evidence := .unknown
  deriving Repr

def ProofTimes.includes (r : ProofTimes) (t asOf : Tick) (src : String)
    (completeLegalPeriod : Bool := false) : Guard := .all [
  .check "Geprüfter Zeitpunkt liegt im beobachteten Zeitraum" (t ≤ asOf),
  match r.boundsLegallyDetermined with
  | .yes =>
    if r.lastInclusive < r.firstIncluded then
      fact src "Belegte Grenzen des rechtlich maßgeblichen Zeitraums widersprechen einander" .disputed
    else if r.firstIncluded ≤ t && t ≤ r.lastInclusive then .top
    else if completeLegalPeriod then .bottom
    else question src "Entsprechender zeitlich zugeordneter Befund für den konkreten Prüfzeitpunkt"
  | .disputed => fact src "Zeitliche Grenzen des Befunds sind streitig" .disputed
  | _ => question src "Rechtlich zugeordneter Anfang und Ende des maßgeblichen Zeitraums"]

structure AnnexMembership where
  product : GoodsRef
  group : String
  annexVersion : String
  whenRelevant : ProofTimes
  listedInApplicableAnnexII : Evidence := .unknown
  deriving Repr

def AnnexMembership.scope (a : AnnexMembership) (m : Matter) (t : Tick) : Guard := .all [
  m.context t listedSource,
  .check "Ermittelte Produktgruppe gehört genau zu dieser Ware und bezeichnet die anwendbare Anhangfassung"
    (a.product == m.goods && !a.group.isEmpty && !a.annexVersion.isEmpty),
  a.whenRelevant.includes t m.sale.asOf listedSource,
  fact listedSource "Die für die Ware festgestellte Produktgruppe ist in der anwendbaren Fassung des Anhangs II zur Richtlinie (EU) 2024/1799 aufgeführt"
    a.listedInApplicableAnnexII]

structure PurchaseRights where
  issue : GoodsIssue
  whenRelevant : ProofTimes
  cure : Evidence := .unknown
  withdrawal : Evidence := .unknown
  priceReduction : Evidence := .unknown
  damages : Evidence := .unknown
  expenses : Evidence := .unknown
  deriving Repr

def PurchaseRights.anyRight (w : PurchaseRights) : Guard := .any [
  fact purchaseRightsSource "Nacherfüllung aus dem Kaufmangelrecht steht für diesen Rechtszustand zu" w.cure,
  fact purchaseRightsSource "Kaufrechtlicher Rücktritt steht für diesen Rechtszustand zu" w.withdrawal,
  fact purchaseRightsSource "Kaufrechtliche Minderung steht für diesen Rechtszustand zu" w.priceReduction,
  fact purchaseRightsSource "Kaufrechtlicher Schadensersatz steht für diesen Rechtszustand zu" w.damages,
  fact purchaseRightsSource "Kaufrechtlicher Ersatz vergeblicher Aufwendungen steht für diesen Rechtszustand zu" w.expenses]

def PurchaseRights.absent (w : PurchaseRights) (m : Matter) (t : Tick) : Guard := .all [
  m.context t purchaseRightsSource,
  .check "Bewertete Kaufmängelrechte gehören zu dieser Ware, diesem Kauf und diesem Reparaturanlass" (w.issue == m.issue),
  w.whenRelevant.includes t m.sale.asOf purchaseRightsSource,
  .deny w.anyRight]

structure ScopeFacts where
  matter : Matter
  membership : AnnexMembership
  purchaseRights : PurchaseRights
  deriving Repr

def ScopeFacts.applies (s : ScopeFacts) (t : Tick) : Guard := .all [
  s.membership.scope s.matter t, s.matter.consumerPurchase t, s.purchaseRights.absent s.matter t]

def ScopeFacts.rules (s : ScopeFacts) : List (Branch String) :=
  let t := s.matter.sale.asOf
  let subject := s.matter.subject
  [found "listed-product-group" [listedSource] subject
    "Genau diese Ware gehört zu der in der anwendbaren Fassung des Anhangs II aufgeführten Produktgruppe"
    (s.membership.scope s.matter t),
   found "consumer-bought-this-good" [consumerSaleSource] subject
    "Der bezeichnete Käufer hat diese Ware als Verbraucher gekauft" (s.matter.consumerPurchase t),
   found "no-purchase-remedy-for-this-issue" [purchaseRightsSource] subject
    "Die Fallbelege schließen die Rechte nach § 437 BGB für diese Ware und diesen Reparaturanlass aus"
    (s.purchaseRights.absent s.matter t),
   found "title-scope" [listedSource,consumerSaleSource,purchaseRightsSource] subject
    "Die bezeichnete Ware und der geprüfte Reparaturanlass erfüllen § 479a" (s.applies t)]

structure RepairRef where
  issue : GoodsIssue
  repair : String
  manufacturer : String
  deriving BEq, Repr

structure Maker where
  id : String
  goods : GoodsRef
  qualifiesAsManufacturerForThisGood : Evidence := .unknown
  deriving Repr

def Maker.scope (maker : Maker) (m : Matter) (source : String) : Guard := .all [
  .check "Hersteller und das von ihm hergestellte Produkt sind dem Kaufgegenstand zugeordnet"
    (!maker.id.isEmpty && maker.goods == m.goods),
  fact source "Herstellereigenschaft für diese Ware im Sinne der anzuwendenden Reparaturregeln ist festgestellt"
    maker.qualifiesAsManufacturerForThisGood]

structure ReparabilityObligation where
  ref : RepairRef
  euInstrument : String
  work : String
  requiredWithin : ProofTimes
  operativeRepairRequirementCoversThisExtent : Evidence := .unknown
  deriving Repr

def ReparabilityObligation.covers (r : ReparabilityObligation) (ref : RepairRef) (t asOf : Tick) : Guard := .all [
  .check "EU-Reparierbarkeit, konkrete Reparatur, Rechtsakt und sachlicher Umfang sind einander zugeordnet"
    (r.ref == ref && !r.euInstrument.isEmpty && !r.work.isEmpty),
  r.requiredWithin.includes t asOf availabilitySource true,
  fact availabilitySource "Reparierbarkeit einschließlich der im konkreten Umfang erforderlichen Ersatzteile muss nach dem einschlägigen EU-Rechtsakt gewährleistet werden"
    r.operativeRepairRequirementCoversThisExtent]

structure Impediments where
  ref : RepairRef
  whenRelevant : ProofTimes
  physicallyImpossible : Evidence := .unknown
  legallyImpossible : Evidence := .unknown
  deriving Repr

def Impediments.impossible (i : Impediments) : Guard := .any [
  fact impossibilitySource "Die konkret bezeichnete Reparatur ist tatsächlich unmöglich" i.physicallyImpossible,
  fact impossibilitySource "Die konkret bezeichnete Reparatur ist rechtlich unmöglich" i.legallyImpossible]

def Impediments.scope (i : Impediments) (ref : RepairRef) (t asOf : Tick) : Guard := .all [
  .check "Hindernisprüfung gehört genau zu dieser Ware und dem bezeichneten Reparaturumfang" (i.ref == ref),
  i.whenRelevant.includes t asOf impossibilitySource]

structure RepairRequest where
  ref : RepairRef
  demand : Occurrence
  byConsumer : String
  addressedTo : String
  legallyRelevantDemandForThisRepair : Evidence := .unknown
  deriving Repr

def RepairRequest.scope (r : RepairRequest) (m : Matter) (ref : RepairRef) (bearer : String) : Guard := .all [
  .check "Verlangen betrifft Verbraucher, gesetzlichen Adressaten und diese Reparatur"
    (r.ref == ref && r.byConsumer == m.sale.buyer && r.addressedTo == bearer && !r.demand.name.isEmpty),
  r.demand.observed m.sale.asOf "Konkretes Verlangen nach Reparatur" [requestSource],
  fact requestSource "Die bezeichnete Person hat dieses Reparaturverlangen wirksam an den zuständigen Adressaten gerichtet"
    r.legallyRelevantDemandForThisRepair,
  .check "Reparaturverlangen datiert frühestens zum Kauf" (m.sale.conclusion.atTime ≤ r.demand.atTime)]

structure Facts where
  scopeFacts : ScopeFacts
  manufacturer : Maker
  repair : String
  reparable : ReparabilityObligation
  impediments : Impediments
  request : Record RepairRequest := {}
  deriving Repr

def Facts.ref (f : Facts) : RepairRef := ⟨f.scopeFacts.matter.issue,f.repair,f.manufacturer.id⟩
def Facts.matter (f : Facts) : Matter := f.scopeFacts.matter
def Facts.asOf (f : Facts) : Tick := f.matter.sale.asOf

def Facts.regulatoryReach (f : Facts) (atTime : Tick) : Guard := .all [
  f.scopeFacts.applies atTime, f.manufacturer.scope f.matter availabilitySource,
  .check "Konkreter Reparaturumfang ist bezeichnet" !f.repair.isEmpty,
  f.reparable.covers f.ref atTime f.asOf]

def Facts.obligationAt (f : Facts) (atTime : Tick) : Guard := .all [
  f.regulatoryReach atTime, f.impediments.scope f.ref atTime f.asOf, .deny f.impediments.impossible]

def Facts.obligationOnRequest (f : Facts) : Guard := .all [
  f.obligationAt f.asOf,
  f.request.guard "Wirksames Verlangen nach genau dieser Reparatur beim zuständigen Hersteller" [requestSource]
    (fun r => .all [r.scope f.matter f.ref f.manufacturer.id,f.obligationAt r.demand.atTime])]

def Facts.baseRules (f : Facts) : List (Branch String) :=
  let label := f.matter.subject ++ ", Reparatur " ++ f.repair
  [found "manufacturer-reparability-duty-within-identified-period" [availabilitySource] label
    "Der Hersteller muss Reparierbarkeit für den geprüften zeitlichen und gegenständlichen Umfang unionsrechtlich gewährleisten"
    (f.regulatoryReach f.asOf),
   found "repair-is-impossible-within-identified-scope" [impossibilitySource] label
    "Die rechtlich zugeordnete tatsächliche oder rechtliche Unmöglichkeit schließt diesen Reparaturanspruch aus"
    (.all [f.regulatoryReach f.asOf, f.impediments.scope f.ref f.asOf f.asOf, f.impediments.impossible]),
   found "manufacturer-must-repair-on-consumer-demand" [requestSource,availabilitySource,impossibilitySource] label
    "Der Hersteller ist auf das zugeordnete Verlangen zur Reparatur im bezeichneten Umfang verpflichtet"
    f.obligationOnRequest]

inductive AccessBasis where
  | possession | access
  deriving BEq, Repr

def AccessBasis.label : AccessBasis → String
  | .possession => "Hersteller hat die Ware tatsächlich im Besitz"
  | .access => "Hersteller hat Zugang zur Ware"

structure RepairAccess where
  ref : RepairRef
  id : String
  basis : AccessBasis
  event : Occurrence
  firstRelevantAccessOrPossession : Evidence := .unknown
  relevantBasisEstablished : Evidence := .unknown
  deriving Repr

def RepairAccess.scope (a : RepairAccess) (f : Facts) : Guard := .all [
  .check "Besitz oder Zugang betrifft Ware, Hersteller und genau diese Reparatur"
    (a.ref == f.ref && !a.id.isEmpty),
  a.event.observed f.asOf "Rechtlich erheblicher Besitz oder Zugang zur Ware" [restorationSource],
  fact restorationSource a.basis.label a.relevantBasisEstablished,
  fact restorationSource "Ein früherer die Frist bereits auslösender Besitz oder Zugang ist ausgeschlossen"
    a.firstRelevantAccessOrPossession]

structure RetainedAccess where
  ref : RepairRef
  access : String
  demand : String
  atDemand : Tick
  remainsAvailableAtDemand : Evidence := .unknown
  deriving Repr

def RetainedAccess.scope (p : RetainedAccess) (f : Facts) (a : RepairAccess) (r : RepairRequest) : Guard :=
  if p.ref == f.ref && p.access == a.id && p.demand == r.demand.name && p.atDemand == r.demand.atTime then
    fact restorationSource "Früherer Besitz oder Zugang bestand beim späteren tatsächlichen Reparaturverlangen noch"
      p.remainsAvailableAtDemand
  else question restorationSource "Fortdauerbeleg für genau diese Ware, diesen Zugang und dieses spätere Verlangen"

structure ReasonableTime where
  ref : RepairRef
  request : String
  access : String
  startsAt : Tick
  lastInclusive : Tick
  durationLegallyReasonable : Evidence := .unknown
  deriving Repr

def ReasonableTime.scope (r : ReasonableTime) (f : Facts) (access : RepairAccess) (request : RepairRequest) : Guard := .all [
  .check "Angemessener Zeitraum gehört zu genau dieser Reparatur, diesem Verlangen und diesem Auslöser"
    (r.ref == f.ref && r.request == request.demand.name && r.access == access.id &&
      r.startsAt == max request.demand.atTime access.event.atTime && r.startsAt ≤ r.lastInclusive),
  fact restorationSource "Für die konkrete Ware und Reparatur wurde der rechtlich angemessene letzte Zeitpunkt bestimmt"
    r.durationLegallyReasonable]

inductive RepairCharge where
  | free (legallyAgreed : Evidence)
  | paid (minorUnits : Nat) (currency : String) (chargeGovernsThisRepair : Evidence) (amountReasonable : Evidence)
  | unknown | disputed
  deriving Repr

def RepairCharge.paidTerms : RepairCharge → Guard
  | .free .yes => .bottom
  | .free .disputed => fact acceptanceSource "Entgeltlichkeit der bezeichneten Reparatur ist streitig" .disputed
  | .free _ => question acceptanceSource "Ob die bezeichnete Reparatur unentgeltlich oder zu tragendem Entgelt erfolgt"
  | .paid amount currency e _ => .all [
    .check "Entgelt für genau diese Reparatur ist positiv und mit Einheit bezeichnet" (amount > 0 && !currency.isEmpty),
    fact acceptanceSource "Genau diese Reparatur erfolgt nach ihren Bedingungen entgeltlich" e]
  | .unknown => question acceptanceSource "Ob die bezeichnete Reparatur entgeltlich erfolgt"
  | .disputed => fact acceptanceSource "Entgeltlichkeit der bezeichneten Reparatur ist streitig" .disputed

def RepairCharge.compliant : RepairCharge → Guard
  | .free e => fact pricingSource "Reparatur erfolgt für den Verbraucher unentgeltlich" e
  | .paid amount currency established reasonable => .all [
    (RepairCharge.paid amount currency established reasonable).paidTerms,
    fact pricingSource "Entgelt dieser Reparatur ist nach den konkreten Umständen angemessen" reasonable]
  | .unknown => question pricingSource "Unentgeltlichkeit oder Angemessenheit des konkreten Entgelts"
  | .disputed => fact pricingSource "Unentgeltlichkeit oder Angemessenheit für diese Reparatur ist streitig" .disputed

structure WorkEvidence where
  ref : RepairRef
  id : String
  performed : Occurrence
  undertakenAsTheRequestedRepair : Evidence := .unknown
  meetsEuRepairDefinition : Evidence := .unknown
  restoredIntendedUse : Evidence := .unknown
  charges : RepairCharge := .unknown
  deriving Repr

def WorkEvidence.scope (w : WorkEvidence) (f : Facts) (r : RepairRequest) : Guard := .all [
  .check "Arbeitsvorgang ist eindeutig dasselbe Reparaturverlangen, dieselbe Ware und derselbe Hersteller"
    (w.ref == f.ref && !w.id.isEmpty),
  w.performed.observed f.asOf "Die bezeichnete Reparaturarbeit wurde ausgeführt" [restorationSource],
  .check "Die Reparaturarbeit erfolgte frühestens beim Verlangen" (r.demand.atTime ≤ w.performed.atTime),
  fact restorationSource "Diese Arbeit wurde in Vollzug des genau bezeichneten Reparaturverlangens geleistet"
    w.undertakenAsTheRequestedRepair]

structure Refusal where
  ref : RepairRef
  event : Occurrence
  otherWork : String
  exclusivelyBecauseThirdPartyPreviouslyRepaired : Evidence := .unknown
  deriving Repr

def Refusal.prohibited (r : Refusal) (f : Facts) : Guard := .all [
  .check "Ablehnung und eigenständig bezeichnete frühere Reparatur beziehen sich auf dieselbe Ware und den geprüften Auftrag"
    (r.ref == f.ref && !r.otherWork.isEmpty),
  r.event.observed f.asOf "Hersteller lehnt Reparatur aus bezeichnetem Grund ab" [earlierRepairSource],
  f.obligationAt r.event.atTime,
  f.request.guard "Dieses Reparaturverlangen ist bei Ablehnung vorhanden" [earlierRepairSource]
    (fun demand => .all [demand.scope f.matter f.ref f.manufacturer.id,
      .check "Ablehnung folgt auf das Reparaturverlangen" (demand.demand.atTime ≤ r.event.atTime)]),
  fact earlierRepairSource "Einziger Ablehnungsgrund ist die vorausgegangene Reparatur durch einen anderen Betrieb oder eine andere Person"
    r.exclusivelyBecauseThirdPartyPreviouslyRepaired]

structure ChargeOffer where
  ref : RepairRef
  notice : Occurrence
  presentedTo : String
  terms : RepairCharge
  concernsExactlyThisRepairPrice : Evidence := .unknown
  deriving Repr

def ChargeOffer.scope (q : ChargeOffer) (f : Facts) : Guard := .all [
  .check "Preisangebot gilt für die bezeichnete Reparatur bei diesem Verbraucher"
    (q.ref == f.ref && q.presentedTo == f.matter.sale.buyer),
  q.notice.observed f.asOf "Preisbedingungen für diese Reparatur übermittelt" [pricingSource],
  f.obligationAt q.notice.atTime,
  fact pricingSource "Preisangebot gehört zur konkreten beantragten Reparatur" q.concernsExactlyThisRepairPrice]

structure AcceptanceReview where
  ref : RepairRef
  work : String
  atTime : Tick
  requiredUnderCorresponding640 : Evidence := .unknown
  deriving Repr

def AcceptanceReview.scope (a : AcceptanceReview) (f : Facts) (w : WorkEvidence) : Guard := .all [
  .check "Abnahmebeurteilung betrifft diese entgeltliche Reparatur und den konkreten Arbeitserfolg"
    (a.ref == f.ref && a.work == w.id && w.performed.atTime ≤ a.atTime && a.atTime == f.asOf),
  fact acceptanceSource "Die Abnahmepflicht nach dem entsprechend anwendbaren § 640 ist für den konkreten Reparaturerfolg festgestellt"
    a.requiredUnderCorresponding640]

structure Procedure where
  access : Record RepairAccess := {}
  clock : Option ReasonableTime := none
  work : Record WorkEvidence := {}
  refusal : Record Refusal := {}
  quoted : Record ChargeOffer := {}
  acceptance : Option AcceptanceReview := none
  continuedAccess : Option RetainedAccess := none
  deriving Repr

def WorkEvidence.establishedWork (w : WorkEvidence) (f : Facts) : Guard :=
  f.request.guard "Dem Hersteller lag dieses Reparaturverlangen vor" [requestSource]
    (fun request => .all [request.scope f.matter f.ref f.manufacturer.id, f.obligationAt request.demand.atTime,
      w.scope f request])

def Procedure.ready (p : Procedure) (f : Facts) : Guard :=
  p.access.guard "Rechtlich erheblicher erster Besitz oder Zugang zur Ware" [restorationSource]
    (fun a => .all [a.scope f, f.request.guard "Reparaturverlangen und Warenzugang sind derselben Reparatur zugeordnet"
      [requestSource,restorationSource]
      (fun r => .all [r.scope f.matter f.ref f.manufacturer.id,
        f.obligationAt (max a.event.atTime r.demand.atTime),
        if a.event.atTime < r.demand.atTime then
          match p.continuedAccess with
          | some continuation => continuation.scope f a r
          | none => question restorationSource "Fortdauer des früheren Besitzes oder Zugangs bis zum tatsächlichen Reparaturverlangen"
        else .top])])

def Procedure.start (p : Procedure) (f : Facts) : Option Tick :=
  if (p.ready f).established then
    p.access.selected.bind fun a => f.request.selected.map fun r => max a.event.atTime r.demand.atTime
  else none

def Procedure.timelyRestoration (p : Procedure) (f : Facts) (w : WorkEvidence) : Guard := .all [
  w.establishedWork f,
  fact restorationSource "Die Bewertung der Reparatur nach Art. 2 Nr. 20 der Verordnung (EU) 2024/1781 in der Fassung vom 13. Juni 2024 liegt für diese Maßnahme vor"
    w.meetsEuRepairDefinition,
  fact restorationSource "Die Ware erfüllt nach dieser Reparatur ihren konkreten, vorgesehenen Verwendungszweck"
    w.restoredIntendedUse,
  p.ready f,
  match p.access.selected, f.request.selected, p.clock with
  | some a, some r, some frame => .all [
    frame.scope f a r,
    .check "Reparaturleistung erfolgte innerhalb des für diesen Auftrag maßgeblichen Zeitraums"
      (frame.startsAt ≤ w.performed.atTime && w.performed.atTime ≤ frame.lastInclusive)]
  | _, _, _ => question restorationSource "Sachgerecht bemessener Zeitraum und sein auslösendes Ereignis"]

def Procedure.rules (p : Procedure) (f : Facts) : List (Branch String) :=
  let label := f.matter.subject ++ ", Reparatur " ++ f.repair
  let work (cond : WorkEvidence → Guard) := p.work.guard "Diese konkrete erbrachte Arbeit" [restorationSource] cond
  let paidWork := work (fun w => .all [w.establishedWork f,w.charges.paidTerms])
  [found "performance-clock-starts-with-demand-and-availability" [restorationSource] label
    "Der rechtlich erhebliche Besitz oder Zugang löst bei vorliegendem Verlangen den Zeitraum für die Reparatur aus"
    (p.ready f) (p.start f),
   found "purpose-restored-through-timely-qualifying-repair" [restorationSource] label
    "Die rechtlich eingeordnete Reparatur stellt den Verwendungszweck im angemessenen Zeitraum wieder her"
    (work (p.timelyRestoration f)) (p.work.selected.map (·.performed.atTime)),
   found "no-refusal-for-other-repair-alone" [earlierRepairSource] label
    "Der Hersteller darf die konkrete Reparatur nicht allein wegen der rechtlich bezeichneten früheren Fremdreparatur ablehnen"
    (p.refusal.guard "Diese konkret belegte Ablehnung" [earlierRepairSource] (·.prohibited f)),
   found "repair-free-or-reasonably-priced" [pricingSource] label
    "Genau diese Reparatur ist unentgeltlich oder erfolgt zu einem nach den Umständen angemessenen Entgelt"
    (work (fun w => .all [w.establishedWork f,w.charges.compliant])),
   found "quoted-repair-is-free-or-reasonably-priced" [pricingSource] label
    "Für die bezeichnete Reparatur wurden unentgeltliche oder angemessene Preisbedingungen mitgeteilt"
    (p.quoted.guard "Bestimmter Preishinweis zur Reparatur" [pricingSource]
      (fun q => .all [q.scope f,q.terms.compliant])) (p.quoted.selected.map (·.notice.atTime)),
   found "paid-repair-opens-acceptance-and-work-law-review" [acceptanceSource] label
    "Bei dieser entgeltlichen Reparatur ist die Abnahmepflicht nach dem entsprechend anwendbaren Werkrecht zu prüfen. §§ 640–642, 644 und 645 sind jeweils zugeordnet"
    paidWork,
   found "consumer-must-accept-the-paid-conforming-repair" [acceptanceSource] label
    "Für die bezeichnete entgeltlich reparierte Ware besteht die konkret festgestellte Abnahmepflicht nach § 640"
    (work fun w => .all [w.establishedWork f,w.charges.paidTerms,
      match p.acceptance with
      | some addressed => addressed.scope f w
      | none => question acceptanceSource "Abnahmepflicht oder Ausschluss nach dem entsprechend anwendbaren § 640"])]

inductive Remedy where
  | subsequentPerformance | selfHelp | reduction | damages | wastedExpenses
  deriving BEq, Repr

def Remedy.source : Remedy → String
  | .subsequentPerformance => cureSource
  | .selfHelp => selfHelpSource
  | .reduction => reductionSource
  | .damages => damagesSource
  | .wastedExpenses => expensesSource

def Remedy.id : Remedy → String
  | .subsequentPerformance => "subsequent-performance"
  | .selfHelp => "self-help-and-expenses"
  | .reduction => "reduce-the-price"
  | .damages => "damages-instead-of-performance"
  | .wastedExpenses => "wasted-expenses-instead-of-damages"

def Remedy.description : Remedy → String
  | .subsequentPerformance => "Nacherfüllung entsprechend § 635"
  | .selfHelp => "Selbstvornahme und Ersatz erforderlicher Aufwendungen entsprechend § 637"
  | .reduction => "Minderung des Reparaturentgelts entsprechend § 638"
  | .damages => "Schadensersatz statt der Reparaturleistung nach §§ 280 und 281"
  | .wastedExpenses => "Ersatz vergeblicher Aufwendungen nach § 284 anstelle des Schadensersatzes statt der Leistung"

inductive WaiverGround where
  | qualifyingRefusalUnder635 | failureOfCure | unreasonableCure
  deriving BEq, Repr

def WaiverGround.label : WaiverGround → String
  | .qualifyingRefusalUnder635 => "Der Verpflichtete verweigert diese Nacherfüllung entsprechend § 635 Abs. 3"
  | .failureOfCure => "Nacherfüllung zu genau dieser mangelhaften Reparatur ist fehlgeschlagen"
  | .unreasonableCure => "Genau diese Nacherfüllung ist dem Verbraucher unzumutbar"

structure WorkWaiver where
  ref : RepairRef
  work : String
  ground : WaiverGround
  assessed : Occurrence
  legallyQualifiesForCorresponding636 : Evidence := .unknown
  deriving Repr

def WorkWaiver.scope (w : WorkWaiver) (f : Facts) (completed : WorkEvidence) : Guard := .all [
  .check "Ergänzende Fristentbehrlichkeit gehört gerade zu dieser konkret erbrachten, mangelhaften Reparatur"
    (w.ref == f.ref && w.work == completed.id && completed.performed.atTime ≤ w.assessed.atTime),
  w.assessed.observed f.asOf "Gesetzlicher Fristausnahmegrund ist eingetreten" [extendedNoDeadlineSource],
  fact extendedNoDeadlineSource w.ground.label w.legallyQualifiesForCorresponding636]

structure WorkLawFindings where
  ref : RepairRef
  work : String
  asOf : Tick
  cure635 : Evidence := .unknown
  selfHelp637 : Evidence := .unknown
  reduction638 : Evidence := .unknown
  deriving Repr

def WorkLawFindings.condition (e : WorkLawFindings) (f : Facts) (w : WorkEvidence) (r : Remedy) : Guard := .all [
  .check "Die werkrechtliche Folge gehört zu genau dieser Arbeit und derselben Bewertung"
    (e.ref == f.ref && e.work == w.id && e.asOf == f.asOf),
  match r with
  | .subsequentPerformance => fact r.source "Entsprechende konkrete Voraussetzungen und Grenzen des § 635 sind festgestellt" e.cure635
  | .selfHelp => fact r.source "Entsprechende Voraussetzungen der Selbstvornahme und des erforderlichen Aufwands nach § 637 sind festgestellt"
      e.selfHelp637
  | .reduction => fact r.source "Entsprechende Voraussetzungen der Minderung nach § 638 sind festgestellt" e.reduction638
  | _ => .bottom]

structure CompensationEvidence where
  ref : RepairRef
  work : String
  assessment : PerformanceBreach.Facts
  remedyConcernsExactlyThisRepairWork : Evidence := .unknown
  deriving Repr

def CompensationEvidence.scope (c : CompensationEvidence) (f : Facts) (w : WorkEvidence) : Guard := .all [
  .check "Die Leistungspflicht-, Schadens- oder Aufwendungsakte ist an die erwiesene Reparatur und ihre Parteien gebunden"
    (c.ref == f.ref && c.work == w.id && c.assessment.obligation == w.id &&
      c.assessment.asOf == f.asOf && c.assessment.creditor == f.matter.sale.buyer &&
      c.assessment.debtor == f.manufacturer.id && c.assessment.aroseAt ≤ w.performed.atTime),
  (match c.assessment.breachAt with
   | some t => .check "Pflichtverletzung wegen nicht wiederhergestellter Ware ist frühestens bei erbrachter Reparatur eingetreten"
       (w.performed.atTime ≤ t)
   | none => question damagesSource "Zeitpunkt dieser der ausgeführten Reparatur zugeordneten Pflichtverletzung"),
  fact damagesSource "Die Schadens- oder Aufwendungsakte betrifft die ausgeführte Reparatur im geprüften Umfang"
    c.remedyConcernsExactlyThisRepairWork]

structure RemedyReview where
  workLaw : Option WorkLawFindings := none
  compensation : Option CompensationEvidence := none
  waiver : Record WorkWaiver := {}
  specialRule : List (Remedy × Evidence) := []
  deriving Repr

def RemedyReview.noOverride (r : RemedyReview) (remedy : Remedy) : Guard :=
  match (r.specialRule.filter (fun row => row.1 == remedy)).map (·.2) with
  | [e] => .deny (fact remedy.source "Eine andere Vorschrift verdrängt diesen Rechtsbehelf für die bezeichnete Reparatur" e)
  | [] => question remedy.source "Mögliche besondere Abweichung für gerade diesen Rechtsbehelf"
  | _ => fact remedy.source "Mehrere konkurrierende Belege zu einer abweichenden Spezialregel" .disputed

def WorkEvidence.paidAndDefectiveWork (work : WorkEvidence) (f : Facts) : Guard := .all [
  work.establishedWork f, work.charges.paidTerms,
  .deny (fact restorationSource "Nach der erbrachten Arbeit erfüllt die Ware ihren vorgesehenen Verwendungszweck"
    work.restoredIntendedUse)]

def RemedyReview.additionalWaiver (r : RemedyReview) (f : Facts) (w : WorkEvidence) : Guard :=
  r.waiver.guard "Ergänzende Entbehrlichkeit der Frist nach dem entsprechend anwendbaren § 636" [extendedNoDeadlineSource]
    (·.scope f w)

def RemedyReview.compensationEligibility (r : RemedyReview) (f : Facts) (w : WorkEvidence)
    (basis : CompensationEvidence) : Guard :=
  let p := basis.assessment
  .all [basis.scope f w,
    .any [p.lieuEligibility .cure p.extent f.asOf,
      .all [r.additionalWaiver f w,p.responsibleBreach f.asOf,p.due.byTime f.asOf,
        p.performance.nonconforming f.asOf,p.performance.permitsExtent p.extent f.asOf]]]

def RemedyReview.conditions (r : RemedyReview) (f : Facts) (w : WorkEvidence) (target : Remedy) : Guard :=
  match target with
  | .damages | .wastedExpenses =>
    match r.compensation with
    | none => question target.source "Zugeordnete Prüfung des Schadensersatzes statt der Reparaturleistung"
    | some basis =>
      let p := basis.assessment
      let eligibility := r.compensationEligibility f w basis
      if target == .damages then
        .all [eligibility,p.causalLoss f.asOf,p.loss.category .inLieu "statt der bezeichneten Reparaturleistung" damagesSource]
      else
        .all [eligibility,
          match p.expense with
          | none => question expensesSource "Konkrete, vergebliche Vertrauensaufwendung"
          | some expense => .all [expense.reliance,expense.purpose]]
  | _ => match r.workLaw with
    | some workLaw => workLaw.condition f w target
    | none => question target.source "Entsprechende werkrechtliche Voraussetzungen der konkreten Folge"

def RemedyReview.rules (r : RemedyReview) (p : Procedure) (f : Facts) : List (Branch String) :=
  let label := f.matter.subject ++ ", Reparatur " ++ f.repair
  let basedOnWork (g : WorkEvidence → Guard) := p.work.guard
    "Festgestellte entgeltliche Reparaturleistung, nach der die Ware den vorgesehenen Verwendungszweck nicht erfüllt"
    [restorationSource] (fun w => .all [w.paidAndDefectiveWork f,g w])
  let routes : List Remedy := [.subsequentPerformance,.selfHelp,.reduction,.damages,.wastedExpenses]
  let effects := routes.map fun effect =>
    found ("remedy-" ++ effect.id) [effect.source] label
      ("Für die konkret entgeltlich reparierte Ware ist der bezeichnete Rechtsbehelf gestützt. " ++ effect.description)
      (basedOnWork (fun w => .all [r.noOverride effect,r.conditions f w effect]))
  let exception := found "additional-deadline-waiver-for-damages-or-expenses" [extendedNoDeadlineSource] label
    "Bei Schadens- oder Aufwendungsersatz nach § 479b Abs. 4 Satz 1 Nr. 4 ist für diese konkrete mangelhafte Reparatur die Frist nach entsprechend § 636 entbehrlich"
    (basedOnWork (r.additionalWaiver f))
  effects ++ [exception]

namespace Examples

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private def buyer := "Rana"
private def seller := "Elektromarkt F"
private def producer := "Herstellerin M"
private def now : Tick := 90
private def occurrence (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
private def dated (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal)
    (label : String) : DatedOccurrence :=
  let day := Std.Time.PlainDate.ofYearMonthDayClip y m d
  let calendar : AvoidanceGrounds.Moment := ⟨day,0⟩
  ⟨occurrence label (calendar.tick?.getD 0),calendar,.yes⟩
private def legalReviewAt := (dated 2026 12 1 "Bewertungsdatum").occurrence.atTime
private def preEnactment := dated 2026 7 22 "Vor Inkrafttreten am Tag der Verkündung"
private def firstEnactment := dated 2026 7 23 "Erster Tag nach Verkündung des Reparaturgesetzes"
private def preAmendment := dated 2026 10 27 "Vor Inkrafttreten der Übergangsänderung am Tag der Verkündung"
private def currentAmendment := dated 2026 10 28 "Erster Tag nach Verkündung der Änderung der Übergangsvorschrift"
private def uncertainAmendment := { currentAmendment with assignmentLegallyDetermined := .unknown }
private def certain (data : α) : Record α := ⟨some data,.yes⟩
private def closed : Record α := ⟨none,.yes⟩
private def times : ProofTimes := ⟨10,now,.yes⟩
private def good : Matter := ⟨⟨"Kaufgeschäft K",seller,buyer,"Gerät G",occurrence "Kauf" 10,now,.yes,.no⟩,
  .given .yes,"Steuerung schaltet nicht ein",.yes,.yes,none⟩
private def annex : AnnexMembership := ⟨good.goods,"Waschgerät D, Fallzuordnung zu Anhang II",
  "Für diese Ware im Fall vorausgesetzter Anhang II der Richtlinie (EU) 2024/1799",times,.yes⟩
private def expiredPurchaseRights : PurchaseRights := ⟨good.issue,times,.no,.no,.no,.no,.no⟩
private def scope : ScopeFacts := ⟨good,annex,expiredPurchaseRights⟩
private def operationAt (event : DatedOccurrence) : ScopeFacts :=
  let purchase := dated 2026 6 15 "Zeitlich belegter Verbraucherkauf"
  let t := event.occurrence.atTime
  let recorded : ProofTimes := ⟨purchase.occurrence.atTime,t,.yes⟩
  { scope with
    matter := { good with
      sale := { good.sale with conclusion := purchase.occurrence, asOf := t }
      reviewedRegimeEvent := some event }
    membership := { annex with whenRelevant := recorded }
    purchaseRights := { expiredPurchaseRights with whenRelevant := recorded } }
private def repair := "Wiederherstellung der Steuerung R"
private def ref : RepairRef := ⟨good.issue,repair,producer⟩
private def maker : Maker := ⟨producer,good.goods,.yes⟩
private def legalReparability : ReparabilityObligation :=
  ⟨ref,"Für Gerät G im Fall festgestellter einschlägiger EU-Rechtsakt",
    "Reparierbarkeit genau der betroffenen und gesetzlich erfassten Steuerung",times,.yes⟩
private def possible : Impediments := ⟨ref,times,.no,.no⟩
private def userRequest : RepairRequest := ⟨ref,occurrence "Verlangen R durch Rana" 25,buyer,producer,.yes⟩
private def f : Facts := ⟨scope,maker,repair,legalReparability,possible,certain userRequest⟩
private def openAnnex := { f with scopeFacts := { scope with membership := { annex with listedInApplicableAnnexII := .unknown } } }
private def unlisted := { f with scopeFacts := { scope with membership := { annex with listedInApplicableAnnexII := .no } } }
private def commercial := { f with scopeFacts := { scope with matter := { good with buyerRole := .given .no } } }
private def currentCure := { f with scopeFacts := { scope with purchaseRights := { expiredPurchaseRights with cure := .yes } } }
private def purchaseRightOpen := { f with scopeFacts := { scope with purchaseRights := { expiredPurchaseRights with damages := .unknown } } }
private def prejudiceFromOtherIssue := { f with scopeFacts := { scope with purchaseRights := { expiredPurchaseRights with
  issue := { good.issue with failure := "Irrelevantes Fremdproblem" } } } }
private def termsExpired := { f with reparable := { legalReparability with requiredWithin := ⟨10,89,.yes⟩ } }
private def partsMissingFromRule := { f with reparable := { legalReparability with operativeRepairRequirementCoversThisExtent := .no } }
private def actualImpossibility := { f with impediments := { possible with physicallyImpossible := .yes } }
private def legalImpossibility := { f with impediments := { possible with legallyImpossible := .yes } }
private def openImpossibility := { f with impediments := { possible with physicallyImpossible := .unknown } }
private def contractedLater := { f with scopeFacts := { scope with matter := { good with datedRegime := .unknown } } }
private def noRequest := { f with request := closed }
private def wrongRequest := { f with request := certain { userRequest with addressedTo := "Reparaturportal ohne Zuständigkeit" } }
private def openRequest := { f with request := {} }

private def accessed : RepairAccess := ⟨ref,"Technischer Zugang A",.access,occurrence "Reparaturzugang hergestellt" 30,.yes,.yes⟩
private def possession : RepairAccess := { accessed with
  id := "Vorheriger Besitz B"
  basis := .possession
  event := occurrence "Stück bereits physisch im Besitz der Werkstatt" 20 }
private def properPeriod : ReasonableTime := ⟨ref,userRequest.demand.name,accessed.id,30,51,.yes⟩
private def paid := RepairCharge.paid 8200 "EUR-Cent" .yes .yes
private def defectiveWork : WorkEvidence :=
  ⟨ref,"Ausgeführte Steuerungsreparatur W",occurrence "Gerät nach Reparatur bei Rana" 51,.yes,.yes,.no,paid⟩
private def functioningWork := { defectiveWork with restoredIntendedUse := .yes }
private def r : Procedure := ⟨certain accessed,some properPeriod,certain functioningWork,closed,closed,
  some ⟨ref,functioningWork.id,now,.yes⟩,none⟩
private def notAccess : Procedure := { r with access := closed }
private def accessOpen : Procedure := { r with access := {} }
private def continuousPossession : RetainedAccess :=
  ⟨ref,possession.id,userRequest.demand.name,userRequest.demand.atTime,.yes⟩
private def earlyAccessPossession : Procedure := { r with
  access := certain possession
  clock := some { properPeriod with access := possession.id, startsAt := 25 }
  continuedAccess := some continuousPossession }
private def possessionEnded := { earlyAccessPossession with
  continuedAccess := some { continuousPossession with remainsAvailableAtDemand := .no } }
private def possessionContinuedOpen := { earlyAccessPossession with continuedAccess := none }
private def differentDemand := { earlyAccessPossession with continuedAccess := some { continuousPossession with
  demand := "Anderes späteres Verlangen" } }
private def periodForWrongEvent : Procedure := { r with clock := some { properPeriod with access := "Späterer anderer Zugang" } }
private def workTooLate : Procedure := { r with work := certain { functioningWork with
  performed := occurrence "Reparatur verspätet ausgeführt" 52 } }
private def euDefinitionOpen : Procedure := { r with work := certain { functioningWork with meetsEuRepairDefinition := .unknown } }
private def overcharged : Procedure := { r with work := certain { functioningWork with charges := .paid 18000 "EUR-Cent" .yes .no } }
private def priceUnknown : Procedure := { r with work := certain { functioningWork with charges := .paid 8200 "EUR-Cent" .yes .unknown } }
private def freeWork : Procedure := { r with work := certain { functioningWork with charges := .free .yes } }
private def paidRepairDefective : Procedure := { r with work := certain defectiveWork, acceptance := none }
private def freeWorkDefective : Procedure := { paidRepairDefective with work := certain { defectiveWork with charges := .free .yes } }
private def disclaimedFreeWorkDefective : Procedure := { paidRepairDefective with work := certain { defectiveWork with charges := .free .no } }
private def unresolvedWork : Procedure := { paidRepairDefective with work := certain { defectiveWork with restoredIntendedUse := .unknown } }
private def uncheckedFeeOffer : Procedure := { r with work := {}, quoted := certain ⟨ref,occurrence "Kostenangebot" 29,buyer,paid,.yes⟩ }
private def refusalOnly : Refusal := ⟨ref,occurrence "Ablehnung wegen Fremdreparatur" 32,"Vorherige Werkstattreparatur",.yes⟩
private def refusalAlsoDistinct : Procedure := { r with refusal := certain { refusalOnly with
  exclusivelyBecauseThirdPartyPreviouslyRepaired := .no } }
private def refusalOnlyPriorWork : Procedure := { r with refusal := certain refusalOnly }

private def definiteWorkLaw : WorkLawFindings := ⟨ref,defectiveWork.id,now,.yes,.yes,.yes⟩
private def expiry : PerformanceBreach.CurePeriod :=
  ⟨occurrence "Nachfrist für Steuerung" 55,.yes,.yes,⟨some 65,.yes⟩,.yes⟩
private def claims : PerformanceBreach.Facts := {
  asOf := now, obligation := defectiveWork.id, creditor := buyer, debtor := producer, aroseAt := 25,
  textApplicable := .yes, ordinaryRegime := .yes, obligationExists := .yes, dutyExists := .yes,
  breach := .yes, breachAt := some 51, attributableBreach := .yes,
  due := ⟨some 51,.yes,.yes⟩, performance := ⟨51,.defective,.unknown,.no,.yes,.yes⟩,
  loss := ⟨.inLieu,some 60,.yes,.yes,.unknown,some 9800,.yes⟩,
  expense := some ⟨"Nutzlose Anschlusskosten",.yes,.yes,.yes,.yes⟩,
  cure := ⟨certain expiry,closed,.no,closed,closed⟩ }
private def comp : CompensationEvidence := ⟨ref,defectiveWork.id,claims,.yes⟩
private def special : List (Remedy × Evidence) := [
  (.subsequentPerformance,.no),(.selfHelp,.no),(.reduction,.no),(.damages,.no),(.wastedExpenses,.no)]
private def reviewed : RemedyReview := ⟨some definiteWorkLaw,some comp,closed,special⟩
private def noLoss := { reviewed with compensation := some { comp with assessment := { claims with loss := { claims.loss with harm := .no } } } }
private def earlyBreach := { reviewed with compensation := some { comp with assessment := { claims with breachAt := some 45 } } }
private def wrongWork := { reviewed with workLaw := some { definiteWorkLaw with work := "Andere Reparatur" } }
private def openCure := { reviewed with workLaw := some { definiteWorkLaw with cure635 := .unknown } }
private def overriding := { reviewed with specialRule := (.reduction,.yes) :: (special.filter (·.1 != .reduction)) }
private def withoutPrimaryPeriod := { comp with assessment := { claims with cure := ⟨closed,closed,.no,closed,closed⟩ } }
private def phase (ground : WaiverGround) : WorkWaiver :=
  ⟨ref,defectiveWork.id,ground,occurrence "Rechtlich zugeordnete Entbehrlichkeit" 56,.yes⟩
private def waiver (ground : WaiverGround) := { reviewed with compensation := some withoutPrimaryPeriod, waiver := certain (phase ground) }
private def noWaiver := { reviewed with compensation := some withoutPrimaryPeriod }
private def wrongWaiver := { noWaiver with waiver := certain { phase .failureOfCure with work := "Fremder Auftrag" } }
private def earlyWaiver := { noWaiver with waiver := certain { phase .failureOfCure with
  assessed := occurrence "Vor tatsächlichem Reparaturerfolg" 50 } }

private def observation (b : Guard) : Evidence :=
  if b.established then .yes else if b.established false then .no else if b.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def outcome (rules : List (Branch String)) (id : String) (status : Evidence) : Bool :=
  ((rules.find? (·.id == "consumer-repair-" ++ id)).map (fun b => observation b.guard)) == some status

theorem scope_checks_product_consumer_and_the_same_civil_right_independently :
    (f.scopeFacts.applies now).established = true ∧
    (unlisted.scopeFacts.applies now).established false = true ∧
    observation (openAnnex.scopeFacts.applies now) = .unknown ∧
    (commercial.scopeFacts.applies now).established false = true ∧
    (currentCure.scopeFacts.applies now).established false = true ∧
    observation (purchaseRightOpen.scopeFacts.applies now) = .unknown ∧
    (prejudiceFromOtherIssue.scopeFacts.applies now).established false = true ∧
    observation (contractedLater.scopeFacts.applies now) = .unknown := by decide

theorem first_enactment_and_later_transition_amendment_have_distinct_dates :
    (currentRegimeAt preEnactment legalReviewAt).established false = true ∧
    observation (currentRegimeAt firstEnactment legalReviewAt) = .unknown ∧
    observation (currentRegimeAt preAmendment legalReviewAt) = .unknown ∧
    (currentRegimeAt currentAmendment legalReviewAt).established = true ∧
    observation (currentRegimeAt uncertainAmendment legalReviewAt) = .unknown := by decide

theorem applicable_regime_is_checked_in_the_operational_scope :
    ((operationAt preEnactment).applies preEnactment.occurrence.atTime).established false = true ∧
    observation ((operationAt firstEnactment).applies firstEnactment.occurrence.atTime) = .unknown ∧
    ((operationAt currentAmendment).applies currentAmendment.occurrence.atTime).established = true := by decide

theorem legal_period_and_each_kind_of_impossibility_limit_the_repair_claim :
    f.obligationOnRequest.established = true ∧
    (termsExpired.obligationAt now).established false = true ∧
    (partsMissingFromRule.obligationAt now).established false = true ∧
    actualImpossibility.obligationOnRequest.established false = true ∧
    legalImpossibility.obligationOnRequest.established false = true ∧
    observation openImpossibility.obligationOnRequest = .unknown := by decide

theorem separate_demand_and_manufacturer_knowledge_control_the_access_clock :
    (f.obligationOnRequest.established && notAccess.start f == none && accessOpen.start f == none &&
      noRequest.obligationOnRequest.established false && wrongRequest.obligationOnRequest.established false &&
      observation openRequest.obligationOnRequest == .unknown &&
      r.start f == some 30 && earlyAccessPossession.start f == some 25 &&
      (possessionEnded.ready f).established false && possessionEnded.start f == none &&
      observation (possessionContinuedOpen.ready f) == .unknown &&
      observation (differentDemand.ready f) == .unknown) = true := by decide

theorem completion_in_time_requires_intended_use_eu_scope_and_the_same_calendar :
    (outcome (r.rules f) "purpose-restored-through-timely-qualifying-repair" .yes &&
      outcome (earlyAccessPossession.rules f) "purpose-restored-through-timely-qualifying-repair" .yes &&
      outcome (periodForWrongEvent.rules f) "purpose-restored-through-timely-qualifying-repair" .no &&
      outcome (workTooLate.rules f) "purpose-restored-through-timely-qualifying-repair" .no &&
      outcome (euDefinitionOpen.rules f) "purpose-restored-through-timely-qualifying-repair" .unknown &&
      outcome (paidRepairDefective.rules f) "purpose-restored-through-timely-qualifying-repair" .no) = true := by decide

theorem other_repair_alone_does_not_justify_refusal_for_eligible_repair :
    (outcome (refusalOnlyPriorWork.rules f) "no-refusal-for-other-repair-alone" .yes &&
      outcome (refusalAlsoDistinct.rules f) "no-refusal-for-other-repair-alone" .no &&
      outcome (refusalOnlyPriorWork.rules actualImpossibility) "no-refusal-for-other-repair-alone" .no) = true := by decide

theorem price_and_acceptance_require_their_own_identified_facts :
    (outcome (r.rules f) "repair-free-or-reasonably-priced" .yes &&
      outcome (uncheckedFeeOffer.rules f) "quoted-repair-is-free-or-reasonably-priced" .yes &&
      outcome (freeWork.rules f) "repair-free-or-reasonably-priced" .yes &&
      outcome (overcharged.rules f) "repair-free-or-reasonably-priced" .no &&
      outcome (priceUnknown.rules f) "repair-free-or-reasonably-priced" .unknown &&
      outcome (r.rules f) "consumer-must-accept-the-paid-conforming-repair" .yes &&
      outcome (freeWork.rules f) "consumer-must-accept-the-paid-conforming-repair" .no &&
      outcome (paidRepairDefective.rules f) "consumer-must-accept-the-paid-conforming-repair" .unknown) = true := by decide

theorem repairs_can_be_eligible_without_a_customer_demand_but_not_due :
    (noRequest.obligationAt now).established = true ∧
    noRequest.obligationOnRequest.established false = true := by decide

theorem each_assessed_work_remedy_uses_an_actual_unrestored_paid_repair :
    (outcome (reviewed.rules paidRepairDefective f) "remedy-subsequent-performance" .yes &&
      outcome (reviewed.rules paidRepairDefective f) "remedy-self-help-and-expenses" .yes &&
      outcome (reviewed.rules paidRepairDefective f) "remedy-reduce-the-price" .yes &&
      outcome (reviewed.rules r f) "remedy-subsequent-performance" .no &&
      outcome (reviewed.rules freeWorkDefective f) "remedy-subsequent-performance" .no &&
      outcome (reviewed.rules disclaimedFreeWorkDefective f) "remedy-subsequent-performance" .unknown &&
      outcome (reviewed.rules unresolvedWork f) "remedy-subsequent-performance" .unknown &&
      outcome (wrongWork.rules paidRepairDefective f) "remedy-subsequent-performance" .no &&
      outcome (openCure.rules paidRepairDefective f) "remedy-subsequent-performance" .unknown &&
      outcome (overriding.rules paidRepairDefective f) "remedy-reduce-the-price" .no) = true := by decide

theorem wages_damage_and_reliance_expense_are_distinct_remedy_elements :
    (outcome (reviewed.rules paidRepairDefective f) "remedy-damages-instead-of-performance" .yes &&
      outcome (reviewed.rules paidRepairDefective f) "remedy-wasted-expenses-instead-of-damages" .yes &&
      outcome (noLoss.rules paidRepairDefective f) "remedy-damages-instead-of-performance" .no &&
      outcome (noLoss.rules paidRepairDefective f) "remedy-wasted-expenses-instead-of-damages" .yes &&
      outcome (earlyBreach.rules paidRepairDefective f) "remedy-damages-instead-of-performance" .no) = true := by decide

theorem corresponding_section636_adds_three_specific_waivers :
    (outcome (noWaiver.rules paidRepairDefective f) "remedy-damages-instead-of-performance" .no &&
      outcome (noWaiver.rules paidRepairDefective f) "remedy-self-help-and-expenses" .yes &&
      outcome ((waiver .qualifyingRefusalUnder635).rules paidRepairDefective f) "remedy-damages-instead-of-performance" .yes &&
      outcome ((waiver .failureOfCure).rules paidRepairDefective f) "remedy-wasted-expenses-instead-of-damages" .yes &&
      outcome ((waiver .unreasonableCure).rules paidRepairDefective f) "additional-deadline-waiver-for-damages-or-expenses" .yes &&
      outcome (wrongWaiver.rules paidRepairDefective f) "additional-deadline-waiver-for-damages-or-expenses" .no &&
      outcome (earlyWaiver.rules paidRepairDefective f) "additional-deadline-waiver-for-damages-or-expenses" .no) = true := by decide

theorem no_purchase_remedy_baseline_cannot_hold_with_a_supported_section437_remedy (s : ScopeFacts) (t : Tick) :
    (s.purchaseRights.absent s.matter t).established = true → s.purchaseRights.anyRight.established false = true := by
  intro absent
  unfold PurchaseRights.absent Guard.established at absent
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp absent).2).2).2

private def demo (id description : String) (f : Facts) (procedure : Procedure := {}) (remedy : RemedyReview := {}) : PackageCase :=
  { id := "REPARATUR-" ++ id, description, asOf := some f.asOf,
    findings := f.scopeFacts.rules ++ f.baseRules ++ procedure.rules f ++ remedy.rules procedure f,
    issues := ["EU-Zuordnung, Übergang und Angemessenheit sind fallbezogene Belege. Prüfung der konkret bezeichneten Ware, Reparatur und Rechtsfolge."] }

private def calendarCase (id description : String) (d : DatedOccurrence) : PackageCase :=
  { id := "REPARATUR-" ++ id, description, asOf := some legalReviewAt,
    findings := [found "current-consolidated-regime-at-legal-event" [listedSource] d.occurrence.name
       "Zeitliche Grundlage für die Prüfung nach der im Pin ausgewiesenen Fassung ist belegt"
       (currentRegimeAt d legalReviewAt) (some d.occurrence.atTime)] }

def cases : List PackageCase := [
  calendarCase "VOR-DEM-ERSTEN-INKRAFTTRETEN" "Kalendertag der Verkündung des Reparaturgesetzes. Inkrafttreten folgt nach Art. 4 Abs. 1 am Folgetag." preEnactment,
  calendarCase "ERSTES-INKRAFTTRETEN-HISTORISCHE-FASSUNG" "Das Reparaturgesetz ist in Kraft. Für die damalige Reichweite der ersten Übergangsfassung bedarf es einer gesonderten historischen Prüfung." firstEnactment,
  calendarCase "TAG-VOR-UEBERGANGSAENDERUNG" "Der aktuelle § 72 Satz 1 ist am Tag der Verkündung seiner Änderung noch nicht in Kraft." preAmendment,
  calendarCase "AKTUELLER-UEBERGANG-ERSTER-TAG" "Die Änderung des Art. 229 § 72 Satz 1 tritt nach Art. 17 Abs. 2 am 28. Oktober 2026 in Kraft." currentAmendment,
  calendarCase "KALENDERZUORDNUNG-OFFEN" "Ob das bezeichnete Ereignis tatsächlich auf den behaupteten Kalendertag fällt, bleibt offen." uncertainAmendment,
  { id := "REPARATUR-NORMAUFNAHME-OPERATIV-VOR-INKRAFTTRETEN",
    description := "Der maßgebliche Vorgang ist vor Inkrafttreten datiert. Ein pauschaler positiver Geltungsbefund trägt den operativen Anwendungsbereich hier nicht.",
    asOf := some preEnactment.occurrence.atTime, findings := (operationAt preEnactment).rules },
  { id := "REPARATUR-NORMAUFNAHME-OPERATIV-HISTORISCHE-FASSUNG",
    description := "Der operative Rechtsfall ist auf die historische Zwischenfassung datiert. Welche damaligen Voraussetzungen gelten, bleibt gesondert offen.",
    asOf := some firstEnactment.occurrence.atTime, findings := (operationAt firstEnactment).rules },
  demo "GELTUNGSGATE-OFFEN" "Zeitliche Anwendbarkeit der aktuellen Reparaturvorschriften ist noch nicht ermittelt." contractedLater,
  demo "GRUPPE-GELISTET" "Konkrete Verbraucherware ist im betreffenden Anhang II einer erfassten Produktgruppe zugeordnet." f,
  demo "GRUPPE-NICHT-GELISTET" "Die Produktgruppe ist nach dem einschlägigen Anhang nicht genannt." unlisted,
  demo "GRUPPE-OFFEN" "Produktgruppenstatus bei identifizierter Ware bleibt offen." openAnnex,
  demo "KEIN-VERBRAUCHER" "Der Käufer handelte nach dem Fallbefund in seiner gewerblichen Tätigkeit." commercial,
  demo "KAUFMANGELRECHT-BESTEHT" "§ 437-Nacherfüllung steht für diesen Reparaturanlass weiter zu." currentCure,
  demo "KAUFMANGELRECHTE-OFFEN" "Vier Kaufrechtsbehelfe ausgeschlossen, möglicher Schadensersatz weiter offen." purchaseRightOpen,
  demo "KAUFRECHT-FREMDER-MANGEL" "Vorgelegte Prüfung bezieht sich auf einen anderen Reparaturanlass desselben Geräts." prejudiceFromOtherIssue,
  demo "REPARIERBARKEITSZEITRAUM-ABGELAUFEN" "Der verbindlich festgestellte Zeitraum für diese Reparatur endete vor dem Bewertungszeitpunkt." termsExpired,
  demo "REPARIERBARKEIT-ANDERER-UMFANG" "Der gesetzliche Umfang deckt das konkret betroffene Teil nach dem einschlägigen Rechtsakt nicht." partsMissingFromRule,
  demo "UNMOEGLICH-TATSAECHLICH" "Die Reparatur ist aufgrund des konkret festgestellten Gerätezustands tatsächlich unmöglich." actualImpossibility,
  demo "UNMOEGLICH-RECHTLICH" "Die konkrete Reparatur ist rechtlich unmöglich." legalImpossibility,
  demo "UNMOEGLICHKEIT-OFFEN" "Tatsächliche Machbarkeit bleibt offen. Rechtliche Unmöglichkeit ist ausdrücklich ausgeschlossen." openImpossibility,
  demo "VERLANGEN-FEHLT" "Vollständige Akte belegt, dass kein konkretes Reparaturverlangen gestellt wurde." noRequest,
  demo "VERLANGEN-FALSCHER-ADRESSAT" "Verlangen ging nur bei einem für diese Tätigkeit nicht zuständigen Portal ein." wrongRequest,
  demo "VERLANGEN-OFFEN" "Ein konkret zugeordnetes Reparaturverlangen ist weder belegt noch ausgeschlossen." openRequest,
  demo "ZUGANG-UND-RECHTZEITIGE-REPARATUR" "Verlangen t25, Zugang zur Ware t30, angemessener Zeitraum bis t51, erfolgreich geleistet an t51." f r,
  demo "NICHT-VERFUEGBAR" "Der Hersteller wurde wirksam in Anspruch genommen, besitzt die Ware aber noch nicht und hat belegbar keinen Zugang." f notAccess,
  demo "VERFUEGBARKEIT-OFFEN" "Ob Besitz oder Zugang schon eingetreten ist, bleibt offen." f accessOpen,
  demo "BESITZ-VOR-VERLANGEN" "Die Werkstatt hat die Ware schon t20. Erst das konkrete Verlangen t25 setzt den für den Fall bestimmten Zeitlauf in Gang." f earlyAccessPossession,
  demo "BESITZ-VOR-VERLANGEN-SCHON-BEENDET" "Früherer Besitz an t20 ist belegt, die Ware war an t25 beim Verlangen bereits zurückgegeben." f possessionEnded,
  demo "BESITZ-VOR-VERLANGEN-FORTDAUER-OFFEN" "Der frühere Besitz ist belegt. Fortdauer beim tatsächlichen Verlangen bleibt offen." f possessionContinuedOpen,
  demo "BESITZFORTDAUER-FREMDES-VERLANGEN" "Der Fortdauerbeleg betrifft ein anderes Verlangen als der zum Start beurteilte Vorgang." f differentDemand,
  demo "FREMDE-REPARATURFRIST" "Die bestimmte angemessene Dauer betrifft ein anderes Zeitereignis, obwohl der Besitz oder Zugang hier festgestellt ist." f periodForWrongEvent,
  demo "ZU-SPAETE-REPARATUR" "Erst an t52 und damit jenseits der konkret bestimmten Zeitgrenze wird ordnungsgemäß repariert." f workTooLate,
  demo "EU-DEFINITION-OFFEN" "Werkstattarbeit und Gebrauchstauglichkeit sind belegt. Ihre Qualifikation nach der konkret verwiesenen Definition ist offen." f euDefinitionOpen,
  demo "FRUEHERE-FREMDREPARATUR-ALLEIN" "Einziger Ablehnungsgrund ist die vorausgegangene Fremdreparatur." f refusalOnlyPriorWork,
  demo "WEITERE-ABLEHNUNGSGRUENDE" "Die vorgelegte Begründung lautet ausdrücklich nicht ausschließlich auf eine frühere Fremdreparatur." f refusalAlsoDistinct,
  demo "PREISANBOT-VOR-AUSFUEHRUNG" "Die konkreten, nach Fallbefund angemessenen Preisbedingungen sind vor Ausführung mitgeteilt." f uncheckedFeeOffer,
  demo "ENTGELT-ANGEMESSEN" "Die Reparatur erfolgt gegen angemessenes Entgelt; die entsprechend geprüfte Abnahmepflicht ist für diese Leistung festgestellt." f r,
  demo "REPARATUR-UNENTGELTLICH" "Unentgeltliche, erfolgreiche Reparatur. Die Abnahmeroute nach § 479b Absatz 3 Satz 2 trägt hierfür nicht." f freeWork,
  demo "ENTGELT-UNANGEMESSEN" "Das konkrete Entgelt ist nach ausdrücklichem qualifiziertem Befund unangemessen." f overcharged,
  demo "ENTGELT-ANGEMESSENHEIT-OFFEN" "Entgelt für die konkrete Reparatur ist vereinbart, seine Angemessenheit bleibt offen." f priceUnknown,
  demo "ENTGELTLICH-VERWENDUNGSZWECK-NICHT-WIEDERHERGESTELLT" "Erbrachte entgeltliche Arbeit stellt den vorgesehenen Verwendungszweck nicht her. Die fünf gesetzlich verknüpften Rechtsbehelfe werden mit eigenen Voraussetzungen geprüft." f paidRepairDefective reviewed,
  demo "UNENTGELTLICH-MANGELHAFT" "Nach unentgeltlicher Arbeit bleibt die Ware funktionslos. Der besondere Absatz-4-Pfad setzt eine entgeltliche Reparatur voraus." f freeWorkDefective reviewed,
  demo "UNENTGELTLICHKEIT-WIDERLEGT-ENTGELT-UNBELEGT" "Unentgeltlichkeit ist widerlegt. Ein verbindliches Entgelt der Reparatur ist nicht belegt." f disclaimedFreeWorkDefective reviewed,
  demo "ARBEITSERGEBNIS-OFFEN" "Arbeitsleistung steht fest, die spätere vorgesehene Nutzbarkeit der Ware ist offen." f unresolvedWork reviewed,
  demo "FREMDE-WERKRECHTSPRUEFUNG" "Vorliegender §635-/§637-/§638-Befund bezeichnet eine andere Reparatur." f paidRepairDefective wrongWork,
  demo "NACHERFUELLUNGSVORAUSSETZUNG-OFFEN" "Beleg zu einer konkreten Voraussetzung aus § 635 fehlt." f paidRepairDefective openCure,
  demo "SONDERREGEL-VERDRAENGT-MINDERUNG" "Für genau die Minderung ist eine abweichend maßgebliche Spezialregel gegeben." f paidRepairDefective overriding,
  demo "AUFWENDUNG-OHNE-TATSAECHLICHEN-SCHADEN" "Tatsächlicher Schaden ist widerlegt; Aufwendungen und Alternativvoraussetzungen liegen für die gesonderte Rechtsfolge vor." f paidRepairDefective noLoss,
  demo "PFLICHTVERLETZUNG-VOR-ARBEITSERGEBNIS" "Der übernommene Schadensbefund liegt vor der konkreten erbrachten Reparatur und trägt keinen Schadensersatz aus diesem Vorgang." f paidRepairDefective earlyBreach,
  demo "KEINE-NACHFRIST-UND-KEINE-AUSNAHME" "Keine Fristsetzung und keine in dieser Akte belegte einschlägige Fristausnahme für Schadensersatz statt der Leistung." f paidRepairDefective noWaiver,
  demo "636-VERWEIGERUNG-NACH-635" "Die geprüfte Nacherfüllung wird entsprechend § 635 Absatz 3 im konkreten Fall verweigert." f paidRepairDefective (waiver .qualifyingRefusalUnder635),
  demo "636-FEHLGESCHLAGENE-NACHERFUELLUNG" "Der beim konkret bezeichneten Auftrag rechtlich maßgebliche Nacherfüllungsversuch ist fehlgeschlagen." f paidRepairDefective (waiver .failureOfCure),
  demo "636-UNZUMUTBARE-NACHERFUELLUNG" "Die entsprechende Nacherfüllung ist für den Verbraucher im Fall unzumutbar." f paidRepairDefective (waiver .unreasonableCure),
  demo "636-FREMDER-AUFTRAG" "Die belegte Fristausnahme betrifft eine andere mangelhafte Arbeitsleistung." f paidRepairDefective wrongWaiver,
  demo "636-VORHERIGER-ZEITPUNKT" "Der angegebene Fristbeleg bezeichnet einen Zeitpunkt vor der konkreten erbrachten Reparatur." f paidRepairDefective earlyWaiver]

end Examples

def package : Package where
  id := "consumer-repair-entitlement"
  title := "Verbraucherreparatur, Pflicht und Rechtsbehelfe (§§ 479a–479b BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ConsumerRepairEntitlement
