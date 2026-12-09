import GermanLegalLean.Statutes.BGB.PledgedClaimNotice

namespace GermanLegalLean.BGB.PledgedClaimCollection

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey RightPledgeAt)
open PledgedClaimNotice (ClaimRelationship)
open MortgageEstablishmentAndScope (Money)
open OrdinaryPledgeSaleAuthority (DueExtent)

abbrev jointTenderSource := "bgb.1281.1.debtor-may-perform-only-to-creditor-and-pledgee-jointly-before-maturity"
abbrev jointDemandSource := "bgb.1281.2.either-entitled-party-may-demand-joint-performance"
abbrev depositSource := "bgb.1281.2.either-entitled-party-may-demand-deposit-for-both"
abbrev custodySource := "bgb.1281.2.either-entitled-party-may-demand-court-appointed-custodian-for-unsuitable-object"
abbrev collectionSource := "bgb.1282.1.1.pledgee-may-collect-when-section-1228-paragraph-2-is-met"
abbrev soleTenderSource := "bgb.1282.1.1.obligor-may-perform-only-to-pledgee-in-established-extent"
abbrev limitSource := "bgb.1282.1.2.collection-of-money-claim-limited-to-required-satisfaction"
abbrev assignmentSource := "bgb.1282.1.3.pledgee-may-demand-assignment-in-lieu-within-collection-entitlement"
abbrev otherDispositionSource := "bgb.1282.2.1.pledgee-has-no-power-to-make-other-dispositions"
abbrev enforcementSource := "bgb.1282.2.1.section-1277-enforcement-route-remains-unaffected"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

inductive SecuredMoneyForm where
  | original (exactSecuredClaimPaysMoney : Evidence)
  | converted (moneyClaim : String) (conversion : Observation) (moneyClaimContinuesSecuredClaim : Evidence)
  | nonMonetary (stillNotConverted : Evidence)
  | unknown | disputed
  deriving Repr

structure MaturityRecord where
  key : RightPledgeKey
  securedClaim : String
  creditor : String
  atTime : Observation
  dueSince : Observation
  dueExtent : DueExtent
  amountOrPerformanceInThisExtentIsDue : Evidence := .unknown
  form : SecuredMoneyForm := .unknown
  deriving Repr

def MaturityRecord.qualifies (m : MaturityRecord) (p : RightPledgeAt) : Guard :=
  let refs := [OrdinaryPledgeSaleAuthority.maturitySource, OrdinaryPledgeSaleAuthority.monetarySource]
  .all [matched (m.key == p.key && m.securedClaim == p.key.claim && m.creditor == p.holder)
      "Pfandreife betrifft genau die Sicherungsforderung und denselben Pfandgläubiger" refs,
    ordered m.atTime p.right.time same "Pfandreife ist beim selben rechtlichen Bezugszeitpunkt geprüft" refs,
    (match m.dueExtent with
    | .full | .part => .all [m.dueSince.seen p.right.asOf "Festgestellter Eintritt der Fälligkeit der Sicherungsforderung" refs,
        ordered m.dueSince m.atTime Moment.noLaterThan "Sicherungsforderung ist zu diesem Zeitpunkt ganz oder zum Teil fällig" refs,
        premise "Fälligkeit genau der gesicherten Leistung ist im konkreten Umfang belegt" m.amountOrPerformanceInThisExtentIsDue refs]
    | .notDue => .bottom
    | .unknown => gap "Ganze oder teilweise Fälligkeit der Sicherungsforderung" refs
    | .disputed => premise "Fälligkeit im konkreten besicherten Umfang ist streitig" .disputed refs),
    match m.form with
    | .original e => premise "Die konkret gesicherte Forderung lautet von Anfang an auf Geld" e refs
    | .converted successor when proof => .all [.check "Die aus der Umwandlung hervorgegangene Geldforderung ist bestimmt" !successor.isEmpty,
        when.seen p.right.asOf "Eintritt des gesicherten Geldsurrogats" refs,
        ordered when m.atTime Moment.noLaterThan "Die Umwandlung in die Geldforderung ist zu diesem Zeitpunkt bereits erfolgt" refs,
        premise "Die rechtlich wirksame Geldumwandlung betrifft genau den fälligen gesicherten Umfang" proof refs]
    | .nonMonetary e => .all [.deny (premise "Die Forderung besteht weiterhin als Forderung auf etwas anderes als Geld" e refs),
        gap "Umwandlung der konkret gesicherten Forderung in eine Geldforderung" refs]
    | .unknown => gap "Geldcharakter oder zugeordnete Umwandlung der Sicherungsforderung" refs
    | .disputed => premise "Geldcharakter der Sicherungsforderung ist streitig" .disputed refs]

structure Readiness where
  key : RightPledgeKey
  atTime : Observation
  hasNotReachedTheSection1228Paragraph2Conditions : Evidence := .unknown
  mature : Option MaturityRecord := none
  deriving Repr

private def Readiness.guards (r : Readiness) (p : RightPledgeAt) : Guard × Guard :=
  let refs := [jointTenderSource, collectionSource]
  let bound := .all [matched (r.key == p.key) "Zeitphase betrifft exakt das Pfandrecht an dieser Forderung" refs,
    ordered r.atTime p.right.time same "Zeitphase ist zu genau diesem Bezugszeitpunkt geprüft" refs]
  let pre := Guard.all [bound, premise "Die Voraussetzungen des § 1228 Abs. 2 liegen zum Prüfzeitpunkt noch nicht vor"
    r.hasNotReachedTheSection1228Paragraph2Conditions refs]
  let mature := Guard.all [bound, match r.mature with
    | some m => m.qualifies p
    | none => gap "Voraussetzungen der Pfandreife aus der Sicherungsforderung nach § 1228 Abs. 2" refs]
  if pre.established && mature.established then
    let disputed := premise "Für denselben Umfang und Bezugspunkt sind Pfandreife und Ausbleiben der Pfandreife widersprüchlich festgestellt" .disputed refs
    (disputed, disputed)
  else if mature.established then (.bottom, mature)
  else if pre.established then (pre, .bottom)
  else (pre, mature)

inductive PerformanceObject where
  | monetary (classification : Evidence)
  | specificThing (object : String) (classification : Evidence)
  | otherService (description : String) (classification : Evidence)
  | unknown | disputed
  deriving Repr

inductive Issue where
  | jointTender | jointDemand | substitutePerformance | collection | soleTender | assignment | otherDisposition
  deriving BEq, Repr

inductive AgreementStatus where
  | noDifferentAgreement (exactIssueChecked : Evidence)
  | differentAgreement (agreement : String) (legallyOverridesThisIssue : Evidence)
  | unknown | disputed
  deriving Repr

structure AgreementAssessment where
  pledge : RightPledgeKey
  atTime : Observation
  issue : Issue
  status : AgreementStatus
  deriving Repr

structure Case where
  pledge : RightPledgeAt
  relationship : ClaimRelationship
  readiness : Readiness
  performance : PerformanceObject
  reviewOfAgreements : List AgreementAssessment := []
  deriving Repr

def Case.scope (c : Case) (refs : List String) : Guard := .all [c.pledge.guard refs, c.relationship.qualified c.pledge.right refs,
  if c.pledge.holder == c.relationship.creditor then
    gap "Die Einordnung bei Vereinigung von Forderungsgläubiger und Pfandgläubiger verlangt eine gesonderte Rechtsprüfung" refs
  else .top]

def Case.amountConsistent (c : Case) (amount : Option Money) (refs : List String) : Guard :=
  match amount, c.performance with
  | some _, .specificThing _ verified | some _, .otherService _ verified =>
    if verified == .yes || verified == .disputed then
      premise "Dieselbe Leistung ist zugleich als Nichtgeldleistung und mit einem konkreten Geldbetrag belegt" .disputed refs
    else gap "Rechtlich geprüfte Einordnung des als Geldbetrag angegebenen Leistungsgegenstands" refs
  | _, _ => .top

def Case.defaults (c : Case) (question : Issue) (refs : List String) : Guard :=
  let rows := c.reviewOfAgreements.filter fun r => r.pledge == c.pledge.key && r.issue == question &&
    match r.atTime, c.pledge.right.time with
    | .occurred a, .occurred b => same a b
    | _, _ => false
  match rows with
  | [r] => match r.status with
    | .noDifferentAgreement checked => premise "Für diese konkrete Frage ist nach § 1284 keine abweichende Vereinbarung einschlägig" checked refs
    | .differentAgreement name legal => .all [.check "Abweichende Vereinbarung ist bezeichnet" !name.isEmpty,
        .deny (premise "§ 1284 verdrängt die gesetzliche Regelung in der konkret bezeichneten Frage" legal refs),
        gap "Eigenständige Prüfung, ob eine andere abweichende Vereinbarung einschlägig ist" refs]
    | .unknown => gap "Etwaige abweichende Vereinbarung gerade für diese Frage" refs
    | .disputed => premise "Abweichende Vereinbarung ist streitig" .disputed refs
  | [] => gap "Etwaige abweichende Vereinbarung nach § 1284 für diese Frage und diesen Zeitpunkt" refs
  | _ => premise "Mehrere konkurrierende Feststellungen zur abweichenden Vereinbarung für dieselbe Frage und Zeit" .disputed refs

def Case.preMaturity (c : Case) (question : Issue) (refs : List String) : Guard :=
  .all [c.scope refs, (c.readiness.guards c.pledge).1, c.defaults question refs]

def Case.afterMaturity (c : Case) (question : Issue) (refs : List String) : Guard :=
  .all [c.scope refs, (c.readiness.guards c.pledge).2, c.defaults question refs]

inductive TenderRecipient where
  | joint (person another : String) (jointReceipt : Evidence)
  | sole (person : String)
  | unknown | disputed
  deriving Repr

structure Tender where
  pledge : RightPledgeKey
  id : String
  debtor : String
  madeAt : Observation
  recipient : TenderRecipient
  subjectOfThePledgedClaim : Evidence := .unknown
  amount : Option Money := none
  deriving Repr

private def Tender.scope (d : Tender) (c : Case) (refs : List String) : Guard := .all [
  matched (d.pledge == c.pledge.key && d.debtor == c.relationship.debtor)
    "Leistung und Leistender gehören zum verpfändeten Leistungsverhältnis" refs,
  .check "Das bezeichnete Leistungsangebot ist bestimmt" !d.id.isEmpty,
  ordered d.madeAt c.pledge.right.time same "Leistung wird genau zum Bezugszeitpunkt beurteilt" refs,
  premise "Das Leistungsangebot betrifft den festgestellten Leistungsgegenstand dieser Forderung" d.subjectOfThePledgedClaim refs]

def preTenderRules (c : Case) (d : Tender) : List (Branch String) :=
  let refs := [jointTenderSource]
  let general := c.preMaturity .jointTender refs
  let parties := match d.recipient with
    | .joint a b receipt => .all [.check "Beide konkreten Rechtsinhaber sind gemeinsam Leistungsempfänger"
        ((a == c.pledge.holder && b == c.relationship.creditor) || (b == c.pledge.holder && a == c.relationship.creditor)),
        premise "Die Annahme der Leistung ist rechtlich beiden gemeinsam zugeordnet" receipt refs]
    | .sole _ => .bottom
    | .unknown => gap "Gemeinschaftliche Annahme des konkreten Leistungsangebots" refs
    | .disputed => premise "Gemeinschaftliche Annahme des Leistungsangebots ist streitig" .disputed refs
  [emit "1281-only-joint-recipient-before-maturity" refs c.pledge.key.subject
     "Vor Eintritt der Pfandreife ist die Leistung an Forderungsgläubiger und Pfandgläubiger gemeinschaftlich zu bewirken."
     general (tick c.pledge.right.time),
   emit "1281-particular-performance-has-the-required-joint-recipients" refs d.id
     "Beim konkret bezeichneten Angebot sind beide erforderlichen gemeinsamen Leistungsempfänger belegt."
     (.all [general, d.scope c refs, c.amountConsistent d.amount refs, parties]) (tick d.madeAt)]

inductive DemandKind where
  | jointPerformance | depositForBoth | courtCustodianForBoth | unknown | disputed
  deriving BEq, Repr

structure ClaimDemand where
  pledge : RightPledgeKey
  id : String
  actor : String
  against : String
  atTime : Observation
  kind : DemandKind
  concernsPreciselyThisPerformanceForBoth : Evidence := .unknown
  suitableForDeposit : Evidence := .unknown
  seeksJudiciallyAppointedCustodian : Evidence := .unknown
  deriving Repr

private def Case.thingForDeposit (c : Case) (refs : List String) : Guard :=
  match c.performance with
  | .specificThing item e => .all [.check "Die geschuldete Sache ist bestimmt" !item.isEmpty,
      premise "Geschuldet ist die bezeichnete Sache" e refs]
  | .monetary e => premise "Geschuldete Geldleistung ist für diese Leistungssurrogate rechtlich bestimmt" e refs
  | .otherService _ verified => .all [.deny (premise "Geschuldet ist eine andere Leistung als eine hinterlegbare Sache" verified refs),
      gap "Sachcharakter der geschuldeten Leistung" refs]
  | .unknown => gap "Die geschuldete Sache ist als solche bestimmt" refs
  | .disputed => premise "Sachcharakter der geschuldeten Leistung ist streitig" .disputed refs

def preDemandRules (c : Case) (d : ClaimDemand) : List (Branch String) :=
  let refs := [jointDemandSource, depositSource, custodySource]
  let common := .all [matched (d.pledge == c.pledge.key && d.against == c.relationship.debtor)
      "Genau dieses Verlangen ist an den Schuldner der verpfändeten Forderung gerichtet" refs,
    .check "Person des Berechtigten und konkretes Verlangen sind bestimmt"
      (!d.id.isEmpty && (d.actor == c.relationship.creditor || d.actor == c.pledge.holder)),
    ordered d.atTime c.pledge.right.time same "Verlangen gehört zum geprüften Zeitpunkt" refs,
    premise "Genau diese Leistung wird zugunsten beider Rechtsinhaber verlangt" d.concernsPreciselyThisPerformanceForBoth refs]
  let route (requested : DemandKind) : Guard :=
    match d.kind with
    | .unknown => gap "Inhalt des Verlangens im geprüften Ausschnitt" refs
    | .disputed => premise "Inhalt des Verlangens ist streitig" .disputed refs
    | kind => .check "Das konkret erhobene Verlangen entspricht dieser gesetzlichen Befugnis" (kind == requested)
  let suitable := premise "Die geschuldete Sache ist rechtlich hinreichend zur Hinterlegung geeignet" d.suitableForDeposit refs
  [emit "1281-identified-creditor-or-pledgee-may-demand-joint-performance" [jointDemandSource] d.id
    "Die bezeichnete Person kann gemeinschaftliche Leistung an beide Rechtsinhaber verlangen."
    (.all [c.preMaturity .jointDemand [jointDemandSource], common, route .jointPerformance]) (tick d.atTime),
   emit "1281-identified-creditor-or-pledgee-may-demand-deposit-for-both" [depositSource] d.id
     "Die bezeichnete Person kann statt der Leistung Hinterlegung der geeigneten Sache für beide Rechtsinhaber verlangen."
     (.all [c.preMaturity .substitutePerformance [depositSource], common, route .depositForBoth,
       c.thingForDeposit [depositSource], suitable]) (tick d.atTime),
   emit "1281-identified-creditor-or-pledgee-may-demand-judicial-custody-for-both" [custodySource] d.id
     "Die bezeichnete Person kann statt der Leistung die Ablieferung an einen gerichtlich zu bestellenden Verwahrer für beide verlangen."
     (.all [c.preMaturity .substitutePerformance [custodySource], common, route .courtCustodianForBoth,
       c.thingForDeposit [custodySource], .deny suitable,
       premise "Ablieferung an einen gerichtlich zu bestellenden Verwahrer wird konkret verlangt" d.seeksJudiciallyAppointedCustodian [custodySource]])
     (tick d.atTime)]

structure CollectionLimit where
  pledge : RightPledgeKey
  atTime : Observation
  outstandingOnThePledgedClaim : Money
  necessaryToSatisfySecuredCreditor : Money
  valuationAndRequiredExtentLegallyDetermined : Evidence := .unknown
  deriving Repr

private def moneySubject (c : Case) (refs : List String) : Guard :=
  match c.performance with
  | .monetary confirmed => premise "Die verpfändete Forderung ist eine Geldforderung" confirmed refs
  | .specificThing _ e | .otherService _ e => .all [.deny (premise "Die verpfändete Forderung ist auf eine andere Leistung gerichtet" e refs),
      gap "Geldcharakter der verpfändeten Forderung" refs]
  | .unknown => gap "Geldcharakter der verpfändeten Forderung" refs
  | .disputed => premise "Geldcharakter der verpfändeten Forderung ist streitig" .disputed refs

def CollectionLimit.guard (a : CollectionLimit) (c : Case) : Guard :=
  let refs := [limitSource]
  .all [matched (a.pledge == c.pledge.key) "Beträge betreffen dasselbe Pfand und dieselben beiden Forderungen" refs,
    ordered a.atTime c.pledge.right.time same "Forderungsbetrag und Befriedigungsbedarf sind zum selben Zeitpunkt festgestellt" refs,
    if a.outstandingOnThePledgedClaim.currencyUnit == a.necessaryToSatisfySecuredCreditor.currencyUnit &&
       !a.outstandingOnThePledgedClaim.currencyUnit.isEmpty then .top else
      gap "Betrag der verpfändeten Forderung und Befriedigungsbedarf sind rechtlich in derselben Einheit bestimmt" refs,
    premise "Offener Forderungsumfang und zur konkreten Befriedigung erforderlicher Betrag sind rechtlich bestimmt"
      a.valuationAndRequiredExtentLegallyDetermined refs]

def CollectionLimit.amount (a : CollectionLimit) : Money :=
  ⟨min a.outstandingOnThePledgedClaim.units a.necessaryToSatisfySecuredCreditor.units, a.outstandingOnThePledgedClaim.currencyUnit⟩

def Case.allowedAmount (c : Case) (a : CollectionLimit) : Option Money :=
  if (Guard.all [c.afterMaturity .collection [limitSource], moneySubject c [limitSource], a.guard c]).established then
    some a.amount else none

theorem Case.reported_collection_amount_obeys_both_limits (c : Case) (a : CollectionLimit) (result : Money)
    (computed : c.allowedAmount a = some result) :
    result.units ≤ a.outstandingOnThePledgedClaim.units ∧ result.units ≤ a.necessaryToSatisfySecuredCreditor.units := by
  cases status : (Guard.all [c.afterMaturity .collection [limitSource], moneySubject c [limitSource], a.guard c]).established with
  | false => simp [Case.allowedAmount, status] at computed
  | true =>
    have amount : a.amount = result := by simpa [Case.allowedAmount, status] using computed
    subst result
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

structure CollectionRequest where
  pledge : RightPledgeKey
  id : String
  actor : String
  against : String
  atTime : Observation
  requested : Option Money := none
  limit : Option CollectionLimit := none
  concernsTheExactPledgedPerformance : Evidence := .unknown
  deriving Repr

private def CollectionRequest.scope (q : CollectionRequest) (c : Case) (refs : List String) : Guard := .all [
  matched (q.pledge == c.pledge.key && q.against == c.relationship.debtor)
    "Einziehungs- oder Abtretungsverlangen betrifft denselben Schuldner und die verpfändete Forderung" refs,
  .check "Der konkret berechtigte Pfandgläubiger verlangt die bezeichnete Handlung" (q.actor == c.pledge.holder && !q.id.isEmpty),
  ordered q.atTime c.pledge.right.time same "Konkretes Verlangen liegt am geprüften Bezugspunkt" refs,
  premise "Das konkrete Verlangen ist der verpfändeten Leistung rechtlich zugeordnet" q.concernsTheExactPledgedPerformance refs]

private def withinMoneyEntitlement (c : Case) (requested : Option Money) (limit : Option CollectionLimit) : Guard :=
  let refs := [limitSource]
  let consistent := c.amountConsistent requested refs
  if !consistent.established then consistent else
    .all [moneySubject c refs,
      match requested, limit with
      | some amount, some bound => .all [bound.guard c,
          matched (amount.currencyUnit == bound.amount.currencyUnit) "Beträge des Verlangens und der Befriedigungsgrenze sind vergleichbar" refs,
          .check "Bezeichneter positiver Betrag überschreitet die rechtliche Einziehungsgrenze nicht"
            (0 < amount.units && amount.units ≤ bound.amount.units)]
      | _, _ => gap "Geforderter Betrag und Obergrenze der Einziehung in diesem Fall" refs]

private def withinEntitlement (c : Case) (requested : Option Money) (limit : Option CollectionLimit) : Guard :=
  let refs := [collectionSource]
  let consistent := c.amountConsistent requested refs
  match c.performance with
  | .monetary _ => withinMoneyEntitlement c requested limit
  | .specificThing id e => .all [consistent, .check "Die konkret geschuldete Sache ist bezeichnet" !id.isEmpty,
      premise "Die verpfändete Forderung betrifft diese bestimmte geschuldete Sache" e refs]
  | .otherService description e => .all [consistent, .check "Die konkrete andere Leistung ist bestimmt" !description.isEmpty,
      premise "Die verpfändete Forderung betrifft diese bestimmte andere Leistung" e refs]
  | .unknown => gap "Geldcharakter oder konkreter Inhalt der geforderten Leistung" refs
  | .disputed => premise "Inhalt der geforderten Leistung ist streitig" .disputed refs

def collectionRules (c : Case) (q : CollectionRequest) : List (Branch String) :=
  let general := c.afterMaturity .collection [collectionSource]
  let amountRule := match q.limit with
    | some bound => bound.guard c
    | none => gap "Bezifferte Einziehungsgrenze für diese Geldforderung" [limitSource]
  let amount := q.limit.bind (c.allowedAmount ·)
  let figure := match amount with
    | some m => s!"Die Einziehung dieser Geldforderung ist im geprüften Sachverhalt bis einschließlich {m.units} {m.currencyUnit} gedeckt."
    | none => "Die gesetzliche Einziehungsgrenze hängt vom konkret festgestellten Befriedigungsbedarf und Forderungsumfang ab."
  [emit "1282-pledgee-may-collect-upon-maturity" [collectionSource] c.pledge.key.subject
     "Bei festgestellter Pfandreife darf der Pfandgläubiger die verpfändete Forderung im rechtlich bestimmten Umfang einziehen."
     general (tick c.pledge.right.time),
   emit "1282-collection-limited-to-necessary-satisfaction" [limitSource] c.pledge.key.subject
     figure (.all [general, moneySubject c [limitSource], amountRule]) (tick c.pledge.right.time),
   emit "1282-specific-collection-is-within-the-permitted-extent" [collectionSource, limitSource] q.id
     "Das einzelne Einziehungsverlangen durch den Pfandgläubiger liegt im belegten Umfang seiner Berechtigung."
     (.all [general, q.scope c [collectionSource], withinEntitlement c q.requested q.limit]) (tick q.atTime),
   emit "1282-assignment-in-lieu-may-be-demanded-in-collectable-extent" [assignmentSource] q.id
     "Der Pfandgläubiger kann an Zahlungs statt die Abtretung genau des belegten einziehbaren Geldforderungsumfangs verlangen."
     (.all [general, c.defaults .assignment [assignmentSource], q.scope c [assignmentSource], withinMoneyEntitlement c q.requested q.limit]) (tick q.atTime)]

def soleTenderRule (c : Case) : Branch String :=
  emit "1282-only-pledgee-receives-performance-within-the-collection-scope" [soleTenderSource] c.pledge.key.subject
    "Nach Eintritt der Pfandreife kann der Schuldner im Umfang der Einziehung nur an den Pfandgläubiger leisten."
    (c.afterMaturity .soleTender [soleTenderSource]) (tick c.pledge.right.time)

def postTenderRule (c : Case) (d : Tender) (limit : Option CollectionLimit := none) : Branch String :=
  let refs := [soleTenderSource]
  let recipient := match d.recipient with
    | .sole person => .check "Empfänger ist allein der Pfandgläubiger" (person == c.pledge.holder)
    | .joint .. => .bottom
    | .unknown => gap "Empfänger der Leistung nach Pfandreife ist festzustellen" refs
    | .disputed => premise "Empfänger der Leistung nach Pfandreife ist streitig" .disputed refs
  emit "1282-debtor-performs-only-to-the-pledgee-in-the-relevant-extent" refs d.id
    "Im konkret belegten Einziehungsumfang entspricht eine Leistung an den alleinigen Pfandgläubiger der gesetzlichen Empfängerregel."
    (.all [c.afterMaturity .soleTender refs, c.defaults .collection [collectionSource], d.scope c refs,
      withinEntitlement c d.amount limit, recipient]) (tick d.madeAt)

structure OtherDisposition where
  pledge : RightPledgeKey
  id : String
  actor : String
  atTime : Observation
  unrelatedToPermittedCollectionOrAssignment : Evidence := .unknown
  deriving Repr

def dispositionAndEnforcementRules (c : Case) (d : OtherDisposition) : List (Branch String) :=
  let refs := [otherDispositionSource]
  let assessed := .all [c.scope refs, matched (d.pledge == c.pledge.key) "Handlung betrifft dieselbe verpfändete Forderung" refs,
    .check "Konkrete Verfügung des Pfandgläubigers ist bezeichnet" (!d.id.isEmpty && d.actor == c.pledge.holder),
    ordered d.atTime c.pledge.right.time same "Verfügung wird beim selben Bezugszeitpunkt geprüft" refs]
  [emit "1282-no-power-for-the-identified-other-disposition" refs d.id
     "Der Pfandgläubiger ist zu dieser anderen Verfügung über die verpfändete Forderung nicht befugt."
     (.all [assessed, c.defaults .otherDisposition refs,
       premise "Vorgang geht über die einschlägige Einziehungs- oder Abtretungsbefugnis hinaus" d.unrelatedToPermittedCollectionOrAssignment refs]) (tick d.atTime),
   emit "1282-preserves-enforcement-under-section-1277" [enforcementSource] c.pledge.key.subject
     "§ 1282 Abs. 2 lässt den gesonderten Befriedigungsweg nach § 1277 unberührt."
     (c.scope [enforcementSource]) (tick c.pledge.right.time)]

namespace Examples

open PledgeEnding.Examples (date atDate)
open PledgedClaimNotice.Examples (hold partiesAtReview)

def earlyTime := atDate 6 6
def lateTime := atDate 6 13

def defaultsFor (key : RightPledgeKey) (time : Observation) : List AgreementAssessment :=
  [Issue.jointTender, .jointDemand, .substitutePerformance, .collection, .soleTender, .assignment, .otherDisposition].map
    fun q => ⟨key, time, q, .noDifferentAgreement .yes⟩

def immature : Case := {
  pledge := {hold with right := {hold.right with time := earlyTime}}
  relationship := {partiesAtReview with atTime := earlyTime}
  readiness := ⟨hold.key, earlyTime, .yes, none⟩
  performance := .monetary .yes
  reviewOfAgreements := defaultsFor hold.key earlyTime
}

def overriddenJointTender : Case :=
  {immature with reviewOfAgreements := immature.reviewOfAgreements.map fun r =>
    if r.issue == .jointTender then {r with status := .differentAgreement "Abweichung A7" .yes} else r}

def maturity : MaturityRecord :=
  ⟨hold.key, hold.key.claim, hold.holder, lateTime, atDate 6 11, .part, .yes, .original .yes⟩

def mature : Case := {
  pledge := {hold with right := {hold.right with time := lateTime}}
  relationship := {partiesAtReview with atTime := lateTime}
  readiness := ⟨hold.key, lateTime, .unknown, some maturity⟩
  performance := .monetary .yes
  reviewOfAgreements := defaultsFor hold.key lateTime
}

def tender : Tender :=
  ⟨hold.key, "Zahlungsangebot A23", immature.relationship.debtor, earlyTime,
    .joint immature.relationship.creditor immature.pledge.holder .yes, .yes, some ⟨30000, "Cent"⟩⟩

def demand : ClaimDemand :=
  ⟨hold.key, "Verlangen V6", immature.pledge.holder, immature.relationship.debtor, earlyTime,
    .jointPerformance, .yes, .yes, .unknown⟩

def thingCase : Case :=
  let k := {hold.key with id := "Forderungspfand S6", right := "Lieferanspruch Sperrige Maschine S6"}
  {immature with
    pledge := {immature.pledge with right := {immature.pledge.right with key := k}}
    relationship := {immature.relationship with key := k, debtor := "Lieferantin der Maschine S6"}
    readiness := {immature.readiness with key := k}
    performance := .specificThing "Bezeichnete Maschine S6" .yes
    reviewOfAgreements := defaultsFor k earlyTime}

def custodyDemand : ClaimDemand :=
  ⟨thingCase.pledge.key, "Verwahrverlangen S6", thingCase.relationship.creditor,
    thingCase.relationship.debtor, earlyTime, .courtCustodianForBoth, .yes, .no, .yes⟩

def statutoryLimit : CollectionLimit := ⟨hold.key, lateTime, ⟨80000, "Cent"⟩, ⟨42000, "Cent"⟩, .yes⟩

def limitedRequest : CollectionRequest :=
  ⟨hold.key, "Einziehung oder Abtretung bis 30.000 Cent", mature.pledge.holder, mature.relationship.debtor, lateTime,
    some ⟨30000, "Cent"⟩, some statutoryLimit, .yes⟩

def matureTender : Tender := {tender with madeAt := lateTime, recipient := .sole mature.pledge.holder}

def earlyThingTender : Tender :=
  {tender with pledge := thingCase.pledge.key, debtor := thingCase.relationship.debtor}

def matureThingCase : Case :=
  let k := thingCase.pledge.key
  {thingCase with
    pledge := {thingCase.pledge with right := {thingCase.pledge.right with time := lateTime}}
    relationship := {thingCase.relationship with atTime := lateTime}
    readiness := ⟨k, lateTime, .unknown, some {maturity with key := k}⟩
    reviewOfAgreements := defaultsFor k lateTime}

def matureThingTender : Tender :=
  {earlyThingTender with madeAt := lateTime, recipient := .sole matureThingCase.pledge.holder}

def contradictoryRequest : CollectionRequest :=
  {limitedRequest with pledge := matureThingCase.pledge.key, against := matureThingCase.relationship.debtor, limit := none}

def disposition : OtherDisposition :=
  ⟨hold.key, "Beabsichtigter Erlass der verpfändeten Forderung", mature.pledge.holder, lateTime, .yes⟩

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (rows.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

theorem the_early_recipient_rule_uses_both_legal_persons_and_its_own_agreement_scope :
    let concrete := "1281-particular-performance-has-the-required-joint-recipients"
    let single := { tender with recipient := .sole immature.pledge.holder }
    status (preTenderRules immature tender) concrete = true ∧
    status (preTenderRules immature single) concrete false = true ∧
    status (preTenderRules overriddenJointTender tender) concrete false = true ∧
    status (preDemandRules overriddenJointTender demand) "1281-identified-creditor-or-pledgee-may-demand-joint-performance" = true := by decide

theorem deposit_and_custody_require_different_suitability_and_both_have_two_entitled_actors :
    let joint := "1281-identified-creditor-or-pledgee-may-demand-joint-performance"
    let deposit := "1281-identified-creditor-or-pledgee-may-demand-deposit-for-both"
    let custody := "1281-identified-creditor-or-pledgee-may-demand-judicial-custody-for-both"
    let privateCustody := {custodyDemand with seeksJudiciallyAppointedCustodian := .no}
    let notKnown := {custodyDemand with suitableForDeposit := .unknown}
    status (preDemandRules immature demand) joint = true ∧
    status (preDemandRules immature {demand with kind := .depositForBoth}) deposit = true ∧
    status (preDemandRules thingCase custodyDemand) custody = true ∧
    status (preDemandRules thingCase {custodyDemand with kind := .depositForBoth}) deposit false = true ∧
    status (preDemandRules thingCase privateCustody) custody false = true ∧
    status (preDemandRules thingCase notKnown) custody = false ∧
    status (preDemandRules thingCase notKnown) custody false = false := by decide

theorem collection_and_assignment_require_same_secured_claim_maturity_and_amount_caps :
    let allowed := "1282-specific-collection-is-within-the-permitted-extent"
    let assign := "1282-assignment-in-lieu-may-be-demanded-in-collectable-extent"
    let large := {limitedRequest with requested := some ⟨45000, "Cent"⟩}
    let wrongClaim := {mature with readiness := {mature.readiness with mature := some {maturity with securedClaim := hold.key.right}}}
    let notMoney := {mature with readiness := {mature.readiness with mature := some {maturity with form := .nonMonetary .yes}}}
    let converted := {mature with readiness := {mature.readiness with mature := some {maturity with
      form := .converted "Bezeichnetes Geldsurrogat" (atDate 6 12) .yes}}}
    (mature.allowedAmount statutoryLimit).map Money.units = some 42000 ∧
    status (collectionRules mature limitedRequest) allowed = true ∧ status (collectionRules mature limitedRequest) assign = true ∧
    status (collectionRules mature large) allowed false = true ∧ status (collectionRules mature large) assign false = true ∧
    status (collectionRules wrongClaim limitedRequest) allowed = false ∧ status (collectionRules wrongClaim limitedRequest) allowed false = false ∧
    status (collectionRules notMoney limitedRequest) allowed false = true ∧ status (collectionRules converted limitedRequest) allowed = true := by decide

theorem sole_tender_needs_verified_collection_extent_and_invalid_phase_is_disputed :
    let both := {mature with readiness := {mature.readiness with hasNotReachedTheSection1228Paragraph2Conditions := .yes}}
    let wrongRecipient := {matureTender with recipient := .sole mature.relationship.creditor}
    let tooMuch := {matureTender with amount := some ⟨43000, "Cent"⟩}
    (postTenderRule mature matureTender (some statutoryLimit)).supported = true ∧
    (postTenderRule mature wrongRecipient (some statutoryLimit)).guard.established false = true ∧
    (postTenderRule mature tooMuch (some statutoryLimit)).guard.established false = true ∧
    openGuard (postTenderRule mature matureTender).guard ∧ openGuard (soleTenderRule both).guard := by decide

theorem a_monetary_amount_for_a_verified_nonmonetary_performance_is_disputed :
    let pre := "1281-particular-performance-has-the-required-joint-recipients"
    let collect := "1282-specific-collection-is-within-the-permitted-extent"
    let assign := "1282-assignment-in-lieu-may-be-demanded-in-collectable-extent"
    let earlyConflict := preTenderRules thingCase earlyThingTender
    let laterConflict := collectionRules matureThingCase contradictoryRequest
    let normalThing := {contradictoryRequest with requested := none}
    status earlyConflict pre = false ∧ status earlyConflict pre false = false ∧
    openGuard (postTenderRule matureThingCase matureThingTender).guard ∧
    status laterConflict collect = false ∧ status laterConflict collect false = false ∧
    status laterConflict assign = false ∧ status laterConflict assign false = false ∧
    status (preTenderRules thingCase {earlyThingTender with amount := none}) pre = true ∧
    (postTenderRule matureThingCase {matureThingTender with amount := none}).supported = true ∧
    status (collectionRules matureThingCase normalThing) collect = true ∧
    status (collectionRules matureThingCase normalThing) assign false = true := by decide

theorem restricted_disposition_leaves_the_distinct_enforcement_route :
    let restriction := "1282-no-power-for-the-identified-other-disposition"
    let retained := "1282-preserves-enforcement-under-section-1277"
    let rows := dispositionAndEnforcementRules mature disposition
    status rows restriction = true ∧ status rows retained = true ∧
    status (dispositionAndEnforcementRules mature {disposition with unrelatedToPermittedCollectionOrAssignment := .no}) restriction false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"CC-" ++ id, description, findings, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1281-JOINT-PAYMENT-PRIOR-TO-MATURITY"
    "Schuldnerin der verpfändeten Forderung bietet vor Pfandreife Leistung an die Forderungsinhaberin und den Pfandgläubiger gemeinschaftlich an."
    (preTenderRules immature tender),
  demo "1281-SOLE-PLEDGEE-SECTION-1281"
    "Vor Pfandreife bietet die Schuldnerin Leistung allein an den Pfandgläubiger an."
    (preTenderRules immature {tender with recipient := .sole immature.pledge.holder}),
  demo "1281-PLEDGEE-DEMANDS-JOINT-PAYMENT"
    "Vor Pfandreife verlangt der Pfandgläubiger gemeinschaftliche Leistung an beide Rechtsinhaber."
    (preDemandRules immature demand),
  demo "1281-CONTRACTUAL-DEVIATION-LIMITED-TO-RECIPIENT-QUESTION"
    "Für die gesetzliche Empfängerregel des Zahlungsangebots ist eine konkret abweichende Vereinbarung geprüft. Das gesonderte Recht, gemeinschaftliche Leistung zu verlangen, bleibt in diesem Sachverhalt von der Abrede unberührt."
    (preTenderRules overriddenJointTender tender ++ preDemandRules overriddenJointTender demand),
  demo "1281-SUITABLE-MONEY-DEPOSIT"
    "Der Pfandgläubiger verlangt statt Zahlung an beide die rechtlich geeignete Hinterlegung der geschuldeten Geldleistung für beide."
    (preDemandRules immature {demand with kind := .depositForBoth}),
  demo "1281-UNSUITABLE-THING-JUDICIAL-CUSTODY"
    "Die geschuldete Maschine eignet sich nach der beigebrachten Beurteilung nicht zur Hinterlegung. Die Inhaberin der verpfändeten Lieferforderung verlangt Ablieferung an einen gerichtlich zu bestellenden Verwahrer für beide."
    (preDemandRules thingCase custodyDemand),
  demo "1281-CUSTODY-SUITABILITY-OPEN"
    "Bei einer Forderung auf Lieferung einer Maschine verlangt die Gläubigerin Ablieferung an einen gerichtlich zu bestellenden Verwahrer. Die Eignung zur Hinterlegung ist noch nicht beurteilt."
    (preDemandRules thingCase {custodyDemand with suitableForDeposit := .unknown}),
  demo "1281-AMOUNT-CONTRADICTS-THE-VERIFIED-DELIVERY-OBLIGATION"
    "Die verpfändete Forderung ist rechtlich als Lieferanspruch auf eine bestimmte Maschine festgestellt. Das als genau dieselbe Leistung zugeordnete Angebot ist auf einen Geldbetrag beziffert."
    (preTenderRules thingCase earlyThingTender),
  demo "1282-SAME-POSITION-PARTIAL-MATURITY-AND-COLLECTION-CAP"
    "Für dasselbe Pfand entsteht die erste Pfandreife am 11. Juni. Am 13. Juni werden 30.000 Cent geprüft. Offen sind 80.000 Cent aus der verpfändeten Forderung, erforderlich zur Befriedigung sind nach rechtlicher Bewertung 42.000 Cent."
    (collectionRules mature limitedRequest),
  demo "1282-COLLECTION-AND-ASSIGNMENT-EXCEED-THE-NECESSARY-AMOUNT"
    "Im ansonsten identischen Fall überschreitet der verlangte Betrag den rechtlich bestimmten erforderlichen Befriedigungsumfang."
    (collectionRules mature {limitedRequest with requested := some ⟨45000, "Cent"⟩}),
  demo "1282-SECURED-CLAIM-AND-PLEDGED-CLAIM-ARE-DIFFERENT"
    "Der Fälligkeitsbeleg betrifft die verpfändete Forderung selbst, während die zur Beurteilung maßgebliche Sicherungsforderung eine andere ist."
    (collectionRules {mature with readiness := {mature.readiness with mature := some {maturity with securedClaim := hold.key.right}}} limitedRequest),
  demo "1282-NONMONETARY-SECURED-CLAIM-NOT-CONVERTED"
    "Der zugeordnete fällige Anspruch auf eine andere Leistung besteht nachweislich in nicht umgewandelter Form fort."
    (collectionRules {mature with readiness := {mature.readiness with mature := some {maturity with form := .nonMonetary .yes}}} limitedRequest),
  demo "1282-PAYMENT-TO-PLEDGEE-IN-THE-COLLECTABLE-EXTENT"
    "Die Schuldnerin bietet nach Pfandreife im belegten Einziehungsumfang Zahlung allein an den Pfandgläubiger an."
    [soleTenderRule mature, postTenderRule mature matureTender (some statutoryLimit)],
  demo "1282-PAYMENT-TO-ORIGINAL-CREDITOR-ONLY"
    "Die Schuldnerin bietet nach Pfandreife Zahlung im belegten Einziehungsumfang allein an die ursprüngliche Forderungsinhaberin an."
    [soleTenderRule mature, postTenderRule mature {matureTender with recipient := .sole mature.relationship.creditor} (some statutoryLimit)],
  demo "1282-PAYMENT-AMOUNT-SCOPE-OPEN"
    "Pfandreife und Empfänger sind festgestellt. Zum genauen Befriedigungsbedarf im geprüften Geldumfang fehlt noch eine Beurteilung."
    [soleTenderRule mature, postTenderRule mature matureTender],
  demo "1282-AMOUNT-CONTRADICTS-THE-VERIFIED-DELIVERY-OBLIGATION"
    "Nach Pfandreife werden bei nachweislich geschuldeter Maschinenlieferung das angebotene Erfüllungsgeschäft und das Einziehungsverlangen für genau diese Leistung als konkrete Geldbeträge angegeben."
    ([postTenderRule matureThingCase matureThingTender] ++ collectionRules matureThingCase contradictoryRequest),
  demo "1282-PLEDGEE-CLAIMS-DELIVERY-WITHOUT-ANY-MONEY-AMOUNT"
    "Nach Pfandreife verlangt der Pfandgläubiger die konkret geschuldete Maschine. Angebot und Einziehungsfrage enthalten keine Angabe einer Geldleistung."
    ([postTenderRule matureThingCase {matureThingTender with amount := none}] ++
      collectionRules matureThingCase {contradictoryRequest with requested := none}),
  demo "1282-CONTRADICTORY-MATURITY-RECORDS"
    "Für exakt denselben Zeitpunkt ist neben den einzelnen positiven Pfandreifebedingungen zugleich das bisherige Ausbleiben der Pfandreife angegeben."
    [soleTenderRule {mature with readiness := {mature.readiness with hasNotReachedTheSection1228Paragraph2Conditions := .yes}}],
  demo "1282-OTHER-DISPOSITION-DISTINCT-FROM-ENFORCEMENT"
    "Der Pfandgläubiger will die verpfändete Forderung erlassen. Diese Handlung ist im Fall als andere Verfügung eingeordnet. Die gesonderte Vollstreckungsroute bleibt ausgewiesen."
    (dispositionAndEnforcementRules mature disposition)]

end Examples

def package : Package := ⟨"pledged-claim-collection", "Leistung und Einziehung verpfändeter Forderungen §§ 1281–1282 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimCollection
