import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceContinuation
import GermanLegalLean.Statutes.BGB.InheritanceRecovery
import GermanLegalLean.Statutes.BGB.LandRegisterPresumptions
import GermanLegalLean.Statutes.BGB.MovablesTitle

namespace GermanLegalLean.BGB.SuccessiveInheritanceAssets

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link Matter Event)
open InheritanceRecovery.Debtor (Knowledge Setoff Operation OperationKind ApparentRecipient NextBasis)

private def yieldRightId := "bgb.2111.1.1.acquisition-based-on-estate-right"
private def substituteId := "bgb.2111.1.1.replacement-for-loss-damage-or-deprivation"
private def fundsId := "bgb.2111.1.1.transaction-with-estate-funds"
private def usesId := "bgb.2111.1.1.uses-belonging-to-initial-heir-excluded"
private def debtorId := "bgb.2111.1.2.debtor-opposability-after-positive-knowledge"
private def analogId := "bgb.2111.1.2.corresponding-406-to-408"
private def inventoryId := "bgb.2111.2.1.incorporation-in-inventory-of-estate-land"
private def powerId := "bgb.2112.1.initial-heir-disposition-subject-to-limits"
private def registeredId := "bgb.2113.1.1.registered-asset-disposition-ineffective-on-successive-fall"
private def giftsId := "bgb.2113.2.1.gratuitous-disposition-or-gift-promise"
private def ethicalId := "bgb.2113.2.2.moral-duty-or-decency-gifts"
private def faithId := "bgb.2113.3.1.protection-of-derivation-from-unauthorized-person"
private def collectId := "bgb.2114.1.termination-and-collection-by-initial-heir"
private def payId := "bgb.2114.2.payment-of-capital-after-presenting-consent"
private def depositMoneyId := "bgb.2114.2.deposit-capital-for-both-heirs"
private def otherSecurityId := "bgb.2114.3.other-dispositions-subject-to-2113"
private def enforcementId := "bgb.2115.1.enforcement-arrest-or-insolvency-disposition"
private def legacyDebtId := "bgb.2115.2.estate-creditor-claim-exception"
private def enforceableRightId := "bgb.2115.2.right-effective-against-successive-heir-exception"
private def custodyId := "bgb.2116.1.1.deposit-with-restricted-release"
private def couponsId := "bgb.2116.1.2.consumable-securities-and-coupons-excluded"
private def orderPaperId := "bgb.2116.1.3.order-paper-with-blank-endorsement"
private def consentPaperId := "bgb.2116.2.1.consent-for-disposal-of-deposited-securities"
private def registeredPaperId := "bgb.2117.1.restricted-registration-in-initial-heirs-name"
private def bookDebtId := "bgb.2117.2.restricted-conversion-of-public-issuer-securities"
private def exemptionRef := "bgb.2136.1.testamentary-exemption-for-specified-limits-reference"
private def bearerDepositRef := "bgb.92.1.1.ordinary-consumption"
private def titleUseRef := "bgb.100.1.benefits"
private def inventoryRef := "bgb.98.2.farm-inventory"
private def consentRef := "bgb.183.1.prior-consent-and-revocation"
private def legacyRatificationRef := "bgb.184.1.1.later-approval-and-retroactivity"
private def setoffRef := "bgb.406.1.setoff-against-assignee"
private def paymentRef := "bgb.407.1.1.performance-and-transaction-with-assignor"
private def judgmentRef := "bgb.407.2.1.final-judgment-with-assignor"
private def repeatedRef := "bgb.408.1.1.repeated-assignment"
private def comparableRef := "bgb.408.2.1.court-transfer-or-acknowledgment"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) refs
private def before (earlier later : Option Tick) (label : String) (refs : List String) : Guard :=
  match earlier, later with
  | some a, some b => if a == b then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
      else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => gap label refs
private def emit (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, time⟩

structure Estate where
  continuation : SuccessiveInheritanceContinuation.Limitation.Facts
  holder : String
  fallLegallyOperative : Evidence := .unknown
  deriving Repr

def Estate.position (f : Estate) := f.continuation.fall.position

def Estate.matter (f : Estate) : Matter := f.position.matter

def Estate.atAct (f : Estate) (t : Tick) (refs : List String) : Guard := .all [f.position.identified refs,
  f.position.firstIs f.holder refs, f.continuation.preservedAt t, f.continuation.fall.beforeEntry t refs]

def Estate.stage (f : Estate) (e : Observed) (refs : List String) : Guard := .all [
  e.byTime "Der datierte Vorgang während der ersten Erbenstellung ist festgestellt" f.position.asOf refs,
  match e.time with
  | some t => f.atAct t refs
  | none => gap "Vorerbenstellung und Zeitpunkt der Handlung sind zugeordnet" refs]

def Estate.fall (f : Estate) : Option Tick := f.continuation.fall.moment

def Estate.operativeFall (f : Estate) (refs : List String) : Guard := .all [f.continuation.fall.actual,
  match f.fall with
  | some t => f.continuation.preservedAt t
  | none => gap "Der maßgebliche Nacherbfall ist zeitlich festgestellt" refs,
  fact "Der Nacherbfall ist in diesem Nachlassausschnitt unter seinen übrigen rechtlichen Voraussetzungen eingetreten"
    f.fallLegallyOperative refs]

inductive SecurityKind where
  | mortgageClaim | landCharge | annuityCharge | shipMortgageClaim
  deriving Repr, BEq

inductive AssetKind where
  | parcel (number : String)
  | landRight (parcel : String)
  | registeredShip (register : String)
  | registeredShipUnderConstruction (register : String)
  | movable | securityPaper | nonPropertyRight
  | claim (debtor : String)
  | secured (kind : SecurityKind) (object payer : String)
  | unclear | disputed
  deriving Repr, BEq

structure Asset where
  link : Link
  id : String
  extent : String
  kind : AssetKind
  fromEstateAt : Option Tick := none
  belongsToThisEstate : Evidence := .unknown
  deriving Repr

def Asset.identified (a : Asset) (m : Matter) : Guard :=
  .check "Gegenstand oder Rechtsposition ist diesem Nachlass und dem bezeichneten Teilumfang zugeordnet"
    (a.link == m.link && !a.id.isEmpty && !a.extent.isEmpty)

def Asset.membership (a : Asset) (m : Matter) (t : Option Tick) (refs : List String) : Guard :=
  .all [a.identified m,
    match a.fromEstateAt, t with
    | some verified, some atTime => if verified == atTime then
        fact "Die Zuordnung des Gegenstands gerade zum bezeichneten Nachlass ist zum maßgeblichen Zeitpunkt festgestellt"
          a.belongsToThisEstate refs
      else gap "Nachlasszugehörigkeit muss zum Zeitpunkt der geprüften Handlung festgestellt sein" refs a.belongsToThisEstate
    | _, _ => gap "Zeitlich zugeordneter Befund der Zugehörigkeit zur Erbschaft ist festgestellt" refs a.belongsToThisEstate]

def AssetKind.isRegistered : AssetKind → Evidence
  | .parcel identifier | .landRight identifier | .registeredShip identifier | .registeredShipUnderConstruction identifier =>
    if identifier.isEmpty then .unknown else .yes
  | .unclear => .unknown | .disputed => .disputed | _ => .no

def AssetKind.isSecured : AssetKind → Evidence
  | .secured _ object payer => if object.isEmpty || payer.isEmpty then .unknown else .yes
  | .unclear => .unknown | .disputed => .disputed | _ => .no

def AssetKind.payer : AssetKind → Option String
  | .claim party | .secured _ _ party => some party
  | _ => none

inductive ExemptionArea where
  | registeredProperty | capitalAdministration | paperCustody
  deriving Repr, BEq

structure Exemption where
  link : Link
  holder : String
  area : ExemptionArea
  affectedId : String
  coversAt : Option Tick := none
  legallyExempted : Evidence := .unknown
  deriving Repr

def Exemption.within (e : Option Exemption) (f : Estate) (area : ExemptionArea) (id : String) (t : Option Tick) : Guard :=
  let refs := [exemptionRef]
  match e with
  | some recorded =>
    if recorded.link == f.matter.link && recorded.holder == f.holder && recorded.area == area &&
        recorded.affectedId == id && t.isSome && recorded.coversAt == t then
      fact "Der Erblasser hat diesen Vorerben nach rechtlicher Prüfung für genau die bezeichnete Regel und Handlung wirksam befreit"
        recorded.legallyExempted refs
    else gap "Befreiungsakte gehört gerade zu diesem Vorerben und zum bezeichneten Regel- und Handlungsausschnitt" refs recorded.legallyExempted
  | none => gap "Eine mögliche testamentarische Befreiung gerade von dieser Beschränkung ist geprüft" refs

structure Consent where
  link : Link
  identifier : String
  asset : String
  actor : String
  event : Observed := {}
  qualifiesInThisScope : Evidence := .unknown
  produced : Observed := {}
  survivesRevocation : Evidence := .unknown
  deriving Repr

def Consent.prior (consent : Option Consent) (f : Estate) (act asset : String) (t : Option Tick)
    (requireProduction : Bool) (refs : List String) : Guard :=
  match consent with
  | some c =>
    if c.link != f.matter.link || c.identifier != act || c.asset != asset || c.actor != f.position.nominee then
      gap "Zustimmungsbefund betrifft genau diese Handlung, den Gegenstand und den zustimmungsberechtigten Nacherben" refs
    else .all [c.event.byTime "Einwilligung des konkret bezeichneten Nacherben ist tatsächlich festgehalten" f.position.asOf refs,
      before c.event.time t "Einwilligung lag vor der geprüften Handlung vor" refs,
      fact "Einwilligung erfasst diese Handlung, ihren Empfänger und genau diesen Umfang" c.qualifiesInThisScope refs,
      fact "Einwilligung besteht bei Vornahme der Handlung rechtlich fort" c.survivesRevocation (consentRef :: refs),
      if requireProduction then .all [
        c.produced.byTime "Rechtlich erhebliche Beibringung der Einwilligung ist festgestellt" f.position.asOf refs,
        match c.event.time, c.produced.time, t with
        | some consentAt, some delivery, some actionAt => .check "Einwilligung wurde vor bzw. bei der Kapitalzahlung beigebracht"
            (consentAt ≤ delivery && delivery ≤ actionAt)
        | _, _, _ => gap "Beibringung gehört zur Einwilligung und zur Kapitalzahlung" refs]
      else .top]
  | none => gap "Eine mögliche wirksame Einwilligung gerade für diesen Vorgang ist geprüft" refs

namespace Surrogation

inductive Loss where
  | destruction | deterioration | deprivation
  deriving Repr

inductive Basis where
  | heldRight (origin : Asset)
  | compensation (injured : Asset) (occurred : Observed) (loss : Loss)
  | transaction (estateResources : Asset)
  | inventory (land : Asset)
  | unclear | disputed
  deriving Repr

def Basis.refs : Basis → List String
  | .heldRight _ => [yieldRightId, usesId]
  | .compensation _ _ _ => [substituteId, usesId]
  | .transaction _ => [fundsId, usesId]
  | .inventory _ => [inventoryId, inventoryRef]
  | _ => [yieldRightId, substituteId, fundsId, inventoryId]

structure Facts where
  estate : Estate
  acquired : Asset
  obtained : Observed
  basis : Basis
  actualAcquisitionInIdentifiedScope : Evidence := .unknown
  linkedToThisBasis : Evidence := .unknown
  belongsAsUseToHolder : Evidence := .unknown
  deriving Repr

def Facts.useCarveout (f : Facts) : Guard :=
  fact "Der erworbene Gegenstand gebührt dem Vorerben gerade als Nutzung in diesem Umfang"
    f.belongsAsUseToHolder [usesId, titleUseRef]

def Facts.base (f : Facts) : Guard := .all [f.estate.stage f.obtained f.basis.refs,
  f.acquired.identified f.estate.matter,
  fact "Tatsächlicher rechtlich erheblicher Erwerb des genau bezeichneten Gegenstands ist belegt"
    f.actualAcquisitionInIdentifiedScope f.basis.refs,
  fact "Der Erwerb ist mit genau dem bezeichneten Ursprungsrecht, Ersatzfall, Einsatz von Nachlassmitteln oder Inventarzugang verbunden"
    f.linkedToThisBasis f.basis.refs]

def Facts.origin (f : Facts) : Guard := match f.basis with
  | .heldRight origin => .all [origin.membership f.estate.matter f.obtained.time [yieldRightId],
      fact "Der Ausgangsgegenstand ist das konkrete zur Erbschaft gehörende Recht"
        (match origin.kind with
         | .parcel _ | .movable | .securityPaper | .registeredShip _ | .registeredShipUnderConstruction _ => .no
         | .unclear => .unknown | .disputed => .disputed | _ => .yes) [yieldRightId]]
  | .compensation injured loss kind => .all [injured.membership f.estate.matter loss.time [substituteId],
      f.estate.stage loss [substituteId],
      loss.byTime (match kind with
        | .destruction => "Zerstörung des konkreten Erbschaftsgegenstands"
        | .deterioration => "Beschädigung des konkreten Erbschaftsgegenstands"
        | .deprivation => "Entziehung des konkreten Erbschaftsgegenstands") f.estate.position.asOf [substituteId],
      before loss.time f.obtained.time "Der belegte Ersatz folgt auf den Schaden oder die Entziehung" [substituteId]]
  | .transaction assets => assets.membership f.estate.matter f.obtained.time [fundsId]
  | .inventory land => .all [land.membership f.estate.matter f.obtained.time [inventoryId],
      fact "Bezugsgegenstand ist das Inventar genau eines erbschaftlichen Grundstücks" (match land.kind with
        | .parcel number => if number.isEmpty then .unknown else .yes
        | .unclear => .unknown | .disputed => .disputed | _ => .no) [inventoryId]]
  | .unclear => gap "Rechtsgrund des tatsächlichen Erwerbs ist geklärt" f.basis.refs
  | .disputed => fact "Rechtsgrund des tatsächlichen Erwerbs ist streitig" .disputed f.basis.refs

def Facts.accretion (f : Facts) : Guard := .all [f.base, f.origin, match f.basis with
  | .heldRight _ | .compensation .. | .transaction _ => .deny f.useCarveout
  | _ => .top]

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2111-acquired-substitute-or-added-inventory-belongs-to-estate" f.acquired.id
    "Der tatsächlich erworbene Gegenstand gehört im ausgewiesenen Ausschnitt zur Erbschaft."
    f.basis.refs f.accretion f.obtained.time,
   emit "2111-use-belonging-to-initial-heir-excluded-from-substitution" f.acquired.id
    "Der Erwerb bleibt als dem Vorerben gebührende Nutzung von der unmittelbaren Ersetzung ausgenommen."
    [usesId, titleUseRef] (.all [f.base, f.origin,
      .check "Geprüfter Erwerbsweg fällt unter die Nutzungsgrenze des Absatzes 1" (match f.basis with
        | .heldRight _ | .compensation .. | .transaction _ => true | _ => false), f.useCarveout]) f.obtained.time]

structure DebtorReview where
  acquisition : Facts
  debtor : String
  claim : String
  knowledge : Knowledge := .unsettled
  dispositionAnalogyFits : Evidence := .unknown
  setoff : Option Setoff := none
  operation : Option Operation := none
  deriving Repr

def DebtorReview.scope (r : DebtorReview) : Guard := .all [r.acquisition.accretion,
  .check "Die relative Zuordnung betrifft dieselbe rechtsgeschäftlich erworbene Forderung und ihren Schuldner"
    (r.claim == r.acquisition.acquired.id && !r.debtor.isEmpty && r.debtor == (r.acquisition.acquired.kind.payer.getD "") &&
      (match r.acquisition.acquired.kind with | .claim _ | .secured .. => true | _ => false) &&
      (match r.acquisition.basis with | .transaction _ => true | _ => false))]

def DebtorReview.learnedBy (r : DebtorReview) (t : Tick) (atSeparateEvent : Bool := false) : Guard :=
  let refs := [debtorId]
  match r.knowledge with
  | .learned event .yes => match r.acquisition.obtained.time, event.time, event.occurred with
    | some obtained, some learned, .yes =>
      if learned < obtained then fact "Kenntnis wurde vor der konkreten Nachlasszuordnung derselben Forderung datiert" .disputed refs
      else if r.acquisition.estate.position.asOf < learned then
        gap "Erste Kenntnis ist bis zur Bewertung festgestellt" refs
      else if atSeparateEvent && learned == t then
        gap "Kenntniserlangung und Schuldnervorgang haben dieselbe Zeitmarke. Die Reihenfolge ist offen." refs
      else .check "Schuldner hat positive Kenntnis dieser Nachlasszugehörigkeit zum Vergleichszeitpunkt erlangt" (learned ≤ t)
    | _, _, state => gap "Erste positive Kenntnis dieser konkreten Zuordnung ist zeitlich festgestellt" refs state
  | .learned _ value => gap "Erste tatsächliche Kenntnis ist für diese konkrete Forderung geprüft" refs value
  | .noneThrough through .yes => if t ≤ through && through ≤ r.acquisition.estate.position.asOf then .bottom else
        gap "Das Prüfintervall für die positive Kenntnis ist zum maßgeblichen Zeitpunkt vollständig erfasst" refs
  | .noneThrough _ value => gap "Kenntnisstand ist bis zum relevanten Ereignis geprüft" refs value
  | .unsettled => gap "Positive Kenntnis des Schuldners von der Nachlasszuordnung ist geprüft" refs
  | .disputed => fact "Positive Kenntnis des Schuldners zu dieser Zuordnung ist streitig" .disputed refs

def DebtorReview.maturityBar (r : DebtorReview) (s : Setoff) : Guard :=
  let refs := [analogId, setoffRef]
  .all [before s.estateClaimMaturity s.counterclaimMatured.time "Gegenforderung wurde später als die Nachlassforderung fällig" refs,
    match s.counterclaimMatured.time, r.knowledge with
    | some t, .learned known .yes => .all [r.learnedBy t,
        before known.time (some t) "Die Fälligkeit der Gegenforderung trat erst nach Kenntniserlangung ein" refs]
    | some t, _ => r.learnedBy t
    | _, _ => gap "Fälligkeit der Gegenforderung im Verhältnis zur Kenntnis ist geklärt" refs]

def DebtorReview.setoffProtected (r : DebtorReview) (s : Setoff) : Guard :=
  let f := r.acquisition.estate
  let refs := [analogId, setoffRef]
  .all [r.scope, fact "Die entsprechende Einordnung der Beteiligten und Aufrechnungslage ist für diesen Fall belegt" r.dispositionAnalogyFits refs,
    .check "Die Gegenforderung richtet sich gegen den Vorerben in der jeweils maßgeblichen Ausgangsstellung"
      (!s.counterclaim.isEmpty && s.counterclaim != r.claim && s.counterclaimAgainst == f.holder),
    s.counterclaimAcquired.byTime "Gegenforderung tatsächlich erworben" f.position.asOf refs,
    s.counterclaimMatured.byTime "Gegenforderung tatsächlich fällig" f.position.asOf refs,
    fact "Gegenforderung und sonstige Voraussetzungen gerade dieser Aufrechnung sind geprüft" s.otherRequirements refs,
    match s.counterclaimAcquired.time with
    | some t => .deny (r.learnedBy t true)
    | none => gap "Kenntnis des Schuldners beim Erwerb der Gegenforderung ist geprüft" refs,
    .deny (r.maturityBar s)]

private def operationRefs (o : Operation) : List String :=
  [analogId, match o.kind with | .judgment => judgmentRef | _ => paymentRef] ++
  (match o.recipient with | .originalHolder => [] | .later _ .assignedAgain _ _ => [repeatedRef] | .later .. => [comparableRef])

def DebtorReview.operationProtected (r : DebtorReview) (o : Operation) : Guard :=
  let f := r.acquisition.estate
  let refs := operationRefs o
  .all [r.scope, fact "Die entsprechende Zuordnung der rechtlichen Beteiligten ist für gerade diesen Vorgang geprüft" r.dispositionAnalogyFits refs,
    .check "Schuldner, Forderung und Vorgang sind identisch zugeordnet" (o.debtor == r.debtor && o.receivable == r.claim),
    o.occurred.byTime "Leistung, Rechtsgeschäft oder Eintritt der Rechtshängigkeit ist tatsächlich festgestellt" f.position.asOf refs,
    before r.acquisition.obtained.time o.occurred.time "Schuldnervorgang folgt auf die konkrete Surrogatzuordnung" refs,
    fact "Der wirkliche Vorgang betrifft genau diese Forderung in wirksamem Umfang" o.transactionOrPendencyVerified refs,
    match o.recipient with
    | .originalHolder => .check "Gegenseite ist die Person in der bisherigen Gläubigerstellung" (o.person == f.holder)
    | .later recipient basis transfer verified => .all [
        .check "Bezeichneter weiterer Empfänger ist eine andere Person als der Vorerbe und Nacherbe"
          (recipient == o.person && !recipient.isEmpty && recipient != f.holder && recipient != f.position.nominee),
        transfer.byTime (match basis with
          | .assignedAgain => "Bezeichnete Forderung nochmals abgetreten"
          | .transferredByCourt => "Bezeichnete Forderung dem Dritten gerichtlich überwiesen"
          | .acknowledgedStatutoryTransfer => "Gesetzlicher Übergang der bezeichneten Forderung gegenüber dem Dritten anerkannt") f.position.asOf refs,
        before r.acquisition.obtained.time transfer.time "Weitere Zuordnung folgt auf die konkrete Surrogatzuordnung" refs,
        before transfer.time o.occurred.time "Schuldnervorgang folgt auf die weitere Zuordnung" refs,
        fact "Weitere Zuordnung und Beteiligte sind für die bezeichnete Alternative des § 408 genau geprüft" verified refs],
    match o.occurred.time with
    | some t => .deny (r.learnedBy t true)
    | none => gap "Maßgeblicher Kenntniszeitpunkt beim Schuldnervorgang ist festgestellt" refs,
    match o.kind with
    | .judgment => .all [o.finalJudgment.byTime "Rechtskräftiges Urteil über die Forderung ist festgestellt" f.position.asOf refs,
        before o.occurred.time o.finalJudgment.time "Rechtskraft folgt dem Eintritt der Rechtshängigkeit" refs,
        fact "Rechtskräftiges Urteil betrifft dieselbe Forderung und denselben Rechtsstreit" o.finalJudgmentAboutThisClaim refs]
    | _ => .top]

def DebtorReview.findings (r : DebtorReview) : List (Branch String) :=
  let known := r.learnedBy r.acquisition.estate.position.asOf
  [emit "2111-claim-belongs-to-estate-independently-of-debtor-notice" r.claim
    "Die rechtsgeschäftlich erworbene Forderung gehört zur Erbschaft. Ihre Zurechnung gegenüber diesem Schuldner hat eine eigene Kenntnisvoraussetzung."
    [fundsId, debtorId] r.scope r.acquisition.obtained.time,
   emit "2111-claim-affiliation-opposable-to-debtor-after-knowledge" r.debtor
    "Die Zugehörigkeit der Forderung zur Erbschaft ist dem bezeichneten Schuldner ab tatsächlicher Kenntnis entgegenhaltbar."
    [debtorId] (.all [r.scope, known]) (match r.knowledge with | .learned e _ => e.time | _ => none),
   emit "2111-claim-affiliation-yet-nonopposable-to-debtor" r.debtor
    "Der Schuldner muss die Zugehörigkeit der konkreten Forderung zur Erbschaft bis zur ersten Kenntnis nicht gegen sich gelten lassen."
    [debtorId] (.all [r.scope, .deny known])] ++
  r.setoff.elim [] (fun s => [emit "2111-406-debtor-setoff-protected" r.claim
    "Die konkret bezeichnete Gegenforderung bleibt nach der entsprechenden Anwendung des § 406 aufrechenbar."
    [analogId, setoffRef] (r.setoffProtected s)]) ++
  r.operation.elim [] (fun o => [emit "2111-407-408-debtor-operation-protected" r.claim
    "Die entsprechende Schuldnerschutzregel erfasst die ausgewiesene Leistung, das Rechtsgeschäft oder das rechtskräftig entschiedene Verfahren."
    (operationRefs o) (r.operationProtected o) o.occurred.time])

end Surrogation

namespace Disposition

inductive Consideration where
  | forValue (verified : Evidence)
  | gratuitous (verified : Evidence)
  | toSatisfyGiftPromise (promisor : String) (verified : Evidence)
  | unclear | disputed
  deriving Repr

structure Scope where
  estate : Estate
  asset : Asset
  action : String
  otherParty : String
  acquiredRight : String
  registeredRight : String := ""
  restrictionId : String := ""
  performed : Observed := {}
  undertakenAsInitialHeir : Evidence := .unknown
  dispositionOtherwiseEstablished : Evidence := .unknown
  impairsSuccessiveRightInThisExtent : Evidence := .unknown
  deriving Repr

def Scope.base (s : Scope) (refs : List String) : Guard := .all [s.estate.stage s.performed refs,
  s.asset.membership s.estate.matter s.performed.time refs,
  .check "Die dingliche Handlung ist als eigener Vorgang bezeichnet" !s.action.isEmpty,
  fact "Die dingliche Handlung wurde gerade in der Rolle des Vorerben vorgenommen" s.undertakenAsInitialHeir refs,
  fact "Tatsächliche Verfügung ist im geprüften Ausschnitt abgesehen von der Nacherbenbeschränkung rechtlich festgestellt"
    s.dispositionOtherwiseEstablished refs]

def Scope.laterEffect (s : Scope) (refs : List String) : Guard := .all [s.estate.operativeFall refs,
  before s.performed.time s.estate.fall "Die Verfügung des Vorerben liegt vor dem maßgeblichen Nacherbfall" refs,
  fact "Die Verfügung würde das Nacherbrecht in genau diesem betroffenen Umfang vereiteln oder beeinträchtigen"
    s.impairsSuccessiveRightInThisExtent refs]

inductive Approval where
  | examinedNone (verified : Evidence)
  | prior (consent : Consent)
  | otherEffectiveConsent (link : Link) (action asset person : String) (delivered : Observed)
      (legallyOverridesAtFall : Evidence)
  | unclear | disputed
  deriving Repr

def Approval.override (a : Approval) (s : Scope) : Guard :=
  let refs := [registeredId, consentRef, legacyRatificationRef]
  match a with
  | .examinedNone .yes => .bottom
  | .examinedNone e => gap "Der Zustimmungstatbestand zu dieser Verfügung ist vollständig geprüft" refs e
  | .prior c => Consent.prior (some c) s.estate s.action s.asset.id s.performed.time false refs
  | .otherEffectiveConsent link action asset person delivered verified =>
    if link == s.estate.matter.link && action == s.action && asset == s.asset.id && person == s.estate.position.nominee then
      .all [delivered.byTime "Bezeichnete sonstige Zustimmung ist tatsächlich abgegeben und rechtlich zugegangen" s.estate.position.asOf refs,
        fact "Die Zustimmung beseitigt nach rechtlicher Prüfung diese Beschränkung für die Verfügung beim Nacherbfall"
          verified refs]
    else gap "Zustimmung betrifft dieselbe Verfügung, den Gegenstand und den zustimmungsberechtigten Nacherben" refs
  | .unclear => gap "Eine mögliche wirksame Zustimmung zu dieser Verfügung ist geprüft" refs
  | .disputed => fact "Zustimmung zur bezeichneten Verfügung ist streitig" .disputed refs

structure MovableReliance where
  acquisition : MovablesTitle.Context
  acquiredRight : String
  completed : AvoidanceGrounds.Observation
  exceptions : MovablesTitle.Exceptions935
  acquisitionOtherwiseComplete : Evidence := .unknown
  knowsLimitation : Evidence := .unknown
  grosslyNegligentAboutLimitation : Evidence := .unknown
  deriving Repr

structure ShipReliance where
  link : Link
  register : String
  asset : String
  action : String
  acquirer : String
  registeredRight : String
  restrictionId : String
  protectedHeir : String
  qualifiesSchRG16 : Evidence := .unknown
  acquisitionOtherwiseComplete : Evidence := .unknown
  registrationRequired : Evidence := .unknown
  filing : Observed := {}
  agreement : Observed := {}
  knowledgeAt : Option Tick := none
  knowsRestriction : Evidence := .unknown
  visibleRestrictionAtCompletion : Evidence := .unknown
  deriving Repr

inductive Protection where
  | ruledOut (verified : Evidence)
  | land (review : LandRegisterPresumptions.RestrictionCase)
  | movable (review : MovableReliance)
  | ship (review : ShipReliance)
  | unclear | disputed
  deriving Repr

private def landParcel (a : AssetKind) : Option String := match a with
  | .parcel id | .landRight id | .secured .mortgageClaim id _ | .secured .landCharge id _ | .secured .annuityCharge id _ => some id
  | _ => none

private def shipRegister (a : AssetKind) : Option String := match a with
  | .registeredShip id | .registeredShipUnderConstruction id | .secured .shipMortgageClaim id _ => some id
  | _ => none

def landProtection (r : LandRegisterPresumptions.RestrictionCase) (s : Scope) : Guard :=
  let u := r.acquisition.reliance
  let refs := [faithId, LandRegisterPresumptions.restrictionSource, LandRegisterPresumptions.clockSource]
  match landParcel s.asset.kind with
  | some parcel =>
    if r.restriction == .restriction parcel s.registeredRight s.restrictionId s.estate.position.nominee &&
        u.id == s.action && u.person == s.otherParty && u.book.state.enteredHolder == some s.estate.holder &&
        (some u.completion.atTime == s.performed.time) && u.asOf == s.estate.position.asOf &&
        r.acquisition.acquired.id == s.acquiredRight then
      let legal := r.inScope
      let clock := (r.acquisition.timing.clock u).established
      if !legal.established then
        .any [legal, gap "Voraussetzungen des Grundbuchschutzes für die konkret bezeichnete Beschränkung sind geklärt" refs]
      else if r.visible.established then .bottom
      else if clock.established then (LandRegisterPresumptions.hiddenRestrictionRule r).guard
      else .any [clock, gap "Für den Grundbuchschutz liegt ein zugeordneter Kenntniszeitpunkt vor" refs]
    else gap "Grundbuchbefund betrifft dieselbe Verfügung, das eingetragene Recht, den Erwerber und die Beschränkung für diesen Nacherben" refs
  | none => gap "Der geprüfte Gegenstand ist genau einer für den Grundbuchschutz erfassten Rechtsposition zugeordnet" refs

def MovableReliance.protection (r : MovableReliance) (s : Scope) : Guard :=
  let c := r.acquisition
  let refs := [faithId, MovablesTitle.knowledgeSource, MovablesTitle.lossOwnerSource, MovablesTitle.lossPossessorSource,
    MovablesTitle.cashSource, MovablesTitle.auctionSource]
  if c.id == s.action && c.object.key.thing == s.asset.id && c.object.key.share.getD "ganz" == s.asset.extent &&
      c.seller == s.estate.holder && c.buyer == s.otherParty && c.asOf.tick? == some s.estate.position.asOf &&
      r.acquiredRight == s.acquiredRight && !r.acquiredRight.isEmpty &&
      (r.completed.when?.bind (·.tick?)) == s.performed.time &&
      (s.asset.kind == .movable || s.asset.kind == .securityPaper) then
    .all [c.guard, r.completed.seen c.asOf "Erwerbsvorgang beim Verkehrsschutz ist zeitlich festgestellt" refs,
      fact "Rechtsgeschäftlicher Erwerbsweg und sonstige Voraussetzungen des Schutzes sind gesondert rechtlich geprüft"
        r.acquisitionOtherwiseComplete refs,
      .deny (fact "Erwerber kannte die maßgebliche Beschränkung beim einschlägigen Erwerbsvorgang" r.knowsLimitation refs),
      .deny (fact "Beschränkung blieb dem Erwerber in diesem Zeitpunkt infolge grober Fahrlässigkeit unbekannt"
        r.grosslyNegligentAboutLimitation refs),
      MovablesTitle.clear935 c r.completed r.exceptions]
  else gap "Bewegliche Sache, Anteil, Rechtserwerb und Beteiligte des Verkehrsschutzes sind derselben konkreten Verfügung zugeordnet" refs

def ShipReliance.knowledgeClock (r : ShipReliance) (s : Scope) : Guard :=
  let refs := [faithId]
  match r.registrationRequired with
  | .yes => .all [r.filing.byTime "Maßgeblicher Antrag beim Schiffsregister wurde tatsächlich gestellt" s.estate.position.asOf refs,
      r.agreement.byTime "Maßgebliche dingliche Einigung ist festgestellt" s.estate.position.asOf refs,
      match r.filing.time, r.agreement.time, r.knowledgeAt, s.performed.time with
      | some filed, some agreed, some knownAt, some completion =>
        .check "Eintragungsantrag oder spätere Einigung bestimmt den Kenntniszeitpunkt beim Erwerb"
          (max filed agreed == knownAt && knownAt ≤ completion)
      | _, _, _, _ => gap "Antrags-, Einigungs- und Kenntniszeitpunkte im Schiffsregisterfall sind abgeglichen" refs]
  | .no => match r.knowledgeAt, s.performed.time with
    | some knownAt, some completion => .check "Ohne Eintragungspflicht ist der maßgebliche Erwerbszeitpunkt erfasst" (knownAt == completion)
    | _, _ => gap "Kenntnis zum maßgeblichen Erwerbszeitpunkt ist bestimmt" refs
  | value => gap "Erfordernis einer Eintragung für den einschlägigen Erwerb ist geprüft" refs value

def ShipReliance.protection (r : ShipReliance) (s : Scope) : Guard :=
  let refs := [faithId]
  if r.link == s.estate.matter.link && some r.register == shipRegister s.asset.kind && !r.register.isEmpty &&
      r.asset == s.asset.id && r.action == s.action && r.acquirer == s.otherParty && r.registeredRight == s.registeredRight &&
      r.restrictionId == s.restrictionId && r.protectedHeir == s.estate.position.nominee then
    let clock := r.knowledgeClock s
    .all [fact "§ 16 SchRG erfasst das eingetragene Recht und die konkrete rechtsgeschäftliche Erwerbsform" r.qualifiesSchRG16 refs,
      fact "Andere Voraussetzungen des Schiffsrechtserwerbs sind in diesem Umfang geprüft" r.acquisitionOtherwiseComplete refs,
      .deny (fact "Die maßgebliche Beschränkung war bei Vollendung dieses Erwerbs aus dem Schiffsregister ersichtlich"
        r.visibleRestrictionAtCompletion refs),
      if clock.established then .deny (fact "Erwerber kannte die Beschränkung zum einschlägigen Kenntniszeitpunkt" r.knowsRestriction refs)
      else .any [clock, gap "Für den Schiffsregisterschutz liegt ein zugeordneter Kenntniszeitpunkt vor" refs]]
  else gap "Schiffsregisterakte und konkrete Verfügung betreffen dasselbe Register, Recht und beschränkte Erwerbsgeschäft" refs

def Protection.preserves (p : Protection) (s : Scope) : Guard := match p with
  | .ruledOut .yes => .bottom
  | .ruledOut e => gap "Verkehrsschutz für diesen konkreten Erwerb ist rechtlich ausgeschlossen oder anderweitig geprüft" [faithId] e
  | .land review => landProtection review s
  | .movable review => review.protection s
  | .ship review => review.protection s
  | .unclear => gap "Anwendbare Verkehrsschutzregel und ihre Voraussetzungen sind für diese Verfügung geprüft" [faithId]
  | .disputed => fact "Anwendung des Verkehrsschutzes auf den bezeichneten Rechtserwerb ist streitig" .disputed [faithId]

structure Facts where
  scope : Scope
  consideration : Consideration := .unclear
  qualifiesAsGiftForException : Evidence := .unknown
  moralDuty : Evidence := .unknown
  decency : Evidence := .unknown
  registeredExemption : Option Exemption := none
  capitalExemption : Option Exemption := none
  approval : Approval := .unclear
  protection : Protection := .unclear
  deriving Repr

def Facts.securityAnalogy (f : Facts) : Guard :=
  let s := f.scope
  .all [s.base [otherSecurityId], fact "Die andere Verfügung betrifft eine in § 2114 genannte Rechtsposition"
      s.asset.kind.isSecured [otherSecurityId],
    .deny (Exemption.within f.capitalExemption s.estate .capitalAdministration s.action s.performed.time)]

def Facts.registeredCandidate (f : Facts) : Guard :=
  let s := f.scope
  .all [s.base [registeredId],
    .any [fact "Die Verfügung betrifft unmittelbar ein in § 2113 Abs. 1 bezeichnetes Grundstück, Recht, Schiff oder Schiffsbauwerk"
      s.asset.kind.isRegistered [registeredId], f.securityAnalogy],
    .deny (Exemption.within f.registeredExemption s.estate .registeredProperty s.action s.performed.time)]

def Facts.giftCandidate (f : Facts) : Guard :=
  let s := f.scope
  .all [s.base [giftsId],
    match f.consideration with
    | .forValue .yes => .bottom
    | .forValue value => gap "Entgeltlichkeit und fehlender Bezug zu einem Schenkungsversprechen sind festgestellt" [giftsId] value
    | .gratuitous value => fact "Die konkrete Verfügung erfolgt unentgeltlich" value [giftsId]
    | .toSatisfyGiftPromise promisor value => .all [
        .check "Das Schenkungsversprechen stammt vom Vorerben" (promisor == s.estate.holder),
        fact "Diese Verfügung erfüllt gerade das bezeichnete Schenkungsversprechen" value [giftsId]]
    | .unclear => gap "Entgeltlichkeit oder der konkrete Bezug auf ein Schenkungsversprechen ist geprüft" [giftsId]
    | .disputed => fact "Unentgeltlichkeit oder Bezug auf ein Schenkungsversprechen ist streitig" .disputed [giftsId]]

def Facts.ethicalException (f : Facts) : Guard := .all [f.giftCandidate,
  fact "Die unentgeltliche Handlung ist die für die Ausnahme einschlägige Schenkung in diesem Umfang" f.qualifiesAsGiftForException [ethicalId],
  .any [fact "Diese Schenkung entspricht einer sittlichen Pflicht" f.moralDuty [ethicalId],
    fact "Diese Schenkung entspricht auf den Anstand zu nehmender Rücksicht" f.decency [ethicalId]]]

def Facts.registeredAtFall (f : Facts) : Guard := .all [f.registeredCandidate, f.scope.laterEffect [registeredId]]

def Facts.giftAtFall (f : Facts) : Guard := .all [f.giftCandidate, .deny f.ethicalException, f.scope.laterEffect [giftsId]]

def Facts.thirdPartyProtected (f : Facts) : Guard := .all [
  .any [f.registeredAtFall, f.giftAtFall], f.protection.preserves f.scope]

def Facts.ineffectiveAtFall (f : Facts) (forGift : Bool) : Guard :=
  .all [if forGift then f.giftAtFall else f.registeredAtFall,
    .deny (f.approval.override f.scope), .deny (f.protection.preserves f.scope)]

def Facts.unrestrictedPower (f : Facts) : Guard := .all [f.scope.base [powerId],
  .any [.all [.deny f.registeredCandidate, .deny (.all [f.giftCandidate, .deny f.ethicalException])], f.approval.override f.scope]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let s := f.scope
  let acquired := s.estate.fall
  [emit "2112-initial-heir-disposition-powers-apply-subject-to-statutory-limits" s.asset.id
     "Die Verfügung betrifft die Rechtsmacht des Vorerben. Die besonderen Beschränkungen werden für den konkreten Vorgang gesondert ausgewertet."
     [powerId] (s.base [powerId]) s.performed.time,
   emit "2112-disposition-power-without-selected-2113-limits" s.asset.id
     "Für die betrachtete Handlung greifen die hier geprüften Verfügungsbeschränkungen zu Lasten des Nacherben nicht ein."
     [powerId, registeredId, giftsId] f.unrestrictedPower s.performed.time,
   emit "2114-other-secured-right-disposition-subject-to-2113" s.asset.id
     "Die andere Verfügung über die bezeichnete Sicherungsposition fällt unter die entsprechende Regel des § 2113."
     [otherSecurityId] f.securityAnalogy s.performed.time,
   emit "2113-registered-disposition-ineffective-on-successive-fall" s.asset.id
     "Beim maßgeblichen Nacherbfall ist die registrierte Verfügung insoweit unwirksam, als sie das bezeichnete Nacherbrecht vereitelt oder beeinträchtigt."
     [registeredId, exemptionRef, faithId] (f.ineffectiveAtFall false) acquired,
   emit "2113-gift-disposition-ineffective-on-successive-fall" s.asset.id
     "Die unentgeltliche Verfügung oder die Erfüllung des Schenkungsversprechens ist beim Nacherbfall im betroffenen Umfang unwirksam."
     [giftsId, ethicalId, faithId] (f.ineffectiveAtFall true) acquired,
   emit "2113-gift-exception-moral-duty-or-decency" s.asset.id
     "Die Schenkung fällt für den erfassten Umfang unter die Ausnahme der sittlichen Pflicht oder Anstandsrücksicht."
     [ethicalId] f.ethicalException s.performed.time,
   emit "2113-protected-derivation-despite-successive-heir-limitation" s.otherParty
     "Der konkret geprüfte Verkehrsschutz schließt die Wirkung der Beschränkung gegenüber diesem Erwerber aus."
     [faithId] f.thirdPartyProtected acquired]

end Disposition

namespace SecuredCapital

inductive RequestKind where
  | termination | collect | principalPayment | principalDeposit | unclear | disputed
  deriving Repr, BEq

structure Facts where
  estate : Estate
  position : Asset
  request : String
  payer : String
  kind : RequestKind
  made : Observed
  requestOtherwiseSatisfiesRequirements : Evidence := .unknown
  duePrincipal : Evidence := .unknown
  depositForHolderAndSuccessor : Evidence := .unknown
  consent : Option Consent := none
  exemption : Option Exemption := none
  deriving Repr

def Facts.kindIs (f : Facts) (kind : RequestKind) (refs : List String) : Guard :=
  fact "Geprüfter Vorgang ist der bezeichnete Kündigungs- oder Einziehungsweg" (match f.kind with
    | .unclear => .unknown | .disputed => .disputed | chosen => if chosen == kind then .yes else .no) refs

def Facts.power (f : Facts) : Guard :=
  let refs := [collectId]
  .all [f.estate.stage f.made refs, f.position.membership f.estate.matter f.made.time refs,
    fact "Nachlassrecht ist Hypothekenforderung, Grundschuld, Rentenschuld oder Schiffshypothekenforderung"
      f.position.kind.isSecured refs,
    .check "Bezeichneter Vorgang betrifft genau die an diesem Nachlassrecht beteiligte zahlungspflichtige Seite"
      (!f.request.isEmpty && !f.payer.isEmpty && f.position.kind.payer == some f.payer),
    fact "Bedingungen und Adressat der Kündigung oder Einziehung sind im erfassten Umfang materiell und verfahrensrechtlich eingeordnet"
      f.requestOtherwiseSatisfiesRequirements refs]

def Facts.restrictedCapital (f : Facts) (kind : RequestKind) (refs : List String) : Guard := .all [f.power, f.kindIs kind refs,
  fact "Die geprüfte Leistung betrifft fälliges Kapital gerade dieses Nachlassrechts" f.duePrincipal refs,
  .deny (Exemption.within f.exemption f.estate .capitalAdministration f.request f.made.time)]

def Facts.paymentWithConsent (f : Facts) : Guard := .all [
  f.restrictedCapital .principalPayment [payId],
  Consent.prior f.consent f.estate f.request f.position.id f.made.time true [payId, consentRef]]

def Facts.depositForBoth (f : Facts) : Guard := .all [f.restrictedCapital .principalDeposit [depositMoneyId],
  fact "Kapital soll für den Vorerben und den Nacherben als die beiden konkret bezeichneten Berechtigten hinterlegt werden"
    f.depositForHolderAndSuccessor [depositMoneyId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let s := f.position.id
  let time := f.made.time
  let capital := f.restrictedCapital .principalPayment [payId]
  [emit "2114-initial-heir-may-terminate-secured-claim" s
    "Die Kündigung des bezeichneten Nachlassrechts steht in diesem Umfang dem Vorerben zu."
    [collectId] (.all [f.power, f.kindIs .termination [collectId]]) time,
   emit "2114-initial-heir-may-collect-secured-claim" s
    "Die Befugnis zur Einziehung des bezeichneten Nachlassrechts steht dem Vorerben zu. Die Voraussetzungen für Kapitalzahlungen werden gesondert beurteilt."
    [collectId] (.all [f.power, .any [f.kindIs .collect [collectId], f.kindIs .principalPayment [collectId],
       f.kindIs .principalDeposit [collectId]]]) time,
   emit "2114-direct-capital-payment-path-requires-presented-consent" s
    "Der Vorerbe kann Kapitalzahlung an sich nur nach Beibringung der Einwilligung des Nacherben verlangen."
    [payId] capital time,
   emit "2114-consent-produced-for-payment-to-initial-heir" s
    "Für die geprüfte Kapitalzahlung an den Vorerben ist die einschlägige Einwilligung des Nacherben beigebracht."
    [payId, consentRef] f.paymentWithConsent time,
   emit "2114-capital-may-be-demanded-for-deposit-for-both" s
    "Die für den Vorerben und Nacherben bestimmte Kapitalhinterlegung kann in diesem Umfang verlangt werden."
    [depositMoneyId] f.depositForBoth time,
   emit "2114-specific-exemption-from-capital-restriction" s
    "Die konkret nachgewiesene Befreiung erfasst diese besondere Kapitalbeschränkung."
    [exemptionRef, payId, depositMoneyId] (.all [f.power, .any [f.kindIs .principalPayment [payId], f.kindIs .principalDeposit [depositMoneyId]],
      Exemption.within f.exemption f.estate .capitalAdministration f.request f.made.time]) time]

end SecuredCapital

namespace Enforcement

inductive Mode where
  | enforcement | attachmentExecution | insolvencyAdministrator | other | unclear | disputed
  deriving Repr

inductive Basis where
  | estateClaim (claim creditor : String) (verified : Evidence)
  | assetRight (right subject : String) (existsForClaim : Evidence) (effectiveAgainstSuccessorAtFall : Evidence)
  | onlyInitialHeirsPrivateLiability (verified : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  estate : Estate
  asset : Asset
  act : String
  appliedBasis : String
  effected : Observed
  mode : Mode
  actuallyDisposedInIdentifiedProcedure : Evidence := .unknown
  basis : Basis := .unclear
  affectsSuccessiveRightAtFall : Evidence := .unknown
  deriving Repr

def Facts.executed (f : Facts) : Guard :=
  let refs := [enforcementId]
  .all [f.estate.stage f.effected refs, f.asset.membership f.estate.matter f.effected.time refs,
    .check "Die Verfügung im konkreten Verfahren und der geltend gemachte Rechtsgrund sind bezeichnet"
      (!f.act.isEmpty && !f.appliedBasis.isEmpty),
    fact "Verfügung erfolgt im Wege der Zwangsvollstreckung, Arrestvollziehung oder durch den Insolvenzverwalter"
      (match f.mode with
      | .enforcement | .attachmentExecution | .insolvencyAdministrator => .yes
      | .other => .no | .unclear => .unknown | .disputed => .disputed) refs,
    fact "Die konkrete Verfügung wurde im ausgewiesenen Verfahren von der zuständigen Stelle tatsächlich vorgenommen"
      f.actuallyDisposedInIdentifiedProcedure refs]

def Facts.estateDebt (f : Facts) : Guard := match f.basis with
  | .estateClaim claim creditor verified =>
    if f.appliedBasis == claim && !creditor.isEmpty then
      fact "Geltend gemacht wird genau der ausgewiesene Anspruch eines Nachlassgläubigers" verified [legacyDebtId]
    else gap "Rechtsgrundakte und durchgesetzter konkreter Anspruch gehören zu demselben Vorgang" [legacyDebtId] verified
  | .assetRight .. => .bottom
  | .onlyInitialHeirsPrivateLiability .yes => .bottom
  | .onlyInitialHeirsPrivateLiability checked => gap "Ausschließliche Durchsetzung einer privaten Verbindlichkeit des Vorerben ist geprüft"
      [legacyDebtId] checked
  | .unclear => gap "Geltendmachung eines Anspruchs eines Nachlassgläubigers ist geprüft" [legacyDebtId]
  | .disputed => fact "Durchsetzung gerade einer Nachlassgläubigerforderung ist streitig" .disputed [legacyDebtId]

def Facts.enforceableAgainstSuccessor (f : Facts) : Guard := match f.basis with
  | .assetRight right subject existing effective =>
    if f.appliedBasis == right && subject == f.asset.id then
      .all [fact "Gerade das am Erbschaftsgegenstand bestehende Recht wird geltend gemacht" existing [enforceableRightId],
        fact "Dieses Recht wäre beim Eintritt des Nacherbfalls dem Nacherben gegenüber wirksam" effective [enforceableRightId]]
    else gap "Recht am Gegenstand und Vollstreckungsgegenstand gehören demselben erfassten Vorgang an" [enforceableRightId] effective
  | .estateClaim .. => .bottom
  | .onlyInitialHeirsPrivateLiability .yes => .bottom
  | .onlyInitialHeirsPrivateLiability checked => gap "Ausschluss eines geltend gemachten Rechts am Erbschaftsgegenstand ist geprüft"
      [enforceableRightId] checked
  | .unclear => gap "Bestehen und Wirkung des geltend gemachten Rechts am Erbschaftsgegenstand sind geprüft" [enforceableRightId]
  | .disputed => fact "Bestehen oder Wirkung des Rechts am Erbschaftsgegenstand ist streitig" .disputed [enforceableRightId]

def Facts.ineffective (f : Facts) : Guard := .all [f.executed, f.estate.operativeFall [enforcementId],
  before f.effected.time f.estate.fall "Die tatsächliche Verfügung im Verfahren liegt vor dem Nacherbfall" [enforcementId],
  fact "Verfügung beeinträchtigt oder vereitelt das Nacherbrecht in genau diesem betroffenen Umfang"
    f.affectsSuccessiveRightAtFall [enforcementId],
  .deny (.any [f.estateDebt, f.enforceableAgainstSuccessor])]

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2115-disposition-in-enforcement-attachment-or-insolvency-ineffective-on-fall" f.asset.id
     "Die tatsächliche Verfügung im Verfahren ist beim Nacherbfall insoweit unwirksam, als sie das bezeichnete Nacherbrecht beeinträchtigt."
     [enforcementId, legacyDebtId, enforceableRightId] f.ineffective f.estate.fall,
   emit "2115-unrestricted-as-to-estate-creditors-asserted-claim" f.appliedBasis
     "Die Verfügung ist im Anwendungsbereich des § 2115 wegen des geltend gemachten Nachlassgläubigeranspruchs unbeschränkt wirksam."
     [legacyDebtId] (.all [f.executed, f.estateDebt]) f.effected.time,
   emit "2115-unrestricted-as-to-right-effective-against-successive-heir" f.appliedBasis
     "Die Verfügung ist im Anwendungsbereich des § 2115 wegen des gegenüber dem Nacherben wirksamen geltend gemachten Gegenstandsrechts unbeschränkt wirksam."
     [enforceableRightId] (.all [f.executed, f.enforceableAgainstSuccessor]) f.effected.time]

end Enforcement

namespace Custody

inductive CouponKind where
  | interest | annuity | dividend
  deriving Repr

inductive Form where
  | bearer | orderWithBlankEndorsement (legallyEffective : Evidence) | otherOrder
  | coupon (kind : CouponKind) | other | unclear | disputed
  deriving Repr

inductive Issuer where
  | federation (id : String) | state (id : String) | privateIssuer | unclear | disputed
  deriving Repr

structure Paper where
  asset : Asset
  form : Form
  classification : Objects.Classification
  issuer : Issuer := .unclear
  renewalSlips : List String := []
  renewalSlipsComplete : Evidence := .unknown
  deriving Repr

def Paper.consumable (p : Paper) : Guard :=
  if p.classification.subject == p.asset.id then
    .any ((Objects.classify p.classification).filterMap fun branch =>
      if branch.outcome == .consumable then some branch.guard else none)
  else gap "Einstufung der Verbrauchbarkeit betrifft gerade dieses Papier" [bearerDepositRef, couponsId]

def Paper.bearerType (p : Paper) : Guard := match p.form with
  | .bearer => .top
  | .orderWithBlankEndorsement verified => fact "Orderpapier ist wirksam mit Blankoindossament versehen"
      verified [orderPaperId]
  | .otherOrder | .coupon _ | .other => .bottom
  | .unclear => gap "Inhaberpapier oder gleichgestelltes Orderpapier ist konkret eingeordnet" [custodyId, orderPaperId]
  | .disputed => fact "Qualifikation des bezeichneten Wertpapiers ist streitig" .disputed [custodyId, orderPaperId]

def Paper.exclude (p : Paper) : Guard := .any [
  fact "Geprüfter Gegenstand ist ein Zins-, Renten- oder Gewinnanteilschein"
    (match p.form with | .coupon _ => .yes | .unclear => .unknown | .disputed => .disputed | _ => .no) [couponsId],
  .all [p.bearerType, p.consumable]]

def Paper.publicIssuer (p : Paper) : Guard := match p.issuer with
  | .federation id | .state id => .check "Bund oder ausstellendes Land sind konkret bezeichnet" !id.isEmpty
  | .privateIssuer => .bottom
  | .unclear => gap "Aussteller ist Bund oder bezeichnetes Land" [bookDebtId]
  | .disputed => fact "Art des Ausstellers ist streitig" .disputed [bookDebtId]

structure Demand where
  link : Link
  id : String
  paper : String
  holder : String
  demanding : String
  received : Observed := {}
  validForThisPaper : Evidence := .unknown
  deriving Repr

inductive Arrangement where
  | actualDeposit (place : String) (placedRenewalSlips : List String)
  | registrationInName (registeredHolder : String)
  | bookDebtConversion (owingPublicIssuer : String)
  deriving Repr

structure Record where
  link : Link
  paper : String
  holder : String
  act : String
  form : Arrangement
  completed : Observed := {}
  qualifiedAndEffective : Evidence := .unknown
  remainsAtAssessment : Evidence := .unknown
  consentRestrictionInForce : Evidence := .unknown
  substitutionOfWholeDutyEstablished : Evidence := .unknown
  deriving Repr

inductive ArrangementFile where
  | documented (record : Record)
  | examinedNone (verified : Evidence)
  | unclear | disputed
  deriving Repr

inductive Authorization where
  | noConsent (verified : Evidence)
  | prior (consent : Consent)
  | subsequent (consent : Consent) (legallyEffective : Evidence)
  | unclear | disputed
  deriving Repr

structure RestrictionSnapshot where
  atTime : Tick
  paperFromEstateAtTime : Evidence
  arrangement : ArrangementFile
  deriving Repr

structure PaperDisposition where
  link : Link
  id : String
  paper : String
  holder : String
  undertaken : Observed := {}
  relevantDispositionOverPaper : Evidence := .unknown
  permission : Authorization := .unclear
  restrictionAtDisposition : Option RestrictionSnapshot := none
  deriving Repr

structure Facts where
  estate : Estate
  paper : Paper
  assessmentAt : Tick
  possibleRegistrationInName : Evidence := .unknown
  possibleConversionToBookDebt : Evidence := .unknown
  demand : Option Demand := none
  exemption : Option Exemption := none
  arrangement : ArrangementFile := .unclear
  disposition : Option PaperDisposition := none
  deriving Repr

def Facts.paperScope (f : Facts) : Guard := .all [f.estate.atAct f.assessmentAt [custodyId],
  f.paper.asset.membership f.estate.matter (some f.assessmentAt) [custodyId],
  fact "Prüfgegenstand ist das bezeichnete Wertpapier im ausgewiesenen Nachlassbestand"
    (match f.paper.asset.kind with | .securityPaper => .yes | .unclear => .unknown | .disputed => .disputed | _ => .no) [custodyId]]

def Facts.restrictedPaper (f : Facts) : Guard := .all [f.paperScope, f.paper.bearerType, .deny f.paper.exclude,
  .deny (Exemption.within f.exemption f.estate .paperCustody f.paper.asset.id (some f.assessmentAt))]

def Facts.qualifiedDemand (f : Facts) : Guard :=
  let refs := [custodyId]
  match f.demand with
  | some d =>
    if d.link == f.estate.matter.link && d.paper == f.paper.asset.id && d.holder == f.estate.holder &&
        d.demanding == f.estate.position.nominee then
      .all [.check "Hinterlegungsverlangen ist konkret bezeichnet" !d.id.isEmpty,
        d.received.byTime "Berechtigtes Verlangen des Nacherben ging dem Vorerben tatsächlich zu" f.assessmentAt refs,
        fact "Verlangen erfasst dieses Papier und ist in diesem Umfang rechtlich wirksam" d.validForThisPaper refs]
    else gap "Hinterlegungsverlangen ist demselben Papier und den beiden Beteiligten zugeordnet" refs
  | none => gap "Berechtigtes Hinterlegungsverlangen für dieses Papier ist geprüft" refs

def Facts.depositObligation (f : Facts) : Guard := .all [f.restrictedPaper, f.qualifiedDemand]

def Facts.nameOption (f : Facts) : Guard := .all [f.restrictedPaper,
  fact "Dieses Papier kann rechtlich auf den Namen des Vorerben mit der gesetzlichen Verfügungsbeschränkung umgeschrieben werden"
    f.possibleRegistrationInName [registeredPaperId]]

def Facts.bookOption (f : Facts) : Guard := .all [f.restrictedPaper, f.paper.publicIssuer,
  fact "Dieses Papier kann beim bezeichneten öffentlich-rechtlichen Aussteller in eine gesperrte Buchforderung umgewandelt werden"
    f.possibleConversionToBookDebt [bookDebtId]]

def Facts.arrangementAt (f : Facts) (t : Tick) (file : ArrangementFile) (predicate : Record → Guard) : Guard :=
  match file with
  | .documented r =>
    if r.link == f.estate.matter.link && r.paper == f.paper.asset.id && r.holder == f.estate.holder then
      .all [.check "Sicherungsmaßnahme ist als eigener Vorgang bezeichnet" !r.act.isEmpty,
        r.completed.byTime "Die gesperrte Sicherungsmaßnahme ist tatsächlich vollzogen" t [custodyId],
        fact "Die konkret bezeichnete Maßnahme ist in der erfassten Rechtsform wirksam" r.qualifiedAndEffective [custodyId],
        fact "Die konkret bezeichnete Sicherungsmaßnahme besteht zum Prüfzeitpunkt fort" r.remainsAtAssessment [custodyId],
        fact "Herausgabe oder Verfügung ist nach der konkret gewählten Sicherungsform an die Zustimmung des Nacherben gebunden"
          r.consentRestrictionInForce [custodyId, consentPaperId], predicate r]
    else gap "Sicherungsakte betrifft genau dasselbe Papier und denselben Vorerben" [custodyId]
  | .examinedNone .yes => .bottom
  | .examinedNone e => gap "Vollständige Sicherungsakte ist für das konkret bezeichnete Papier geprüft" [custodyId] e
  | .unclear => gap "Tatsächlich vollzogene gesperrte Sicherungsform für dieses Papier ist geprüft" [custodyId]
  | .disputed => fact "Tatsächlich vollzogene gesperrte Sicherungsform für dieses Papier ist streitig" .disputed [custodyId]

def Facts.arrangementChecked (f : Facts) (predicate : Record → Guard) : Guard :=
  f.arrangementAt f.assessmentAt f.arrangement predicate

def Facts.arrangementMatches (f : Facts) (r : Record) (deposit : Bool) : Guard :=
  match r.form with
  | .actualDeposit place _ => .check "Für diesen Zweig ist Hinterlegung bei einer bezeichneten Stelle festgestellt"
      (deposit && !place.isEmpty)
  | .registrationInName person => .check "Gesperrte Registrierung steht auf dem Namen dieses Vorerben"
      (!deposit && person == f.estate.holder)
  | .bookDebtConversion issuer =>
    if deposit then .bottom else match f.paper.issuer with
    | .federation expected | .state expected =>
      .check "Buchforderung besteht gegen gerade den ausstellenden Bund oder das ausstellende Land"
        (!issuer.isEmpty && issuer == expected)
    | .privateIssuer => .bottom
    | .unclear => gap "Öffentlicher Aussteller des in eine Buchforderung umgewandelten Papiers ist geprüft" [bookDebtId]
    | .disputed => fact "Öffentlicher Aussteller des in eine Buchforderung umgewandelten Papiers ist streitig"
        .disputed [bookDebtId]

def Facts.lockedDeposit (f : Facts) : Guard := .all [f.paperScope, f.arrangementChecked fun r => match r.form with
  | .actualDeposit place _ => .check "Hinterlegungsstelle ist bezeichnet" !place.isEmpty
  | _ => .bottom]

def Facts.completedDeposit (f : Facts) : Guard := .all [f.lockedDeposit,
  f.arrangementChecked fun r => match r.form with
    | .actualDeposit _ slips => .all [
        fact "Die zu diesem Papier gehörenden Erneuerungsscheine sind vollständig geprüft" f.paper.renewalSlipsComplete [custodyId],
        .check "Die Hinterlegung erfasst alle konkret zugehörigen Erneuerungsscheine"
          (f.paper.renewalSlips.all slips.contains)]
    | _ => .bottom]

def Facts.completedRegistration (f : Facts) : Guard := .all [f.nameOption, f.arrangementChecked fun r => match r.form with
  | .registrationInName person => .check "Gesperrte Registrierung steht auf dem Namen dieses Vorerben" (person == f.estate.holder)
  | _ => .bottom]

def Facts.completedConversion (f : Facts) : Guard := .all [f.bookOption, f.arrangementChecked fun r => match r.form, f.paper.issuer with
  | .bookDebtConversion issuer, .federation expected | .bookDebtConversion issuer, .state expected =>
    .check "Buchforderung besteht gegen gerade den ausstellenden Bund oder das ausstellende Land" (issuer == expected)
  | _, _ => .bottom]

def Facts.alternativeSatisfiesDuty (f : Facts) : Guard := .all [
  .any [f.completedRegistration, f.completedConversion], f.arrangementChecked fun r =>
    fact "Sicherungsalternative erfüllt die Hinterlegungspflicht im ganzen einschlägigen Umfang"
      r.substitutionOfWholeDutyEstablished [registeredPaperId, bookDebtId]]

def Facts.stillOwesDeposit (f : Facts) : Guard := .all [f.depositObligation,
  .deny (.any [f.completedDeposit, f.alternativeSatisfiesDuty])]

def Facts.authorizedDisposition (f : Facts) (d : PaperDisposition) : Guard :=
  let refs := [consentPaperId, registeredPaperId, bookDebtId]
  match d.permission with
  | .noConsent .yes => .bottom
  | .noConsent e => gap "Zustimmung zur bezeichneten Verfügung ist vollständig geprüft" refs e
  | .prior c => Consent.prior (some c) f.estate d.id f.paper.asset.id d.undertaken.time false refs
  | .subsequent c legal =>
    if c.link == f.estate.matter.link && c.identifier == d.id && c.asset == f.paper.asset.id && c.actor == f.estate.position.nominee then
      .all [c.event.byTime "Nachträgliche Zustimmung ist tatsächlich zugegangen" f.assessmentAt refs,
        before d.undertaken.time c.event.time "Nachträgliche Zustimmung folgt gerade auf diese Verfügung" refs,
        fact "Diese nachträgliche Zustimmung erfasst die bezeichnete Verfügung im geprüften Umfang" c.qualifiesInThisScope refs,
        fact "Die bezeichnete nachträgliche Zustimmung ist nach rechtlicher Prüfung wirksam" legal (legacyRatificationRef :: refs)]
    else gap "Nachträgliche Zustimmung betrifft dieselbe Verfügung und denselben zustimmungsberechtigten Nacherben" refs
  | .unclear => gap "Vorherige oder nachträgliche Zustimmung zur konkreten Verfügung ist geklärt" refs
  | .disputed => fact "Zustimmung zur konkreten Verfügung ist streitig" .disputed refs

def Facts.restrictionForAct (f : Facts) (d : PaperDisposition) (deposit : Bool) (refs : List String) : Guard :=
  match d.undertaken.time, d.restrictionAtDisposition with
  | some t, some snapshot =>
    if snapshot.atTime == t then .all [f.estate.atAct t refs, f.paper.asset.identified f.estate.matter,
      fact "Die erfasste Papier- oder Buchposition gehörte im Zeitpunkt der Verfügung zum Nachlass"
        snapshot.paperFromEstateAtTime refs,
      f.arrangementAt t snapshot.arrangement fun r => .all [
        f.arrangementMatches r deposit,
        before r.completed.time (some t) "Verfügung erfolgte nach Wirksamwerden der Sicherung" refs]]
    else gap "Die Sicherungsakte ist dem Zeitpunkt der konkreten Verfügung zugeordnet" refs
  | _, _ => gap "Nachlasszuordnung und Sicherungsstand zum Zeitpunkt der konkreten Verfügung sind geprüft" refs

def Facts.dispositionRestricted (f : Facts) (deposit : Bool) : Guard :=
  let refs := if deposit then [consentPaperId] else [registeredPaperId, bookDebtId]
  match f.disposition with
    | some d => .all [
        .check "Die bezeichnete Verfügung betrifft gerade dieses Papier oder die ausgewiesene gesperrte Buchforderung"
          (d.link == f.estate.matter.link && d.paper == f.paper.asset.id && d.holder == f.estate.holder && !d.id.isEmpty),
        d.undertaken.byTime "Konkrete Verfügung des Vorerben ist festgestellt" f.assessmentAt refs,
        f.restrictionForAct d deposit refs,
        fact "Die Verfügung unterfällt in genau diesem Umfang der Sperre" d.relevantDispositionOverPaper refs,
        .deny (f.authorizedDisposition d)]
    | none => gap "Verfügung über das konkret bezeichnete gesicherte Papier ist geprüft" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let subject := f.paper.asset.id
  let time := some f.assessmentAt
  [emit "2116-deposit-required-on-demand-with-renewal-slips" subject
     "Das Verlangen trägt die Hinterlegung des Papiers mit den zugehörigen Erneuerungsscheinen. Herausgabe soll nur mit Zustimmung des Nacherben verlangt werden können."
     [custodyId, orderPaperId] f.depositObligation time,
   emit "2116-no-deposit-demand-for-consumable-paper-or-coupon" subject
     "Für ein verbrauchbares Inhaberpapier oder einen bezeichneten Ertragsschein besteht das Hinterlegungsverlangen nach dieser Vorschrift nicht."
     [couponsId, bearerDepositRef] (.all [f.paperScope, f.paper.exclude]) time,
   emit "2116-order-paper-with-blank-endorsement-is-equivalent" subject
     "Das mit Blankoindossament versehene Orderpapier steht einem Inhaberpapier für den bezeichneten Hinterlegungstatbestand gleich."
     [orderPaperId] (.all [f.paperScope, match f.paper.form with
       | .orderWithBlankEndorsement verified => fact "Blankoindossament ist rechtswirksam" verified [orderPaperId]
       | .unclear => gap "Geschäftsform des Papiers und Blankoindossament sind geprüft" [orderPaperId]
       | .disputed => fact "Rechtsform des Papiers ist streitig" .disputed [orderPaperId]
       | _ => .bottom]) time,
   emit "2116-deposit-remains-due-after-checking-implemented-options" subject
     "Die Hinterlegungspflicht besteht nach der Prüfung bereits tatsächlich vollzogener Sicherungsmaßnahmen fort."
     [custodyId, registeredPaperId, bookDebtId] f.stillOwesDeposit time,
   emit "2116-disposition-over-deposited-paper-requires-consent" subject
     "Die konkret bezeichnete Verfügung über das hinterlegte Papier ist durch das Zustimmungserfordernis beschränkt."
     [consentPaperId] (f.dispositionRestricted true) (f.disposition.bind (·.undertaken.time)),
   emit "2117-initial-heir-may-register-restricted-paper-in-own-name" subject
     "Der Vorerbe kann das Papier auf den eigenen Namen umschreiben lassen und die Verfügung von der Zustimmung des Nacherben abhängig machen."
     [registeredPaperId] f.nameOption time,
   emit "2117-public-paper-may-be-converted-to-restricted-book-debt" subject
     "Das staatlich ausgestellte Papier kann mit gleicher Zustimmungsbeschränkung in eine Buchforderung gegen den Aussteller umgewandelt werden."
     [bookDebtId] f.bookOption time,
   emit "2117-implemented-restricted-alternative-satisfies-deposit-duty" subject
     "Die vorgeprüfte und tatsächlich vollzogene gesperrte Alternative erfüllt die Hinterlegungspflicht im ausgewiesenen Umfang."
     [registeredPaperId, bookDebtId] (.all [f.depositObligation, f.alternativeSatisfiesDuty]) time,
   emit "2117-disposition-over-registered-paper-or-book-debt-requires-consent" subject
     "Die konkret bezeichnete Verfügung ist nach wirksamer Umschreibung oder Umwandlung von der Zustimmung des Nacherben abhängig."
     [registeredPaperId, bookDebtId] (f.dispositionRestricted false) (f.disposition.bind (·.undertaken.time))]

end Custody

structure Case where
  estate : Estate
  surrogation : Option Surrogation.Facts := none
  debtor : Option Surrogation.DebtorReview := none
  disposition : Option Disposition.Facts := none
  capital : Option SecuredCapital.Facts := none
  enforcement : Option Enforcement.Facts := none
  custody : Option Custody.Facts := none
  deriving Repr

def Case.findings (c : Case) : List (Branch String) :=
  c.surrogation.elim [] Surrogation.Facts.findings ++ c.debtor.elim [] Surrogation.DebtorReview.findings ++
    c.disposition.elim [] Disposition.Facts.findings ++ c.capital.elim [] SecuredCapital.Facts.findings ++
    c.enforcement.elim [] Enforcement.Facts.findings ++ c.custody.elim [] Custody.Facts.findings

def Case.toPackageCase (c : Case) : PackageCase :=
  c.estate.matter.gift.will.review.toCase c.findings [
    "Die Fallzeitpunkte ordnen tatsächlichen Erbfall, Erwerb, Vornahme, Kenntnis, Sicherung und Nacherbfall. Der anwendbare Normstand und die übrigen Voraussetzungen der konkreten Nacherbfolge werden fallbezogen bestimmt.",
    "Nachlasszugehörigkeit, betroffener Rechtsumfang, Eignung von Nachweisen und rechtliche Einordnung der jeweils behaupteten Handlung sind ausdrücklich dokumentierte Eingaben.",
    "Jede Rechtsfolge hat den bezeichneten sachlichen und zeitlichen Umfang. Eine Befreiung, nicht erfasster Verkehrsschutz oder andere offene Voraussetzung wird gesondert beurteilt."]

namespace Examples

private def fixture (id description : String) (fallAt : Option Tick := some 90) : Estate :=
  let m : Matter := ⟨⟨⟨⟨id, description, 170, .yes⟩, "Testament T", "Ida", .at 8⟩,
    "Klausel N", "Nachlass Ida", 26, .yes, .yes, .unknown, .yes⟩, "Hofteil", .yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link, "Nela", some 26, .natural .yes, .yes, none, .unclear⟩
  let a : SuccessiveInheritance.Arrangement := ⟨m, .named "Mara" m.position .yes, .named successor,
    .leftUnspecified .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
  let timing : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := a }
    initial := some ⟨m.link, "Mara", .at 26, .yes⟩
    deathOfInitial := fallAt.map fun t => ⟨m.link, "Tod des Vorerben", "Mara", .at t, .yes⟩ }
  let position : SuccessiveInheritanceContinuation.Position := ⟨timing, .deathOfInitial, "Nela"⟩
  let event : SuccessiveInheritanceContinuation.FallRecord := ⟨position,
    if fallAt.isNone then some ⟨m.link, "Nela", 170, true, .yes⟩ else none⟩
  ⟨⟨event, ⟨m.link, 26, some 250, .yes⟩, .openRecord, .ruledOut .yes⟩, "Mara", if fallAt.isSome then .yes else .no⟩

private def asset (e : Estate) (id : String) (kind : AssetKind) (first : Tick) : Asset :=
  ⟨e.matter.link, id, "ganz", kind, some first, .yes⟩

private def exemption (e : Estate) (area : ExemptionArea) (id : String) (t : Tick) (value : Evidence := .no) : Exemption :=
  ⟨e.matter.link, e.holder, area, id, some t, value⟩

private def consent (e : Estate) (act object : String) (declared : Tick) (produced : Observed := {}) : Consent :=
  ⟨e.matter.link, act, object, e.position.nominee, .at declared, .yes, produced, .yes⟩

private def acquisition (e : Estate) (basis : Surrogation.Basis) (kind : AssetKind := .movable)
    (use : Evidence := .no) : Surrogation.Facts :=
  ⟨e, ⟨e.matter.link, "Neuerwerb", "ganz", kind, none, .unknown⟩, .at 41, basis, .yes, .yes, use⟩

private def arrivesOnRight (id description : String) (use : Evidence) (originAt : Tick := 41) : Case :=
  let e := fixture id description
  let r := asset e "Vertragliches Bezugsrecht" .nonPropertyRight originAt
  { estate := e, surrogation := some (acquisition e (.heldRight r) .movable use) }

private def rightAcquired := arrivesOnRight "T2111-right-produces-new-object"
  "Mara erwirbt bei t41 eine Sache aufgrund eines demselben Nachlass zugeordneten Bezugsrechts. Mara stehen diese Sachen rechtlich nicht als Nutzung zu." .no
private def useExcluded := arrivesOnRight "T2111-use-reserved-to-first-heir"
  "Der Bezug bei t41 beruht auf dem Nachlassrecht. Die konkret erlangten Gegenstände gebühren Mara als Nutzungen." .yes
private def useOpen := arrivesOnRight "T2111-benefit-classification-open"
  "Bekannt sind Bezugsrecht und Erwerb bei t41. Wie der Ertrag als Nutzung zu beurteilen ist, bleibt offen." .unknown
private def originWrongTime := arrivesOnRight "T2111-use-claim-cannot-rely-on-unmatched-origin-time"
  "Die Urkunde ordnet nur bei t30 ein Recht dem Nachlass zu. Bei Erwerb t41 ist die Zuordnung offen, obwohl Mara sich auf eine Nutzung beruft." .yes 30

private def lossCase (id description : String) (lost : Tick) (kind : Surrogation.Loss) : Case :=
  let e := fixture id description
  let original := asset e "Lagerstück" .movable lost
  { estate := e, surrogation := some (acquisition e (.compensation original (.at lost) kind)) }

private def replacement := lossCase "T2111-loss-compensation-enters-estate"
  "Ein Nachlassgegenstand wird bei t35 beschädigt. Mara erwirbt bei t41 in ihrer Stellung als Vorerbin dafür Ersatz und besitzt in diesem Umfang kein Nutzungsrecht." 35 .deterioration
private def earlierLoss := lossCase "T2111-loss-before-original-opening-is-outside-first-heir-path"
  "Das bezeichnete Stück wurde vor dem ursprünglichen Erbfall beschädigt. Der Fall prüft den behaupteten unmittelbaren Ersatzweg des Vorerben; ein schon in den Nachlass gefallenes Recht wäre gesondert zu prüfen." 20 .deterioration

private def addedInventory : Case :=
  let e := fixture "T2111-farm-inventory-is-its-own-acquisition-path"
    "Mara erwirbt ein Arbeitsgerät bei t41 und verleibt es rechtlich wirksam dem Inventar des Nachlassgrundstücks ein. Ein Nutzungsrecht an gesonderten Erträgen ist ungeklärt."
  let land := asset e "Hofgrundstück" (.parcel "Flur 77") 41
  { estate := e, surrogation := some (acquisition e (.inventory land) .movable .unknown) }

private def debtorCase (id description : String) (firstKnew : Option Tick) (base : String := "Cembalo") : Surrogation.DebtorReview :=
  let e := fixture id description
  let acquired := acquisition e (.transaction (asset e base .movable 41)) (.claim "Cleo")
  { acquisition := acquired
    debtor := "Cleo"
    claim := acquired.acquired.id
    knowledge := firstKnew.elim .unsettled (fun t => .learned (.at t) .yes)
    dispositionAnalogyFits := .yes }

private def discharge (d : Surrogation.DebtorReview) (t : Tick) : Operation :=
  ⟨.discharge, .originalHolder, d.acquisition.estate.holder, d.debtor, d.claim, .at t, .yes, {}, .unknown⟩

private def pays (id description : String) (knew : Option Tick) (paid : Tick) : Surrogation.DebtorReview :=
  let d := debtorCase id description knew
  { d with operation := some (discharge d paid) }
private def paymentEarly := pays "T2111-debtor-payment-before-knowledge"
  "Mara tauscht eine Nachlasssache bei t41 gegen eine Forderung gegen Cleo. Cleo leistet bei t46 an Mara und erfährt erst bei t52 positiv von der Zugehörigkeit gerade dieser Forderung." (some 52) 46
private def paymentLate := pays "T2111-actual-knowledge-blocks-debtor-payment-protection"
  "Cleo kennt die Nachlasszuordnung dieser Forderung ab t52 und zahlt erst bei t60 an Mara." (some 52) 60
private def paymentSame := pays "T2111-distinct-payment-and-knowledge-at-same-mark-unordered"
  "Zahlung an Mara und erste Kenntnis sind unabhängig bei t52 vermerkt. Zur Reihenfolge dieser Handlungen gibt es keinen Nachweis." (some 52) 52
private def paymentOpen := pays "T2111-unproven-knowledge-leaves-oppose-and-payment-open"
  "Forderungserwerb und tatsächliche Leistung bei t46 sind belegt. Über Kenntnis der Nachlasszugehörigkeit gibt die Akte keine Auskunft." none 46
private def debtorJudgment : Surrogation.DebtorReview :=
  let d := debtorCase "T2111-408-statutory-transfer-and-pendency-before-knowledge"
    "Bei t45 wird der Übergang derselben Forderung an Timo gesetzeskonform anerkannt. Das Verfahren mit Cleo wird bei t49 rechtshängig. Bei t52 erlangt Cleo Kenntnis. Das auf dieselbe Forderung bezogene Urteil ist bei t73 rechtskräftig." (some 52)
  { d with operation := some ⟨.judgment, .later "Timo" .acknowledgedStatutoryTransfer (.at 45) .yes,
      "Timo", d.debtor, d.claim, .at 49, .yes, .at 73, .yes⟩ }

private def setoff (id description : String) (obtained maturity : Tick) : Surrogation.DebtorReview :=
  let d := debtorCase id description (some 52)
  { d with setoff := some ⟨"Gegenforderung", "Mara", .at obtained, .at maturity, some 57, .yes⟩ }
private def setoffEarly := setoff "T2111-406-counterclaim-not-later-due"
  "Cleo erwirbt die Gegenforderung gegen Mara vor der Kenntnis. Sie wird früher fällig als die Nachlassforderung." 49 55
private def setoffMaturityBar := setoff "T2111-406-both-later-maturity-conditions"
  "Die bei t49 erworbene Gegenforderung wird bei t60 nach Cleos Kenntnis bei t52 und nach Fälligkeit der Nachlassforderung bei t57 fällig." 49 60
private def setoffKnowledgeBar := setoff "T2111-406-counterclaim-acquired-with-knowledge"
  "Cleo erwirbt die Gegenforderung erst bei t53 und damit nach positiver Kenntnis bei t52. Die Gegenforderung wird bei t55 vor der Nachlassforderung fällig." 53 55

private def disposition (id description : String) (kind : AssetKind) (price : Disposition.Consideration := .forValue .yes)
    (fallAt : Option Tick := some 90) : Disposition.Facts :=
  let e := fixture id description fallAt
  let s : Disposition.Scope := ⟨e, asset e "Verfügungsgegenstand" kind 41, "Verfügung V", "Cleo", "Recht Cleo",
    "Buchrecht Mara", "Nacherbenbeschränkung", .at 41, .yes, .yes, .yes⟩
  { scope := s
    consideration := price
    qualifiesAsGiftForException := .yes
    moralDuty := .no
    decency := .no
    registeredExemption := some (exemption e .registeredProperty s.action 41)
    capitalExemption := some (exemption e .capitalAdministration s.action 41)
    approval := .examinedNone .yes
    protection := .ruledOut .yes }

private def paidMovable := disposition "T2112-paid-movable-without-selected-limits"
  "Mara verkauft und übereignet eine bewegliche Nachlasssache als Vorerbin. Die unterstellte Nacherbfolge ändert die geprüfte Verfügungsmacht für dieses entgeltliche Geschäft nicht." .movable
private def landRestricted := disposition "T2113-registered-harm-only-invalidated-on-successive-fall"
  "Mara verfügt bei t41 entgeltlich über das Nachlassgrundstück. Der ermittelte Nacherbfall tritt bei t90 ein. Darin ist ein konkret bezeichnetes Nacherbenrecht beeinträchtigt. Zustimmung, Befreiung und Verkehrsschutz sind ausgeschlossen." (.parcel "Flur 77")
private def pendingLand := disposition "T2113-pending-successive-fall-supplies-no-current-ineffectiveness"
  "Bei der geprüften Verfügung über das Grundstück wäre Nelas Recht beeinträchtigt. Der Nacherbfall ist am Bewertungszeitpunkt noch nicht eingetreten." (.parcel "Flur 77") (.forValue .yes) none
private def noHarm : Disposition.Facts :=
  let d := disposition "T2113-no-impairment-no-relative-ineffectiveness"
    "Die konkret bezeichnete Grundstücksverfügung liegt vor dem Nacherbfall, beeinträchtigt Nelas Recht dort nach den geprüften Tatsachen im festgestellten Umfang jedoch nicht." (.parcel "Flur 77")
  { d with scope := { d.scope with impairsSuccessiveRightInThisExtent := .no } }
private def consentedLand : Disposition.Facts :=
  let d := disposition "T2113-specific-consent-covers-this-land-disposition"
    "Nela willigt bei t37 unstreitig für die genau erfasste Grundstücksverfügung von Mara ein. Einwilligung und Verfügung stimmen im sachlichen Umfang überein." (.landRight "Flur 77")
  { d with approval := .prior (consent d.scope.estate d.scope.action d.scope.asset.id 37) }

private def giftPromise := disposition "T2113-own-gift-promise-triggers-gift-restriction"
  "Die Verfügung über die Nachlasssache erfüllt ein wirksames Schenkungsversprechen der Vorerbin. Die Veräußerung beeinträchtigt nachweislich das Nacherbrecht; die Ausnahme wurde geprüft und greift nicht." .movable (.toSatisfyGiftPromise "Mara" .yes)
private def moralGift : Disposition.Facts :=
  let d := disposition "T2113-moral-gift-exception-only-for-gift-restriction"
    "Eine unentgeltliche Grundstücksverfügung erfüllt nach ausdrücklich vorgegebener Bewertung eine sittliche Pflicht. Das Nacherbrecht wird berührt; für die Grundstücksbeschränkung fehlt eine Ausnahme." (.parcel "Flur 77") (.gratuitous .yes)
  { d with moralDuty := .yes }
private def properGift : Disposition.Facts :=
  let d := disposition "T2113-decency-exception-for-gratuitous-movable"
    "Für die unentgeltliche Übertragung einer beweglichen Sache ist die Anstandsrücksicht rechtlich vorgeprüft."
    .movable (.gratuitous .yes)
  { d with decency := .yes }
private def exemptGift : Disposition.Facts :=
  let d := disposition "T2113-testamentary-release-of-land-limit-leaves-gift-limit"
    "Die testamentarische Befreiung erfasst nach gesonderter Prüfung § 2113 Abs. 1. Mara verfügt ohne Gegenleistung über das Grundstück."
    (.parcel "Flur 77") (.gratuitous .yes)
  { d with registeredExemption := some (exemption d.scope.estate .registeredProperty d.scope.action 41 .yes) }
private def disputedGift : Disposition.Facts :=
  let d := disposition "T2113-open-gratuitousness-or-ethical-justification"
    "Die Grundstücksverfügung ist unentgeltlich; eine sittliche Pflicht ist umstritten und die Anstandsausnahme verneint."
    (.parcel "Flur 77") (.gratuitous .yes)
  { d with moralDuty := .disputed }

private def bookReliance (s : Disposition.Scope) (visible know : Evidence) (knownAt : Tick) : LandRegisterPresumptions.RestrictionCase :=
  let restriction := LandRegisterPresumptions.Subject.restriction "Flur 77" s.registeredRight s.restrictionId s.estate.position.nominee
  let original := LandRegisterPresumptions.Subject.landRight "Flur 77" s.registeredRight
  let observed : PerformanceBreach.Occurrence := ⟨"Grundbuchstand", 41, .yes⟩
  let book : LandRegisterPresumptions.BookSnapshot :=
    ⟨original, "AG P", observed, 41, .entered s.estate.holder "Buchinhalt", .yes⟩
  let reliance : LandRegisterPresumptions.Reliance := {
    id := s.action
    person := s.otherParty
    book := book
    completion := ⟨"Vollendung", 41, .yes⟩
    coveredBookContent := .yes
    objections := ⟨none, .yes⟩
    knowledge := [⟨restriction, s.otherParty, .restriction, knownAt, know⟩]
    asOf := s.estate.position.asOf }
  let filing : LandRegisterPresumptions.RegistrationApplication := ⟨⟨"Antrag", 35, .yes⟩, s.action, "AG P", .yes⟩
  let agreement : LandRegisterPresumptions.RequiredAgreement := ⟨⟨"Einigung", 36, .yes⟩, s.action, .yes⟩
  let acquired : LandRegisterPresumptions.Acquisition := ⟨reliance, .landRight "Flur 77" s.acquiredRight, .legalTransaction,
    .registration ⟨some filing, .yes⟩ (.required ⟨some agreement, .yes⟩), .yes, .yes, .yes⟩
  ⟨acquired, restriction, .yes, visible⟩

private def landReview (id description : String) (visible knew : Evidence) (learnedAt : Tick) : Disposition.Facts :=
  let d := disposition id description (.parcel "Flur 77")
  { d with protection := .land (bookReliance d.scope visible knew learnedAt) }
private def landProtected := landReview "T2113-892-unseen-and-unknown-land-register-restriction"
  "Grundbuchbefund, Verfügungsumfang und Erwerberin stimmen überein. Antrag t35, spätere dingliche Einigung t36. Bei t36 kennt Cleo die Beschränkung nicht, und bei t41 ist sie aus dem Grundbuch nicht ersichtlich." .no .no 36
private def landDisclosed := landReview "T2113-892-visible-land-register-restriction"
  "Bei t41 ist die Beschränkung des eingetragenen Rechts zugunsten genau dieses Nacherben aus dem Buch ersichtlich. Cleo kannte sie bei t36 noch nicht." .yes .no 36
private def landMisbound := landReview "T2113-892-wrong-knowledge-date-leaves-protection-open"
  "Belegt ist nur Unkenntnis bei Antrag t35. Die t36 geschlossene erforderliche dingliche Einigung bestimmt einen eigenen Kenntniszeitpunkt." .no .no 35

private def moment (seconds : Fin 86400) : AvoidanceGrounds.Moment := ⟨⟨1970, 1, 1, by decide⟩, seconds⟩
private def movableReview (id description : String) (knows negligent missing : Evidence) : Disposition.Facts :=
  let d := disposition id description .movable (.gratuitous .yes)
  let atTime := moment 41
  let object : MovablesTitle.Object := ⟨⟨d.scope.asset.id, .movable⟩, none⟩
  let c : MovablesTitle.Context := ⟨d.scope.action, object, d.scope.estate.holder, d.scope.otherParty, moment 170, .yes,
    [⟨object.key, atTime, .before, .lossFromOwner, missing⟩,
     ⟨object.key, atTime, .before, .ownerWasOnlyIndirectPossessor, .no⟩]⟩
  { d with protection := .movable ⟨c, d.scope.acquiredRight, .occurred atTime, ⟨.ordinary, .none⟩, .yes, knows, negligent⟩ }
private def movableProtected := movableReview "T2113-932-ordinary-movable-acquisition-protected"
  "Cleo erwirbt dieselbe bewegliche Nachlasssache rechtsgeschäftlich bei t41. Sie kennt die Beschränkung ohne grobe Fahrlässigkeit nicht. Ein Abhandenkommen wurde für die konkrete Besitzlage verneint." .no .no .no
private def movableLost := movableReview "T2113-935-lost-chattel-disables-protection"
  "Das abhandengekommene Stück wurde außerhalb einer gesetzlich erfassten Versteigerung erworben. Ein Geschenk liegt vor, ein gesetzlicher Gutglaubensschutz für diese Besitzlage ist ausgeschlossen." .no .no .yes
private def movableBreach := movableReview "T2113-932-grossly-negligent-ignorance-disables-protection"
  "Cleo kennt die Beschränkung nicht, hat die Unkenntnis bei Vollendung des Erwerbs aber rechtlich grob fahrlässig verursacht." .no .yes .no

private def shipReview (id description : String) (knownAt : Tick) (visible : Evidence) : Disposition.Facts :=
  let d := disposition id description (.registeredShip "SchR 52")
  let s := d.scope
  { d with protection := .ship ⟨s.estate.matter.link, "SchR 52", s.asset.id, s.action, s.otherParty, s.registeredRight,
      s.restrictionId, s.estate.position.nominee, .yes, .yes, .yes, .at 35, .at 36, some knownAt, .no, visible⟩ }
private def shipProtected := shipReview "T2113-schrg16-knowledge-after-later-agreement-checked"
  "Der rechtlich § 16 SchRG zugeordnete Schiffserwerb verlangt Registrierung. Einigung t36 folgt auf den Antrag t35. Cleo ist bei t36 ohne Kenntnis der bei Vollendung t41 nicht ersichtlichen Beschränkung." 36 .no
private def shipFallbackOpen := shipReview "T2113-schrg16-incorrect-knowledge-clock-is-open"
  "Das Schiff wird wirksam im Register erfasst. Der einzige Kenntnisbefund stammt vom Antrag t35. Eine spätere Einigung bei t36 ist belegt." 35 .no
private def shipDisclosed := shipReview "T2113-schrg16-visible-restriction-precludes-protection"
  "Beim Erwerb des Schiffes ist die Verfügungsbeschränkung zugunsten der Nacherbin aus dem Register ersichtlich." 36 .yes

private def capital (id description : String) (kind : SecuredCapital.RequestKind)
    (assetKind : AssetKind := .secured .mortgageClaim "Flur 77" "Cleo") : SecuredCapital.Facts :=
  let e := fixture id description
  let right := asset e "Sicherungsposition S" assetKind 41
  let action := "Vorgang K"
  { estate := e
    position := right
    request := action
    payer := "Cleo"
    kind := kind
    made := .at 41
    requestOtherwiseSatisfiesRequirements := .yes
    duePrincipal := .yes
    depositForHolderAndSuccessor := .yes
    exemption := some (exemption e .capitalAdministration action 41) }
private def notice := capital "T2114-initial-heir-terminates-mortgage-claim"
  "Mara erklärt als Vorerbin bei t41 gegenüber der zugeordneten Schuldnerin einer Nachlasshypothek die rechtlich vorgeprüfte Kündigung."
  .termination
private def unqualifiedClaim := capital "T2114-ordinary-claim-outside-secured-capital-route"
  "Gekündigt wird gegenüber demselben Schuldner eine gewöhnliche Darlehensforderung ohne eines der in § 2114 bezeichneten Rechte."
  .termination (.claim "Cleo")
private def paymentWithConsent : SecuredCapital.Facts :=
  let f := capital "T2114-capital-payment-after-consent-was-produced"
    "Die Einwilligung Nelas zur Zahlung an Mara stammt von t32 und wurde dem richtigen Schuldner bei t39 für das fällige Kapital beigebracht. Maras Verlangen lebt von dieser Zuordnung."
    .principalPayment
  { f with consent := some (consent f.estate f.request f.position.id 32 (.at 39)) }
private def paymentProducedLate : SecuredCapital.Facts :=
  let f := capital "T2114-capital-consent-not-yet-produced-when-demanded"
    "Nela hat für genau den Kapitalbetrag zugestimmt. Mara verlangt bei t41 Zahlung an sich; die Einwilligung wird Cleo erst bei t48 beigebracht."
    .principalPayment
  { f with consent := some (consent f.estate f.request f.position.id 32 (.at 48)) }
private def paymentNeedsConsent := capital "T2114-missing-consent-documentation-open"
  "Mara fordert bei t41 die Zahlung des fälligen Kapitals an sich. Die Einwilligung in diese Zahlung und ihre Beibringung sind in der Akte offen." .principalPayment
private def capitalDeposit := capital "T2114-deposit-id-for-both-is-alternative"
  "Mara verlangt vom konkret zugeordneten Schuldner die rechtlich vorgeprüfte Hinterlegung des fälligen Kapitals für sich und Nela. Eine Einwilligung zur Zahlung an Mara ist offen." .principalDeposit (.secured .landCharge "Flur 77" "Cleo")
private def otherSecurity := disposition "T2114-other-secured-right-dealing-subject-to-2113"
  "Mara verfügt über die zur Erbschaft gehörende Rentenschuld in einer vom Einziehungsweg getrennten Handlung. Ungeachtet des späteren Falles wird die Anknüpfung an § 2113 bereits geprüft." (.secured .annuityCharge "Flur 77" "Cleo")

private def execution (id description : String) (basis : Enforcement.Basis)
    (applied : String) (mode : Enforcement.Mode := .enforcement) (fallAt : Option Tick := some 90) : Enforcement.Facts :=
  let e := fixture id description fallAt
  ⟨e, asset e "Sache N" .movable 41, "Vollzug V", applied, .at 41, mode, .yes, basis, .yes⟩
private def privateCreditor := execution "T2115-private-creditor-loses-at-successive-fall"
  "Ein Privatgläubiger Maras vollstreckt tatsächlich in die Nachlasssache bei t41. Ein Recht gerade an der Nachlasssache wird nicht geltend gemacht. Die konkrete Verfügung beeinträchtigt Nelas Recht beim Nacherbfall t90."
  (.onlyInitialHeirsPrivateLiability .yes) "Privatforderung"
private def estateCreditor := execution "T2115-estate-creditor-same-asserted-claim-exception"
  "Der Insolvenzverwalter verfügt bei t41 im genau zugeordneten Verfahren zur Geltendmachung der konkret geprüften Forderung eines Nachlassgläubigers."
  (.estateClaim "Nachlassforderung" "Cleo" .yes) "Nachlassforderung" .insolvencyAdministrator
private def propertyCreditor := execution "T2115-asset-right-effective-against-nacherbe-exception"
  "Die Arrestvollziehung betrifft ein konkret bezeichnetes Recht an dieser Sache, das beim Nacherbfall der Nacherbin gegenüber wirksam bleibt."
  (.assetRight "Pfandrecht" "Sache N" .yes .yes) "Pfandrecht" .attachmentExecution
private def propertyCreditorOpen := execution "T2115-asset-right-to-unrelated-thing-leaves-exception-open"
  "Zum Rechtsgrund wird ein Pfandrecht an einer fremden Sache statt an der verfügten Nachlasssache vorgelegt. Für diese Sache ist der Rechtsgrund noch nicht hinreichend geklärt."
  (.assetRight "Pfandrecht" "Fremde Sache" .yes .yes) "Pfandrecht" .attachmentExecution
private def pendingEnforcement := execution "T2115-no-current-ineffectiveness-before-fall"
  "Die Verfügung erfolgte tatsächlich für einen Privatgläubiger zu Lasten des Nachlasses. Das Ausbleiben des Nacherbfalls ist bis zur Bewertung festgestellt."
  (.onlyInitialHeirsPrivateLiability .yes) "Privatforderung" .enforcement none

private def custody (id description : String) (form : Custody.Form := .bearer)
    (issuer : Custody.Issuer := .privateIssuer) (consumable : Evidence := .no) : Custody.Facts :=
  let e := fixture id description
  let a := asset e "Urkunde Z" .securityPaper 75
  let classification : Objects.Classification := {
    subject := a.id
    kind := .corporeal
    excludedByAnotherClassificationRule := .no
    movable := .yes
    ordinaryUseConsumes := .no
    ordinaryUseSells := consumable
    partOfStockOrSimilarCollection := .no
    stockUseIndividualSales := .no }
  let p : Custody.Paper := ⟨a, form, classification, issuer, ["Erneuerungsschein E"], .yes⟩
  { estate := e
    paper := p
    assessmentAt := 75
    possibleRegistrationInName := .yes
    possibleConversionToBookDebt := .yes
    demand := some ⟨e.matter.link, "Verlangen N", a.id, e.holder, e.position.nominee, .at 56, .yes⟩
    exemption := some (exemption e .paperCustody a.id 75)
    arrangement := .examinedNone .yes }

private def securedPaper (f : Custody.Facts) (setting : Custody.Arrangement) (whereAt : Tick := 60) : Custody.Facts :=
  let arrangement : Custody.ArrangementFile := .documented ⟨f.estate.matter.link, f.paper.asset.id, f.estate.holder,
    "Einrichtung S", setting, .at whereAt, .yes, .yes, .yes, .yes⟩
  { f with arrangement := arrangement
           disposition := some ⟨f.estate.matter.link, "Verfügung V", f.paper.asset.id, f.estate.holder,
      .at 70, .yes, .noConsent .yes, some ⟨70, .yes, arrangement⟩⟩ }

private def paperDemand := custody "T2116-valid-demand-for-nonconsumable-bearer-paper"
  "Nelas rechtlich wirksames Verlangen nach t56 betrifft das nicht verbrauchbare Inhaberpapier nebst seinem Erneuerungsschein. Mara hat bis t75 keine Hinterlegung oder Sicherungsalternative vollzogen."
private def paperUsed := custody "T2116-consumable-paper-excluded-by-92"
  "Die gewöhnliche Verwendung dieses Inhaberpapiers besteht nach dem Fallbefund in der Veräußerung. Die übrigen Bedingungen des Hinterlegungsverlangens sind erfasst." .bearer .privateIssuer .yes
private def couponExcluded := custody "T2116-interest-coupon-cannot-be-demanded"
  "Nela verlangt die Hinterlegung eines rechtlich als Zinsschein eingeordneten Papiers. Die Verbrauchbarkeit spielt für diesen Ausschluss keine Rolle." (.coupon .interest) .privateIssuer .unknown
private def blankOrder := custody "T2116-blank-endorsed-order-paper-treated-as-bearer"
  "Bei diesem nicht verbrauchbaren Orderpapier liegt das rechtlich wirksame Blankoindossament vor. Nela hat die Hinterlegung des zugeordneten Papiers wirksam verlangt." (.orderWithBlankEndorsement .yes)
private def paperDemandOpen : Custody.Facts :=
  let f := custody "T2116-protected-paper-with-demand-unverified"
    "Das nachlasszugehörige Papier fällt in den sachlichen Anwendungsbereich. Ein Verlangen Nelas ist bis zum relevanten Zeitpunkt nicht hinreichend untersucht."
  { f with demand := none }
private def deposited : Custody.Facts :=
  let f := custody "T2116-full-deposit-and-subsequent-unauthorized-disposal"
    "Mara hinterlegt Urkunde und zugehörigen Erneuerungsschein bei t60 mit Zustimmungsbindung. Ihre spätere Verfügung über die hinterlegte Urkunde wäre nur mit Zustimmung möglich."
  securedPaper f (.actualDeposit "Hinterlegungsstelle P" f.paper.renewalSlips)
private def depositedIncomplete : Custody.Facts :=
  let f := custody "T2116-incomplete-deposit-leaves-renewal-slip-due"
    "Nur die konkret bezeichnete Urkunde gelangt bei t60 zu einer Hinterlegungsstelle mit gesetzlicher Sperre. Ihr Erneuerungsschein fehlt in der Hinterlegung; die Urkunde selbst unterliegt der Zustimmung bei t70."
  securedPaper f (.actualDeposit "Hinterlegungsstelle P" [])
private def depositedWithConsent : Custody.Facts :=
  let f := custody "T2116-authorized-paper-disposition-after-actual-deposit"
    "Die zustimmungspflichtige Urkunde wurde gesetzeskonform hinterlegt. Nela willigt vor der konkreten Verfügung für genau diese Urkunde wirksam ein."
  let f := securedPaper f (.actualDeposit "Hinterlegungsstelle P" f.paper.renewalSlips)
  { f with disposition := f.disposition.map fun d =>
      { d with permission := .prior (consent f.estate d.id f.paper.asset.id 68) } }
private def formerDeposit : Custody.Facts :=
  let f := custody "T2116-historical-lock-proven-despite-later-custody-change"
    "Bei der Verfügung t70 gilt die bei t60 eingerichtete Hinterlegungssperre. Bei der Stichtagsprüfung t75 ist die konkrete Hinterlegung nach ausdrücklichem Befund bereits beendet."
  let f := securedPaper f (.actualDeposit "Hinterlegungsstelle P" f.paper.renewalSlips)
  { f with arrangement := .examinedNone .yes }
private def priorLockOpen : Custody.Facts :=
  let f := custody "T2116-current-lock-does-not-fill-open-historical-record"
    "Für t75 ist die bestehende Hinterlegungssperre belegt. Ein Nachweis über ihren Fortbestand im Zeitpunkt der Verfügung t70 liegt nicht vor."
  let f := securedPaper f (.actualDeposit "Hinterlegungsstelle P" f.paper.renewalSlips)
  { f with disposition := f.disposition.map fun d => { d with restrictionAtDisposition := none } }
private def registered : Custody.Facts :=
  let f := custody "T2117-lawful-name-registration-replaces-deposit"
    "Auf Mara wird das hinterlegungsfähige Inhaberpapier bei t60 ordnungsgemäß mit der gesetzlichen Verfügungsbeschränkung umgeschrieben. Die Substitution der Hinterlegungspflicht ist vollständig belegt."
  securedPaper f (.registrationInName f.estate.holder)
private def publicConverted : Custody.Facts :=
  let f := custody "T2117-public-paper-converted-to-book-debt-with-lock"
    "Ein hinterlegungsfähiges Bundeswertpapier wird bei t60 in eine Buchforderung gegen den Bund mit der gesetzlichen Verfügungsbeschränkung umgewandelt. Mara versucht die Verfügung bei t70 ohne Zustimmung."
    .bearer (.federation "Bund")
  securedPaper f (.bookDebtConversion "Bund")
private def privateConverted : Custody.Facts :=
  let f := custody "T2117-private-issuer-cannot-use-public-book-debt-conversion"
    "Die hinterlegungsfähige Urkunde stammt von einer privaten Gesellschaft. Das behauptete Produkt dieser Gesellschaft erfüllt die öffentliche Umwandlungsalternative nicht."
  securedPaper f (.bookDebtConversion "ÖB AG")
private def publicWrongIssuer : Custody.Facts :=
  let f := custody "T2117-conversion-must-establish-book-debt-against-actual-issuer"
    "Die Urkunde wurde vom Bund ausgestellt. Im vorgelegten Umwandlungsnachweis ist das Land L als Schuldner der Buchforderung bezeichnet."
    .bearer (.federation "Bund")
  securedPaper f (.bookDebtConversion "Land L")
private def publicCompletenessOpen : Custody.Facts :=
  let f := custody "T2117-actual-conversion-with-open-substitution-extent"
    "Vor t75 ist eine Buchforderung gegen den tatsächlichen öffentlichen Aussteller errichtet. Der Nachweis, ob sie den gesamten betroffenen Papier- und Nebenrechtsumfang erfasst, steht aus."
    .bearer (.state "Land L")
  let f := securedPaper f (.bookDebtConversion "Land L")
  { f with arrangement := match f.arrangement with
    | .documented r => .documented { r with substitutionOfWholeDutyEstablished := .unknown }
    | other => other }

private def allCases : List Case :=
  [rightAcquired, useExcluded, useOpen, originWrongTime, replacement, earlierLoss, addedInventory] ++
  ([paymentEarly, paymentLate, paymentSame, paymentOpen, debtorJudgment, setoffEarly, setoffMaturityBar, setoffKnowledgeBar].map
    fun d => { estate := d.acquisition.estate, debtor := some d }) ++
  ([paidMovable, landRestricted, pendingLand, noHarm, consentedLand, giftPromise, moralGift, properGift, exemptGift,
    disputedGift, landProtected, landDisclosed, landMisbound, movableProtected, movableLost, movableBreach,
    shipProtected, shipFallbackOpen, shipDisclosed, otherSecurity].map (fun d => { estate := d.scope.estate, disposition := some d })) ++
  ([notice, unqualifiedClaim, paymentWithConsent, paymentProducedLate, paymentNeedsConsent, capitalDeposit].map
    fun f => { estate := f.estate, capital := some f }) ++
  ([privateCreditor, estateCreditor, propertyCreditor, propertyCreditorOpen, pendingEnforcement].map
    fun f => { estate := f.estate, enforcement := some f }) ++
  ([paperDemand, paperUsed, couponExcluded, blankOrder, paperDemandOpen, deposited, depositedIncomplete, depositedWithConsent, formerDeposit, priorLockOpen,
    registered, publicConverted, privateConverted, publicWrongIssuer, publicCompletenessOpen].map
    fun f => { estate := f.estate, custody := some f })

private def status (g : Guard) : Evidence := if g.established then .yes else if g.established false then .no else .unknown
private def branchStatus (fs : List (Branch String)) (key : String) : Option Evidence :=
  (fs.find? (·.id == key)).map (fun f => status f.guard)

/-- The asserted basis itself has to match. The benefit exception is confined to paragraph 1. -/
theorem actual_estate_additions_require_qualified_origin_and_distinguish_uses :
    (([rightAcquired, useExcluded, useOpen, originWrongTime, replacement, earlierLoss, addedInventory].map
      fun c => c.surrogation.map (fun f => status f.accretion)) =
      [some .yes, some .no, some .unknown, some .no, some .yes, some .no, some .yes]) ∧
    branchStatus useExcluded.findings "2111-use-belonging-to-initial-heir-excluded-from-substitution" = some .yes ∧
    branchStatus originWrongTime.findings "2111-use-belonging-to-initial-heir-excluded-from-substitution" = some .unknown := by decide

/-- Membership and the established operations involve the same received claim, with separate times for knowledge and judgment. -/
theorem debtor_knowledge_is_relative_and_not_backdated_to_earlier_operations :
    (([paymentEarly, paymentLate, paymentSame, paymentOpen, debtorJudgment].map fun f =>
      (status f.scope, branchStatus f.findings "2111-claim-affiliation-opposable-to-debtor-after-knowledge",
        branchStatus f.findings "2111-407-408-debtor-operation-protected")) =
      [(.yes, some .yes, some .yes), (.yes, some .yes, some .no), (.yes, some .yes, some .unknown),
       (.yes, some .unknown, some .unknown), (.yes, some .yes, some .yes)]) ∧
    ([setoffEarly, setoffMaturityBar, setoffKnowledgeBar].map
      (fun f => branchStatus f.findings "2111-406-debtor-setoff-protected") = [some .yes, some .no, some .no]) := by decide

/-- Transfer consequences are distinct from the existence of the initial position. -/
theorem statutory_limits_apply_on_fall_with_distinct_land_and_gift_exceptions :
    status paidMovable.unrestrictedPower = .yes ∧
    (([landRestricted, pendingLand, noHarm, consentedLand, giftPromise, moralGift, properGift, exemptGift, disputedGift, otherSecurity].map
      fun f => (status (f.ineffectiveAtFall false), status (f.ineffectiveAtFall true))) =
      [(.yes, .no), (.no, .no), (.no, .no), (.no, .no), (.no, .yes), (.yes, .no), (.no, .no),
       (.no, .yes), (.yes, .unknown), (.yes, .no)]) ∧
    (landRestricted.findings.find? (·.id == "2113-registered-disposition-ineffective-on-successive-fall")).bind (·.eventAt) =
      some 90 := by decide

/-- A malformed or incomplete knowledge file does not decide the remaining effectiveness question. -/
theorem traffic_protection_uses_qualified_register_or_possession_and_knowledge_evidence :
    (([landProtected, landDisclosed, landMisbound, movableProtected, movableLost, movableBreach, shipProtected,
       shipFallbackOpen, shipDisclosed].map fun f => status f.thirdPartyProtected) =
      [.yes, .no, .unknown, .yes, .no, .no, .yes, .unknown, .no]) ∧
    status (landMisbound.ineffectiveAtFall false) = .unknown ∧
    status (shipFallbackOpen.ineffectiveAtFall false) = .unknown ∧
    status (landProtected.ineffectiveAtFall false) = .no ∧
    status (movableLost.ineffectiveAtFall true) = .yes := by decide

/-- For collected principal the alternatives are payment with produced consent and deposit for both positions. -/
theorem capital_rights_and_presented_consent_are_separate_from_deposit :
    branchStatus notice.findings "2114-initial-heir-may-terminate-secured-claim" = some .yes ∧
    branchStatus unqualifiedClaim.findings "2114-initial-heir-may-terminate-secured-claim" = some .no ∧
    ([paymentWithConsent, paymentProducedLate, paymentNeedsConsent, capitalDeposit].map
      (fun f => (status f.paymentWithConsent, status f.depositForBoth)) =
      [(.yes, .no), (.no, .no), (.unknown, .no), (.no, .yes)]) ∧
    status otherSecurity.securityAnalogy = .yes := by decide

/-- The specific asserted basis, not the mere existence of a private creditor, selects the two exceptions. -/
theorem executed_dispositions_distinguish_estate_claims_and_effective_asset_rights :
    (([privateCreditor, estateCreditor, propertyCreditor, propertyCreditorOpen, pendingEnforcement].map
      fun f => (status f.ineffective, status f.estateDebt, status f.enforceableAgainstSuccessor)) =
      [(.yes, .no, .no), (.no, .yes, .no), (.no, .no, .yes), (.unknown, .no, .unknown), (.no, .no, .no)]) ∧
    (privateCreditor.findings.find? (·.id == "2115-disposition-in-enforcement-attachment-or-insolvency-ineffective-on-fall")).bind
      (·.eventAt) = some 90 := by decide

/-- The already restricted paper can remain locked before its companion slips have been deposited. -/
theorem custody_distinguishes_qualifying_demands_completed_security_and_restricted_transfer :
    (([paperDemand, paperUsed, couponExcluded, blankOrder, paperDemandOpen].map fun f => status f.depositObligation) =
      [.yes, .no, .no, .yes, .unknown]) ∧
    (([deposited, depositedIncomplete, depositedWithConsent, formerDeposit, priorLockOpen, registered, publicConverted, privateConverted,
      publicWrongIssuer, publicCompletenessOpen].map fun f =>
        (status f.stillOwesDeposit, status (f.dispositionRestricted true), status (f.dispositionRestricted false))) =
      [(.no, .yes, .no), (.yes, .yes, .no), (.no, .no, .no), (.yes, .yes, .no), (.no, .unknown, .unknown),
       (.no, .no, .yes), (.no, .no, .yes),
       (.yes, .no, .no), (.yes, .no, .no), (.unknown, .no, .yes)]) := by decide

end Examples

def package : Package :=
  ⟨"successive-inheritance-assets", "Vorerbschaft: Erbschaftsgegenstände, Verfügungen und Sicherung nach §§ 2111–2117 BGB",
    Examples.allCases.map Case.toPackageCase⟩

end GermanLegalLean.BGB.SuccessiveInheritanceAssets
