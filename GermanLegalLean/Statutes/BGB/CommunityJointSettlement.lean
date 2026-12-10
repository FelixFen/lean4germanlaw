import GermanLegalLean.Statutes.BGB.CommunityJointManagement
import GermanLegalLean.Statutes.BGB.CommunitySettlementMaturity

namespace GermanLegalLean.BGB.CommunityJointSettlement

open FamilySupport CommunityAssetHoldings CommunityJointManagement
open CommunityPropertyOffsets (FurnishingAct ChildOfSpouses AssetUseRecord)
open CommunitySettlementMaturity (InternalDebtDirection ClosingReview PrivateLiquidity)
open KinshipAndParentage (Event)

abbrev endowmentSource := "bgb.1466.1.parent-bears-endowment-of-other-than-joint-child"
abbrev usePrivateSource := "bgb.1467.1.1.spouse-restores-pool-assets-used-for-own-private-property"
abbrev usePoolSource := "bgb.1467.2.1.spouse-recovers-value-of-private-property-used-for-pool"
abbrev paysPoolSource := "bgb.1468.1.spouse-pays-to-pool-after-community-ends"
abbrev paysPrivateSource := "bgb.1468.1.spouse-pays-to-other-spouses-private-property-after-community-ends"
abbrev availableFundsSource := "bgb.1468.1.early-payment-to-extent-of-own-reserved-and-separate-property"

structure EndowmentReview where
  management : JointManagement
  id : String
  child : String
  chargedSpouse : String
  kind : FurnishingAct
  occurrence : Event
  parentage : ChildOfSpouses
  costCents : Nat
  legallyAnEndowment : Evidence := .unknown
  costsSeparatelyEstablishedForThisEndowment : Evidence := .unknown
  deriving Repr

def EndowmentReview.allocatedToParent (r : EndowmentReview) : Guard :=
  let c := r.management.community
  let source := endowmentSource
  .all [r.management.authority source,
    .check "Ausstattungsvorgang, Kind und in Anspruch genommener Ehegatte sind eindeutig bezeichnet"
      (!r.id.isEmpty && !r.child.isEmpty && !c.marriage.contains r.child &&
        c.marriage.contains r.chargedSpouse && 0 < r.costCents),
    r.occurrence.byCutoff source r.kind.label c.reviewedAt,
    (match r.occurrence.time with
    | some action => .check "Die Zuordnung betrifft die Verwaltungslage beim konkreten Ausstattungsvorgang" (action == c.reviewedAt)
    | none => gap source "Zeitpunkt des konkreten Ausstattungsvorgangs ist festgestellt"),
    fact source "Der bezifferte Vorgang ist rechtlich eine Ausstattung dieses Kindes" r.legallyAnEndowment,
    fact source "Die bezifferten Kosten aus dieser konkreten Ausstattung sind rechtlich entstanden"
      r.costsSeparatelyEstablishedForThisEndowment,
    match r.parentage with
    | .ofOne spouse established => .all [
      .check "Der in Anspruch genommene Ehegatte ist der einzige rechtliche Elternteil innerhalb dieser Ehe"
        (spouse == r.chargedSpouse),
      fact source "Die Elternzuordnung gerade dieses Kindes zum einen Ehegatten ist belegt" established]
    | .common .yes => .bottom
    | .disputed | .common .disputed => fact source "Die rechtliche Elternzuordnung ist streitig" .disputed
    | _ => gap source "Die rechtliche Elternzuordnung dieses Kindes ist geprüft"]

def EndowmentReview.rule (r : EndowmentReview) : Branch String :=
  emit "elternteil-traegt-kosten-der-ausstattung-des-nicht-gemeinschaftlichen-kindes"
    (r.id ++ " / " ++ r.child ++ " / " ++ r.chargedSpouse)
    s!"Die Kosten der Ausstattung von {r.costCents} Cent fallen im Innenverhältnis dem bezeichneten Elternteil zur Last."
    [endowmentSource] r.allocatedToParent r.occurrence.time

structure UseReview where
  management : JointManagement
  actor : String
  use : AssetUseRecord
  deriving Repr

def UseReview.source (r : UseReview) : String :=
  match r.use.direction with | .poolForOwnPrivate => usePrivateSource | .ownPrivateForPool => usePoolSource

def UseReview.applies (r : UseReview) : Guard :=
  let c := r.management.community
  let place := r.use.privateAsset.community
  if place.agreement.begins.time != c.agreement.begins.time then
    gap r.source "Privatgut und Verwendung sind genau derselben Gütergemeinschaft zugeordnet"
  else r.use.applies c r.actor r.source "Vorgang und Privatgut des handelnden Ehegatten sind dieser Gütergemeinschaft zugeordnet"
    (.all [r.management.authority r.source,
      .check "Der handelnde Ehegatte gehört zur konkret bezeichneten Gütergemeinschaft" (c.marriage.contains r.actor)])

def UseReview.rule (r : UseReview) : Branch String :=
  let subject := r.use.useId ++ " / " ++ r.use.privateAsset.asset.id ++ " / " ++ r.actor
  match r.use.direction with
  | .poolForOwnPrivate => emit "wertersatz-zum-gesamtgut-fuer-verwendung-in-eigenes-privatgut" subject
      s!"Der Ehegatte hat für die Verwendung aus dem Gesamtgut in eigenes Vorbehalts- oder Sondergut {r.use.valueCents} Cent zum Gesamtgut zu ersetzen."
      [usePrivateSource] r.applies r.use.occurred.time
  | .ownPrivateForPool => emit "wertersatz-aus-gesamtgut-fuer-verwendung-eigenen-privatguts" subject
      s!"Der Ehegatte kann aus dem Gesamtgut {r.use.valueCents} Cent für den in das Gesamtgut verwendeten Wert verlangen."
      [usePoolSource] r.applies r.use.occurred.time

structure PaymentClaim where
  management : JointManagement
  obligation : String
  direction : InternalDebtDirection
  incurred : Event
  outstandingAt : Tick
  outstandingCents : Nat
  concreteOutstandingClaimVerified : Evidence := .unknown
  deriving Repr

def UseReview.paymentClaim (r : UseReview) (atTime : Tick) (remainingCents : Nat)
    (remainingClaimVerified : Evidence) : Option PaymentClaim :=
  if r.applies.established && remainingCents ≤ r.use.valueCents then
    let direction := match r.use.direction with
      | .poolForOwnPrivate => InternalDebtDirection.toPool r.actor
      | .ownPrivateForPool => .fromPool r.actor
    some ⟨r.management,r.use.useId,direction,r.use.occurred,atTime,remainingCents,remainingClaimVerified⟩
  else none

def PaymentClaim.source (p : PaymentClaim) : String :=
  match p.direction with | .toOtherPrivate .. => paysPrivateSource | _ => paysPoolSource

def PaymentClaim.debtor (p : PaymentClaim) : Option String :=
  match p.direction with | .toPool spouse | .toOtherPrivate spouse .. => some spouse | .fromPool _ => none

def PaymentClaim.inScope (p : PaymentClaim) (assessment : Tick) : Guard :=
  let c := p.management.community
  let source := p.source
  .all [p.management.authority source,
    .check "Anspruch mit positivem Restbetrag und Bewertungszeitpunkt sind dem Beobachtungszeitraum zugeordnet"
      (!p.obligation.isEmpty && 0 < p.outstandingCents &&
        c.reviewedAt ≤ assessment && assessment ≤ c.agreement.contract.asOf),
    p.incurred.byCutoff source "Der konkrete Anspruch ist bis zum bezeichneten Verwaltungsvorgang entstanden" c.reviewedAt,
    (match p.incurred.time with
    | some arising =>
      if arising == c.reviewedAt then .top
      else gap source "Die Verwaltungsform ist der Entstehung dieser konkreten Schuld zugeordnet"
    | none => gap source "Entstehung der Schuld ist zeitlich bestimmt"),
    (if p.outstandingAt == assessment then
      fact source "Diese Schuld und der konkret bezifferte offene Betrag sind zum Bewertungszeitpunkt nachgewiesen"
        p.concreteOutstandingClaimVerified
    else gap source "Der noch offene Betrag ist für den konkreten Bewertungszeitpunkt geprüft"),
    match p.direction with
    | .toPool debtor => .check "Der Schuldner schuldet den Betrag zum Gesamtgut" (c.marriage.contains debtor)
    | .toOtherPrivate debtor creditor property =>
      if property.asset.spouse == creditor && property.community.marriage == c.marriage &&
          property.community.agreement.contract.id == c.agreement.contract.id &&
          property.community.agreement.begins.time == c.agreement.begins.time &&
          property.community.reviewedAt == c.reviewedAt then
        .all [
          .check "Schuldner und Gläubiger sind die beiden verschiedenen Ehegatten"
            (c.marriage.contains debtor && c.marriage.contains creditor && debtor != creditor),
          property.asset.current property.community source,.any [property.special,property.reserved]]
      else gap source "Gläubiger und Vorbehalts- oder Sondergut sind der konkreten Schuld zugeordnet"
    | .fromPool _ => .bottom]

inductive ClosingContext where
  | continuesAt (atTime : Tick) (verified : Evidence)
  | ended (agreement : String) (ending : Event) (legallyEnded alreadyEndedWithinSameTick : Evidence)
  | unknown | disputed
  deriving Repr

def ClosingContext.shared (r : ClosingContext) (assessment : Tick) : ClosingReview :=
  match r with
  | .continuesAt atTime verified => if atTime == assessment then .stillInForce verified else .unknown
  | .ended id ending effect sameTick => .ended id ending effect sameTick
  | .unknown => .unknown
  | .disputed => .disputed

structure MaturityReview where
  claim : PaymentClaim
  assessment : Tick
  closing : ClosingContext
  available : Option PrivateLiquidity := none
  deriving Repr

def MaturityReview.afterEnd (r : MaturityReview) : Guard :=
  (r.closing.shared r.assessment).afterEndFor r.claim.management.community r.assessment r.claim.source

def MaturityReview.earlyLowerBound (r : MaturityReview) : Nat :=
  match r.available with
  | some v => min r.claim.outstandingCents v.knownAvailable
  | none => 0

def MaturityReview.withMatchingLiquidity (r : MaturityReview) (test : PrivateLiquidity → Guard) : Guard :=
  match r.available,r.claim.debtor with
  | some v,some debtor => .all [v.fitsFor debtor r.claim.obligation r.assessment availableFundsSource,test v]
  | _,_ => gap availableFundsSource "Bei dieser Schuld sind Bestand und rechtliche Zuordnung eigener Tilgungsmittel geprüft"

def MaturityReview.earlyPayment (r : MaturityReview) : Guard := .all [
  r.claim.inScope r.assessment,.deny r.afterEnd,
  r.withMatchingLiquidity (·.hasPositive availableFundsSource)]

def MaturityReview.remainderWaits (r : MaturityReview) : Guard := .all [
  r.claim.inScope r.assessment,.deny r.afterEnd,
  r.withMatchingLiquidity (fun v => .all [v.quantified availableFundsSource,
    .check "Die eigenen verfügbaren Mittel reichen für diesen Teil der Schuld vor Beendigung nicht aus"
      (r.earlyLowerBound < r.claim.outstandingCents)])]

def MaturityReview.fullPaymentAfterEnd (r : MaturityReview) : Guard := .all [
  r.claim.inScope r.assessment,r.afterEnd]

def MaturityReview.rules (r : MaturityReview) : List (Branch String) :=
  let label := r.claim.obligation ++ " / " ++ r.claim.management.community.agreement.contract.id
  let time := some r.assessment
  [emit "restzahlung-aus-dieser-schuld-nach-beendigung-vorgesehen" label
    "Ein durch verfügbare eigene Privatmittel nicht gedeckter Restbetrag ist nach Beendigung zu entrichten."
    [r.claim.source,availableFundsSource] (.all [r.claim.inScope r.assessment,.deny r.afterEnd]) time,
   emit "leistung-vor-ende-in-hoehe-eigener-verfuegbarer-privatmittel" label
    s!"Vor Beendigung sind mindestens {r.earlyLowerBound} Cent aus belegtem eigenem Vorbehalts- und Sondergut für diese Schuld zu leisten."
    [availableFundsSource] r.earlyPayment time,
   emit "zahlung-des-aus-privatmitteln-nicht-deckbaren-restes-erst-nach-ende" label
    s!"Der aus Vorbehalts- und Sondergut unbezahlbare Teil von {r.claim.outstandingCents - r.earlyLowerBound} Cent ist erst nach Beendigung zu leisten."
    [r.claim.source,availableFundsSource] r.remainderWaits time,
   emit "offener-betrag-nach-beendigung-vollstaendig-zu-leisten" label
    s!"Nach der festgestellten Beendigung ist der noch offene Betrag von {r.claim.outstandingCents} Cent im geprüften Umfang vollständig zu leisten."
    [r.claim.source] r.fullPaymentAfterEnd time]

end GermanLegalLean.BGB.CommunityJointSettlement
