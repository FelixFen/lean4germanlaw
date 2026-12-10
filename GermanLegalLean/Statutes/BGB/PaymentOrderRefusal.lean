import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentAuthorization

namespace GermanLegalLean.BGB.PaymentOrderRefusal

open PaidBusinessManagement (fact gap chronology)
open PaymentOrderAccess (OrderCase Receipt before)
open PaymentServiceAgreements (DatedEvent Fee ordered)
open PaymentServiceScope (Reference)
open PaymentAuthorization (Grant)
open SmallValuePaymentInstruments (Deviation SmallInstrument)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev notifySource := "bgb.675o.1.1.prompt-notice-within-execution-deadline"
abbrev reasonsSource := "bgb.675o.1.2.state-possible-reasons-and-remedy-of-errors"
abbrev secrecySource := "bgb.675o.1.3.reasons-may-be-withheld-where-disclosure-forbidden"
abbrev feeSource := "bgb.675o.1.4.agreed-fee-for-lawful-refusal-of-execution"
abbrev prohibitedSource := "bgb.675o.2.1.no-refusal-of-authorized-order-satisfying-conditions-and-law"
abbrev fictionSource := "bgb.675o.3.1.deemed-not-received-for-execution-and-specified-liability"

inductive RefusalKind where
  | execution | paymentInitiation
  | payeesProvider (recipientRelationship : PaymentServiceAgreements.Context)
  | unknown | disputed
  deriving Repr

structure Refusal where
  scope : Reference
  order : String
  id : String
  provider : String
  kind : RefusalKind
  refused : DatedEvent
  exactAndLegallyRelevantRefusal : Evidence := .unknown
  issuedBeforeRefusalAtSharedMark : Evidence := .unknown
  refusingProvidersRelationshipInForceAtSharedMark : Evidence := .unknown
  deriving Repr

def Refusal.byPayerProvider (r : Refusal) (q : OrderCase) : Guard :=
  .check "Ausführungsablehnung stammt vom zuständigen Zahlungsdienstleister des Zahlers"
    (r.provider == q.context.scope.serviceProvider && !r.provider.isEmpty)

def Refusal.notifiedUser (r : Refusal) (q : OrderCase) : String :=
  match r.kind with
  | .payeesProvider theirRelationship => theirRelationship.scope.user
  | _ => q.payment.payer

def Refusal.actuallyOccurred (r : Refusal) (q : OrderCase) : Guard := .all [
  q.bound notifySource,
  .check "Ablehnung gehört genau zu diesem bereits erteilten Auftrag und Normadressaten"
    (r.scope == q.context.scope && r.order == q.order.id && !r.id.isEmpty),
  r.refused.observed q.context.contract.asOf "Konkrete Ausführung oder Auslösung ist tatsächlich abgelehnt" notifySource,
  chronology notifySource [q.context.contract.concluded,q.order.issued,r.refused.event],
  ordered q.order.issued r.refused.event r.issuedBeforeRefusalAtSharedMark
    "Tatsächlich erteilter Auftrag besteht beim belegten Ablehnungsereignis" notifySource,
  fact notifySource "Geprüfter Vorgang ist eine rechtlich zugeordnete Ablehnung dieses Auftrags" r.exactAndLegallyRelevantRefusal,
  match r.kind with
  | .execution => r.byPayerProvider q
  | .paymentInitiation =>
    match q.order.route with
    | .throughInitiation provider qualifies =>
      .all [.check "Abgelehnt hat der konkrete beauftragte Zahlungsauslösedienstleister"
          (provider == r.provider && !r.provider.isEmpty),
        fact notifySource "Rechtliche Stellung gerade dieses Akteurs als Zahlungsauslösedienstleister ist belegt" qualifies]
    | .unknown => gap notifySource "Auslösungsweg des abgelehnten Auftrags"
    | .disputed => fact notifySource "Beteiligter Auslösedienstleister ist streitig" .disputed
    | _ => fact notifySource "Auftrag wurde einem Zahlungsauslösedienstleister auf diesem Weg erteilt" .no
  | .payeesProvider theirRelationship => .all [
    theirRelationship.bound notifySource,
    .check "Getrenntes Zahlungsdienstverhältnis ist das des Zahlungsempfängers und seines tatsächlich ablehnenden Anbieters"
      (theirRelationship.scope.user == q.payment.payee && theirRelationship.scope.serviceProvider == r.provider &&
        theirRelationship.evaluated.tick? == q.context.evaluated.tick? && theirRelationship.scope != q.context.scope),
    chronology notifySource [q.context.contract.concluded,theirRelationship.contract.concluded,q.order.issued,r.refused.event],
    ordered theirRelationship.contract.concluded r.refused.event r.refusingProvidersRelationshipInForceAtSharedMark
      "Zahlungsdienstverhältnis des Empfängers gilt bereits für die konkrete Ablehnung seines Anbieters" notifySource,
    theirRelationship.role.isPayee notifySource,
    (match q.order.route with
      | .throughPayee actual => .check "Konkreter Empfänger ist in diesem Zahlungsvorgang beteiligt" (q.payment.payee == actual)
      | .unknown => gap notifySource "Rechtlich einschlägige Beteiligung des Zahlungsempfängers an der abgelehnten Ausführung"
      | .disputed => fact notifySource "Beteiligung des konkreten Zahlungsempfängers ist streitig" .disputed
      | _ => fact notifySource "Zahlungsempfänger ist im geprüften Verhältnis Adressat eines als solchen erfassten Ablehnungsereignisses" .no)]
  | .unknown => gap notifySource "Ausführungs- oder Auslösungsablehnung für genau diesen Auftrag"
  | .disputed => fact notifySource "Rechtliche und tatsächliche Zuordnung der Ablehnung ist streitig" .disputed]

inductive AuthorizationProof where
  | consent (authorization : Grant) (subject : PaymentAuthorization.Subject)
      (noEffectiveWithdrawalBeforeRefusal : Evidence) (beforeRefusalAtSharedMark : Evidence)
  | expresslyReviewed (scope : Reference) (order : String) (provenAtRefusal : Evidence)
  | unknown | disputed
  deriving Repr

def AuthorizationProof.atRefusal (a : AuthorizationProof) (r : Refusal) (q : OrderCase) : Guard :=
  match a with
  | .consent g s checked atShared => .all [
    .check "Zustimmungsakte betrifft denselben Auftrag, Zahlungsvorgang und Zahler"
      (s.scope == q.context.scope && s.order.id == q.order.id && s.transaction.id == q.payment.id &&
        s.transaction.payer == q.payment.payer),
    g.base s q.context,
    (match g.timing with
      | .priorConsent _ => .top
      | .subsequentApproval .. => fact prohibitedSource "Vor Prüfung der Ablehnung ist eine einschlägige Einwilligung belegt" .no
      | .unknown => gap prohibitedSource "Als Zustimmung vor Ausführung eingeordnete Erklärung"
      | .disputed => fact prohibitedSource "Einwilligung vor Ausführung ist streitig" .disputed),
    chronology prohibitedSource [q.context.contract.concluded,q.order.issued,g.made,r.refused.event],
    ordered g.made r.refused.event atShared "Einwilligung ist vor der konkreten Ausführungsablehnung wirksam erklärt" prohibitedSource,
    fact prohibitedSource "Bis zur Ablehnung eingegangene wirksame Widerrufe genau dieser Zustimmung sind ausgeschlossen" checked]
  | .expresslyReviewed scope order positive =>
    if scope != q.context.scope || order != q.order.id then
      gap prohibitedSource "Rechtlich festgestellte Autorisierung für genau diesen Auftrag und Ablehnungszeitpunkt"
    else fact prohibitedSource "Der konkrete Zahlungsauftrag war beim Ablehnungszeitpunkt autorisiert" positive
  | .unknown => gap prohibitedSource "Rechtlich wirksame Autorisierung dieses Auftrags beim Ablehnungszeitpunkt"
  | .disputed => fact prohibitedSource "Autorisierung genau dieses Zahlungsauftrags ist streitig" .disputed

structure ExecutionReview where
  scope : Reference
  order : String
  authorization : AuthorizationProof
  agreedExecutionConditionsTotal : Evidence := .unknown
  noContraventionOfOtherLaws : Evidence := .unknown
  legallyEstablishedGroundOfLawfulRefusal : Evidence := .unknown
  deriving Repr

def ExecutionReview.matches (e : ExecutionReview) (q : OrderCase) : Guard :=
  .check "Rechtliche Ausführungsprüfung betrifft genau den konkret abgelehnten Zahlungsauftrag"
    (e.scope == q.context.scope && e.order == q.order.id)

def ExecutionReview.forbidden (e : ExecutionReview) (r : Refusal) (q : OrderCase) : Guard := .all [
  r.actuallyOccurred q,e.matches q,r.byPayerProvider q,
  (match r.kind with | .execution => .top | _ => .bottom),
  q.context.framework prohibitedSource,
  e.authorization.atRefusal r q,
  fact prohibitedSource "Im Zahlungsdiensterahmenvertrag konkret festgelegte Ausführungsbedingungen sind vollständig erfüllt"
    e.agreedExecutionConditionsTotal,
  fact prohibitedSource "Ausführung verstößt gegen keine der einschlägigen anderen Rechtsvorschriften" e.noContraventionOfOtherLaws]

def ExecutionReview.lawfulExecutionRefusal (e : ExecutionReview) (r : Refusal) (q : OrderCase) : Guard := .all [
  r.actuallyOccurred q,e.matches q,r.byPayerProvider q,
  (match r.kind with | .execution => .top | _ => .bottom),
  fact fictionSource "Ein für genau diese Ausführungsablehnung anderer, rechtlich tragender Grund ist bestätigt"
    e.legallyEstablishedGroundOfLawfulRefusal,
  .deny (e.forbidden r q)]

inductive NoticeRule where
  | ordinary (noApplicableSmallPaymentDeparture : Evidence)
  | underSmallInstrument (small : SmallInstrument) (departure : Deviation)
      (ownInitiationRelationship : Option PaymentServiceAgreements.Context := none)
  | unknown | disputed
  deriving Repr

def NoticeRule.applies (d : NoticeRule) (r : Refusal) (q : OrderCase) : Guard :=
  match d with
  | .ordinary proven => fact notifySource "Keine wirksame Kleinbetragsabweichung für diese Ablehnungsmitteilung greift ein" proven
  | .underSmallInstrument small departure initiatingRelationship =>
    let permittedIn (c : PaymentServiceAgreements.Context) : Guard :=
      if small.instrument.ref.scope != c.scope then
        gap notifySource "Kleinbetragsabrede ist dem konkret einschlägigen Zahlungsdienstverhältnis zuzuordnen"
      else .deny (departure.permitted small c .refusalNotice)
    if departure.caseId != q.order.id || departure.affected.name != r.refused.event.name ||
        departure.affected.atTime != r.refused.event.atTime ||
        small.instrument.ref.scope.user != r.notifiedUser q || small.instrument.ref.scope.serviceProvider != r.provider then
      gap notifySource "Kleinbetragsausnahme für genau diese konkrete Ablehnung"
    else match r.kind with
      | .execution => permittedIn q.context
      | .payeesProvider relationship => permittedIn relationship
      | .paymentInitiation =>
        match initiatingRelationship with
        | none => gap notifySource "Eigenes konkretes Zahlungsdienstverhältnis zum Zahlungsauslösedienstleister"
        | some c =>
          let relationship : Guard := .all [
            c.bound notifySource,
            fact notifySource "Nutzer des geprüften Auslösedienstes handelt bei der Zahlung als Zahler"
              (match c.role with
               | .payer | .both => .yes | .payee | .other => .no | .unknown => .unknown | .disputed => .disputed),
            .check "Eigenes Vertragsverhältnis gehört genau zum Auslösedienst und dem betroffenen Nutzer"
              (c.scope == small.instrument.ref.scope && c.evaluated.tick? == q.context.evaluated.tick?),
            chronology notifySource [c.contract.concluded,q.context.contract.concluded,q.order.issued,r.refused.event],
            ordered c.contract.concluded r.refused.event r.refusingProvidersRelationshipInForceAtSharedMark
              "Eigenes Zahlungsdienstverhältnis besteht bereits für die verweigerte Auslösung" notifySource]
          if relationship.established then permittedIn c
          else if relationship.established false then
            gap notifySource "Die vorgelegte Akte betrifft kein für diese Kleinbetragsausnahme zugeordnetes eigenes Auslösungsverhältnis"
          else relationship
      | .unknown => gap notifySource "Vertragsverhältnis, dessen konkrete Kleinbetragsabrede zu prüfen ist"
      | .disputed => fact notifySource "Für die Kleinbetragsabrede maßgebliches Vertragsverhältnis ist streitig" .disputed
  | .unknown => gap notifySource "Ausnahme von der Unterrichtungspflicht im konkreten Zahlungsdienstverhältnis"
  | .disputed => fact notifySource "Ausnahme von der Ablehnungsunterrichtung ist streitig" .disputed

def Refusal.noticeOwed (r : Refusal) (q : OrderCase) (rule : NoticeRule) : Guard := .all [
  r.actuallyOccurred q,rule.applies r q]

structure ExecutionNoticeLimit where
  scope : Reference
  order : String
  refusal : String
  lastTime : Datum Moment
  section675sPeriodLawfullyAssignedToThisOrder : Evidence := .unknown
  deriving Repr

inductive NoticeTimeLimit where
  | derivedFromExecutionPeriod (period : ExecutionNoticeLimit)
  | noExecutionPeriodApplies (matchedAccessQuestion : String) (legallyEstablishedOnlyPromptnessControls : Evidence)
  | unknown | disputed
  deriving Repr

def NoticeTimeLimit.satisfied (l : NoticeTimeLimit) (r : Refusal) (notice : DatedEvent) : Guard :=
  match l with
  | .derivedFromExecutionPeriod p => .all [
    .check "Ablauf der nach § 675s Abs. 1 bestimmten Frist gehört zu genau diesem Auftrag und dieser Ablehnung"
      (p.scope == r.scope && p.order == r.order && p.refusal == r.id),
    fact notifySource "Tatsächlicher und fingierter Zugang sowie gesetzlich einschlägige Ausführungsfrist sind rechtlich bestimmt"
      p.section675sPeriodLawfullyAssignedToThisOrder,
    p.lastTime.checked "Ende der Ausführungsfrist für diesen konkreten Auftrag" [notifySource] fun deadline =>
      notice.localTime.checked "Tatsächliche Zeit der Ablehnungsunterrichtung" [notifySource] fun time =>
        .check "Mitteilung liegt innerhalb der einschlägigen Ausführungsfrist" (time.noLaterThan deadline)]
  | .noExecutionPeriodApplies order exact => .all [
    .check "Gesonderte rechtliche Fristfrage gehört genau zu diesem Auftrag" (order == r.order),
    fact notifySource "Für genau diese Ablehnung ist kein eigenständiges Ende aus § 675s Abs. 1 maßgeblich"
      exact]
  | .unknown => gap notifySource "Rechtlich einschlägige Ausführungsfrist nach § 675s Abs. 1"
  | .disputed => fact notifySource "Einschlägige Ausführungsfrist für die Mitteilung ist streitig" .disputed

inductive Reasons where
  | asFarAsPossible (allDisclosableReasonsStated : Evidence)
  | factuallyUnavailable (whySpecificallyUnavailable : Evidence)
  | legallyRestricted (exactLaw : String) (disclosureWouldViolateThatLaw : Evidence) (remainingReasonsStated : Evidence)
  | unknown | disputed
  deriving Repr

def Reasons.fulfilled (why : Reasons) : Guard :=
  match why with
  | .asFarAsPossible stated => fact reasonsSource "Tatsächlich werden alle in diesem Fall mitzuteilenden Ablehnungsgründe offengelegt" stated
  | .factuallyUnavailable unavailable =>
    fact reasonsSource "Angabe der verfügbaren Gründe ist in diesem konkreten Umfang tatsächlich nicht möglich" unavailable
  | .legallyRestricted law violates remainder => .all [
    .check "Konkrete Vorschrift, gegen die eine Teilangabe verstieße, ist bezeichnet" !law.isEmpty,
    fact secrecySource "Genau die zurückgehaltene Teilangabe würde gegen die einschlägige Rechtsvorschrift verstoßen" violates,
    fact reasonsSource "Übrige mögliche und rechtlich zulässige Gründe sind in der Unterrichtung enthalten" remainder]
  | .unknown => gap reasonsSource "Mitteilbare Gründe und tatsächliche Gründeangaben dieser Ablehnung"
  | .disputed => fact reasonsSource "Reichweite der Gründeangabe für genau diese Ablehnung ist streitig" .disputed

structure RefusalNotice where
  scope : Reference
  order : String
  refusal : String
  sender : String
  customer : String
  reached : DatedEvent
  reasons : Reasons
  correctionFeasible : Evidence := .unknown
  allPossibleCorrectionOptionsStated : Evidence := .unknown
  receivesExactlyThisRefusalNotice : Evidence := .unknown
  madeImmediatelyAfterRefusal : Evidence := .unknown
  afterRefusalAtSharedMark : Evidence := .unknown
  deriving Repr

def RefusalNotice.correctionProvided (n : RefusalNotice) : Guard := .any [
  .deny (fact reasonsSource "Es gibt mitzuteilende Möglichkeiten zur Korrektur der ablehnungsrelevanten Fehler"
    n.correctionFeasible),
  .all [
    fact reasonsSource "Konkrete Fehlerberichtigung ist im Fall möglich" n.correctionFeasible,
    fact reasonsSource "Die möglichen und zur Ablehnung gehörenden Korrekturschritte sind in der Mitteilung angegeben"
      n.allPossibleCorrectionOptionsStated]]

def RefusalNotice.satisfied (n : RefusalNotice) (r : Refusal) (q : OrderCase) (rule : NoticeRule)
    (timeLimit : NoticeTimeLimit) : Guard := .all [
  r.noticeOwed q rule,
  .check "Unterrichtung gehört genau zu Auftrag und Ablehnung und erreicht den Nutzer dieses Dienstes"
    (n.scope == r.scope && n.order == r.order && n.refusal == r.id &&
      n.sender == r.provider && n.customer == r.notifiedUser q),
  n.reached.observed q.context.contract.asOf "Konkrete Mitteilung über die Ablehnung wird rechtlich zugeordnet empfangen" notifySource,
  chronology notifySource [q.context.contract.concluded,q.order.issued,r.refused.event,n.reached.event],
  ordered r.refused.event n.reached.event n.afterRefusalAtSharedMark
    "Mitteilung gehört zeitlich nach der tatsächlichen Ablehnung zum selben Anlass" notifySource,
  fact notifySource "Der Nutzer erhält die auf diesen konkreten Vorgang bezogene Ablehnungsmitteilung" n.receivesExactlyThisRefusalNotice,
  fact notifySource "Unterrichtung erfolgt unverzüglich nach der konkret zugeordneten Ablehnung" n.madeImmediatelyAfterRefusal,
  timeLimit.satisfied r n.reached,n.reasons.fulfilled,n.correctionProvided]

def Refusal.feeAgreementAllowed (r : Refusal) (e : ExecutionReview) (q : OrderCase) : Guard :=
  .all [q.context.framework feeSource,e.lawfulExecutionRefusal r q]

def Refusal.feeOwed (r : Refusal) (e : ExecutionReview) (q : OrderCase) (fee : Fee) : Guard × Option Nat :=
  let allowed := .all [r.feeAgreementAllowed e q,
    .check "Genau diese Gebührenabrede betrifft die berechtigte Ablehnung des bezeichneten Auftrags" (fee.item == q.order.id),
    chronology feeSource [q.context.contract.concluded,q.order.issued,r.refused.event,fee.agreement]]
  let confirmed : Fee := {fee with basis := .ancillary (.specificallyAssessed
    ⟨q.context.scope,q.order.id,.lawfulRejection,r.refused.event,if allowed.established then .yes else .unknown,.unknown⟩)}
  let result := confirmed.amountOwed q.context
  let resultGuard := .all [allowed,result.1]
  (resultGuard,if resultGuard.established then result.2 else none)

inductive Purpose where
  | execution675s | nonPerformance675y | damages675z | anotherLegalQuestion
  deriving Repr

def Refusal.consideredNotReceived (r : Refusal) (e : ExecutionReview) (q : OrderCase) (purpose : Purpose) : Guard := .all [
  e.lawfulExecutionRefusal r q,
  .check "Zugangsfiktion betrifft ausschließlich den Untersuchungszweck nach §§ 675s, 675y oder 675z"
    (match purpose with | .execution675s | .nonPerformance675y | .damages675z => true | _ => false)]

end GermanLegalLean.BGB.PaymentOrderRefusal
