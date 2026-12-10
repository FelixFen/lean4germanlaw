import GermanLegalLean.Statutes.BGB.PaymentConsequentialDamages

namespace GermanLegalLean.BGB.PaymentProviderRecourse

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent Account ordered)
open PaymentTransferAmounts (ComponentReference)
open PaymentExecutionProof (ServiceRelationship TechnicalRecords)
open PaymentOrderAccess (Receipt Calendar)
open Obligations (Datum)

abbrev recourseSource := "bgb.676a.1.1.compensation-for-loss-from-discharging-users-payment-claim"
abbrev authorizationSource := "bgb.676a.2.1.initiation-provider-proves-authentication-in-authorization-dispute"
abbrev recordingAuthSource := "bgb.676a.2.1.initiation-provider-proves-recording-of-executed-payment"
abbrev undisturbedAuthSource := "bgb.676a.2.1.initiation-provider-proves-no-technical-disruption-in-authorization-dispute"
abbrev receiptSource := "bgb.676a.3.1.1.initiation-provider-proves-order-reached-account-servicer"
abbrev recordingExecutionSource := "bgb.676a.3.1.2.initiation-provider-proves-recording-in-execution-dispute"
abbrev undisturbedExecutionSource := "bgb.676a.3.1.2.initiation-provider-proves-no-technical-disruption-in-execution-dispute"

inductive UnderlyingPosition where
  | section675u (specificRemedy : String)
  | section675y (specificRemedy : String)
  | section675z (specificRemedy : String)
  deriving BEq, Repr

def UnderlyingPosition.identified : UnderlyingPosition → Bool
  | .section675u id | .section675y id | .section675z id => !id.isEmpty

/-- A proved fact of performance is needed. A merely outstanding payment claim is insufficient.
    Legal assessments are tied to the same holder, debtor, position and actual discharge. -/
structure Fulfilment where
  subject : ComponentReference
  order : String
  relation : ServiceRelationship
  service : PaymentServiceAgreements.Context
  claimant : String
  position : UnderlyingPosition
  performance : DatedEvent
  claimExistedUnderPreciselyThisPosition : Evidence := .unknown
  actualPerformanceLegallyDischargedPreciselyThisUserClaim : Evidence := .unknown
  afterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def Fulfilment.bound (f : Fulfilment) (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound recourseSource,f.subject.matches c recourseSource,f.relation.bound c f.service recourseSource,
  .check "Leistung betrifft genau den Auftrag und die bezeichnete Nutzerforderung aus §§ 675u, 675y oder 675z"
    (f.order == c.order.order.id && f.claimant == f.service.scope.user && f.position.identified),
  f.performance.observed c.order.context.contract.asOf "Verpflichteter Dienstleister hat dem Nutzer tatsächlich geleistet" recourseSource,
  chronology recourseSource [f.service.contract.concluded,c.order.order.issued,f.performance.event],
  ordered c.order.order.issued f.performance.event f.afterOrderAtSharedMark
    "Erfüllung des genau bezeichneten Anspruchs erfolgte nach Entstehung des zugehörigen Zahlungsvorgangs" recourseSource,
  fact recourseSource "Anspruch des Nutzers war nach der konkret benannten Vorschrift gegenüber dem leistenden Anbieter entstanden"
    f.claimExistedUnderPreciselyThisPosition,
  fact recourseSource "Tatsächliche Leistung erfüllt rechtlich den bezeichneten Anspruch dieses konkreten Zahlungsdienstnutzers"
    f.actualPerformanceLegallyDischargedPreciselyThisUserClaim]

inductive ResponsibilityRole where
  | accountProvider | payeeProvider | initiationProvider | intermediary
  deriving Repr

structure Responsibility where
  subject : ComponentReference
  dischargingProvider : String
  legallyResponsibleActor : String
  site : String
  role : ResponsibilityRole
  forThisUnderlyingPosition : UnderlyingPosition
  causeLiesInTheActorsOwnSphere : Evidence := .unknown
  deriving Repr

def Responsibility.bound (r : Responsibility) (f : Fulfilment) (c : PaymentTransferContext.Context) : Guard := .all [
  r.subject.matches c recourseSource,
  .check "In Anspruch genommener Beteiligter ist vom leistenden Anbieter unterschieden und derselben erfüllten Nutzerposition zugeordnet"
    (!r.legallyResponsibleActor.isEmpty && r.legallyResponsibleActor != r.dischargingProvider &&
      r.dischargingProvider == f.service.scope.serviceProvider && r.forThisUnderlyingPosition == f.position),
  (match r.role with
  | .accountProvider => .check "Haftungsursache wird genau dem für den Zahler am Auftrag beteiligten Kontoführer zugeordnet"
      (r.legallyResponsibleActor == c.order.context.scope.serviceProvider)
  | .payeeProvider => .check "Haftungsursache wird genau dem am Vorgang beteiligten Empfängeranbieter zugeordnet"
      (r.legallyResponsibleActor == c.recipientProvider)
  | .initiationProvider =>
    match c.order.order.route with
    | .throughInitiation provider verified => .all [
      .check "Verantwortlicher ist der konkret für diesen Vorgang benannte Auslösedienst" (r.legallyResponsibleActor == provider),
      fact recourseSource "Der bezeichnete Anbieter erbrachte bei genau diesem Vorgang eine Auslösedienstleistung" verified]
    | .unknown => gap recourseSource "Feststellung, welcher Auslösedienst an der konkret betroffenen Zahlung beteiligt war"
    | .disputed => fact recourseSource "Beteiligung des bezeichneten Auslösedienstes streitig" .disputed
    | _ => .bottom
  | .intermediary => c.knownSite r.legallyResponsibleActor r.site .intermediateOnly recourseSource),
  fact recourseSource "Ursache der Haftung gegenüber dem Nutzer liegt für diese Position im konkreten Verantwortungsbereich dieses anderen Beteiligten"
    r.causeLiesInTheActorsOwnSphere]

structure LossFromPerformance where
  subject : ComponentReference
  position : UnderlyingPosition
  affectedProvider : String
  occurred : DatedEvent
  actualLossCents : Datum Nat
  causedByPreciselyThisLegallyDischargingPerformance : Evidence := .unknown
  simultaneousWithPerformanceActuallyCaused : Evidence := .unknown
  deriving Repr

def recourseAmount (c : PaymentTransferContext.Context) (f : Fulfilment) (r : Responsibility) (l : LossFromPerformance)
    (next : Nat → Guard) : Guard := .all [
  f.bound c,r.bound f c,l.subject.matches c recourseSource,
  .check "Eigener Schaden betrifft den leistenden Anbieter und exakt den erfüllten Anspruch"
    (l.affectedProvider == f.service.scope.serviceProvider && l.position == f.position),
  l.occurred.observed c.order.context.contract.asOf "Eigener Schaden aus Nutzerleistung ist individuell nachgewiesen" recourseSource,
  chronology recourseSource [c.order.order.issued,f.performance.event,l.occurred.event],
  ordered f.performance.event l.occurred.event l.simultaneousWithPerformanceActuallyCaused
    "Der eigene Regressschaden entstand durch diese Erfüllung" recourseSource,
  fact recourseSource "Genau dieser eigene, gegebenenfalls bewertete Euro-Schaden wurde durch die Erfüllung verursacht"
    l.causedByPreciselyThisLegallyDischargingPerformance,
  l.actualLossCents.checked "Nachgewiesene Höhe des eigenen Schadens in Euro-Cent" [recourseSource] fun amount =>
    .all [.check "Der dem leistenden Anbieter tatsächlich entstandene Verlust ist positiv" (0 < amount),next amount]]

structure InterProviderDispute where
  subject : ComponentReference
  order : String
  accountServicer : String
  initiationProvider : String
  affectedAccount : Account
  thisServiceProviderKeptThisAccount : Evidence := .unknown
  deriving Repr

def InterProviderDispute.bound (a : InterProviderDispute) (c : PaymentTransferContext.Context) (source : String) : Guard := .all [
  c.bound source,a.subject.matches c source,
  .check "Das Verfahren betrifft den konkret zugeordneten Auftrag und seinen Kontoführer"
    (a.order == c.order.order.id && a.accountServicer == c.order.context.scope.serviceProvider &&
      a.accountServicer != a.initiationProvider && !a.initiationProvider.isEmpty),
  a.affectedAccount.belongs c.order.context.scope source,
  fact source "Der bezeichnete Zahlungsdienstleister war Kontoführer für den Zahler und genau dieses betroffene Konto"
    a.thisServiceProviderKeptThisAccount,
  match c.order.order.route with
  | .throughInitiation provider verified => .all [
    .check "Parteien sind genau dieser Kontoführer und dieser tatsächlich beteiligte Auslösedienst" (provider == a.initiationProvider),
    fact source "Der bezeichnete Anbieter hat genau diesen Zahlungsvorgang als Auslösedienst vermittelt" verified]
  | .unknown => gap source "Identität und Beteiligung des Auslösedienstes an der streitigen Zahlung"
  | .disputed => fact source "Identität des konkreten Auslösedienstes ist streitig" .disputed
  | _ => .bottom]

structure AuthorizationDispute where
  parties : InterProviderDispute
  payment : PaymentUnauthorizedRefund.Case
  whetherActuallyExecutedPaymentWasAuthorizedIsDisputed : Evidence := .unknown
  deriving Repr

def AuthorizationDispute.burden (a : AuthorizationDispute) (c : PaymentTransferContext.Context) : Guard := .all [
  a.parties.bound c authorizationSource,a.payment.completed authorizationSource,
  .check "Ausführungsakte gehört zum gleichen Auftrag und zum gleichen Kontoführer"
    (a.payment.relationship.scope == c.order.context.scope &&
      a.payment.relationship.evaluated.tick? == c.order.context.evaluated.tick? &&
      a.payment.subject.transaction.id == c.order.payment.id && a.payment.subject.order.id == c.order.order.id &&
      a.payment.subject.transaction.payer == c.order.payment.payer &&
      a.payment.subject.transaction.payee == c.order.payment.payee &&
      a.payment.subject.order.issuer == c.order.order.issuer &&
      a.payment.subject.order.addressedToPayersProvider == c.order.order.addressedToPayersProvider &&
      a.payment.subject.order.issued.name == c.order.order.issued.name &&
      a.payment.subject.order.issued.atTime == c.order.order.issued.atTime),
  (match a.payment.subject.order.route with
  | .throughInitiation name established =>
    if name != a.parties.initiationProvider && established == .yes then
      fact authorizationSource "Zwei abweichende Auslösedienste sind für genau dieselbe Zahlungsakte positiv belegt" .disputed
    else fact authorizationSource "Derselbe tatsächliche Auslösedienst ist für die ausgeführte Zahlung belegt" established
  | .unknown => gap authorizationSource "Auslösungsweg der zugrunde liegenden tatsächlich ausgeführten Zahlung"
  | _ => fact authorizationSource "Auslösungsakte und Ausführungsakte widersprechen sich beim Auslösungsweg" .disputed),
  (if a.payment.relationship.contract.concluded.name == c.order.context.contract.concluded.name &&
      a.payment.relationship.contract.concluded.atTime == c.order.context.contract.concluded.atTime then .top else
    fact authorizationSource "Ausführungsakte und Regressakte nennen zum selben Vertragsverhältnis verschiedene Schlussereignisse" .disputed),
  chronology authorizationSource [c.order.context.contract.concluded,a.payment.relationship.contract.concluded,
    c.order.order.issued,a.payment.executed.event],
  fact authorizationSource "Kontoführer und Auslösedienst streiten um die Autorisierung genau dieser ausgeführten Zahlung"
    a.whetherActuallyExecutedPaymentWasAuthorizedIsDisputed]

def AuthorizationDispute.authenticationProved (a : AuthorizationDispute) (c : PaymentTransferContext.Context)
    (review : PaymentAuthorizationProof.InstrumentCheck) : Guard := .all [
  a.burden c,.check "Authentifizierungsnachweis stammt vom Auslösedienst im eigenen Verantwortungsbereich"
    (review.producer == a.parties.initiationProvider && review.role == .paymentInitiationProvider),
  review.authenticated ⟨a.payment,a.parties.accountServicer,c.order.payment.payer,.yes⟩]

def AuthorizationDispute.recordingProved (a : AuthorizationDispute) (c : PaymentTransferContext.Context)
    (records : TechnicalRecords) : Guard := .all [
  a.burden c,records.provesRecording c a.parties.initiationProvider recordingAuthSource,
  chronology recordingAuthSource [c.order.order.issued,a.payment.executed.event,records.recording.event]]

def AuthorizationDispute.noDisruptionProved (a : AuthorizationDispute) (c : PaymentTransferContext.Context)
    (records : TechnicalRecords) : Guard := .all [
  a.burden c,records.provesNoDisruption c a.parties.initiationProvider undisturbedAuthSource]

structure ExecutionDispute where
  parties : InterProviderDispute
  whetherThisPaymentWasProperlyExecutedIsDisputed : Evidence := .unknown
  deriving Repr

def ExecutionDispute.burden (a : ExecutionDispute) (c : PaymentTransferContext.Context) : Guard := .all [
  a.parties.bound c receiptSource,
  fact receiptSource "Ordnungsgemäße Ausführung dieses Vorgangs ist zwischen Kontoführer und Auslösedienst konkret streitig"
    a.whetherThisPaymentWasProperlyExecutedIsDisputed]

def ExecutionDispute.receiptProved (a : ExecutionDispute) (c : PaymentTransferContext.Context) (r : Receipt)
    (calendar : Calendar) : Guard := .all [
  a.burden c,
  .check "Der konkret nachgewiesene Zugang erfolgte beim zuständigen Kontoführer und ist kein bloßer Versand an einen Mittler"
    (r.provider == a.parties.accountServicer),
  r.ordinarilyEffectiveByAssessment c.order calendar]

def ExecutionDispute.recordingProved (a : ExecutionDispute) (c : PaymentTransferContext.Context)
    (records : TechnicalRecords) : Guard := .all [
  a.burden c,records.provesRecording c a.parties.initiationProvider recordingExecutionSource]

def ExecutionDispute.noDisruptionProved (a : ExecutionDispute) (c : PaymentTransferContext.Context)
    (records : TechnicalRecords) : Guard := .all [
  a.burden c,records.provesNoDisruption c a.parties.initiationProvider undisturbedExecutionSource]

def ExecutionDispute.proofSatisfied (a : ExecutionDispute) (c : PaymentTransferContext.Context) (r : Receipt)
    (calendar : Calendar) (records : TechnicalRecords) : Guard := .all [
  a.receiptProved c r calendar,a.recordingProved c records,a.noDisruptionProved c records,
  chronology receiptSource [c.order.order.issued,r.actual.event,records.recording.event]]

end GermanLegalLean.BGB.PaymentProviderRecourse
