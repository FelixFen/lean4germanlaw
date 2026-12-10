import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstruments

namespace GermanLegalLean.BGB.PaymentAuthorization

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceAgreements (Transaction Order ordered)
open PaymentFrameworkProtection (Application)
open SmallValuePaymentInstruments (Deviation SmallInstrument)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev effectSource := "bgb.675j.1.1.payment-effective-for-payer-only-with-authorization"
abbrev previousSource := "bgb.675j.1.2.prior-consent"
abbrev approvalSource := "bgb.675j.1.2.subsequent-approval-if-prearranged"
abbrev formSource := "bgb.675j.1.3.agreement-on-means-and-manner-of-consent"
abbrev instrumentSource := "bgb.675j.1.4.agreement-on-identified-payment-instrument"
abbrev revocationSource := "bgb.675j.2.1.payer-revokes-notice-to-provider-while-order-revocable"
abbrev seriesSource := "bgb.675j.2.2.revoking-series-consent-removes-authorization-for-later-payments"

structure Subject where
  scope : Reference
  transaction : Transaction
  order : Order
  executed : Datum (Option Occurrence)
  belongsToSeries : Datum (Option String)
  theAssignmentsLegallyMatchThePayersPayment : Evidence := .unknown
  recordedOrderBeforeExecutionAtSharedMark : Evidence := .unknown
  deriving Repr

def Subject.identified (s : Subject) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  c.bound source,
  .check "Gegenstand ist die genau bezeichnete Zahlung im Konto- oder Dienstverhältnis des Zahlers"
    (s.scope == c.scope && s.transaction.payer == s.scope.user && (c.role == .payer || c.role == .both)),
  .check "Technisch zugeordneter Auftrag und Zahlungsinhalt sind erfasst"
    (s.order.scope == s.scope && s.order.payment == s.transaction.id && !s.order.id.isEmpty),
  s.transaction.identifiedMovement,
  fact source "Tatsächlich geprüfter Vorgang und Zahlungsauftrag sind dem konkreten Zahler zugeordnet"
    s.theAssignmentsLegallyMatchThePayersPayment]

def Subject.execution (s : Subject) (c : PaymentServiceAgreements.Context) (source : String)
    (check : Occurrence → Guard) : Guard :=
  s.executed.checked "Tatsächliche Ausführung des konkret bezeichneten Zahlungsvorgangs" [source] fun
    | none => fact source "Konkreter Zahlungsvorgang wurde ausgeführt" .no
    | some event => .all [
      s.transaction.qualifies,
      .check "Ausführungsereignis ist konkret bezeichnet" !event.name.isEmpty,
      event.observed c.contract.asOf "Zahlung wurde tatsächlich ausgeführt" [source],
      chronology source [c.contract.concluded,s.order.issued,event],
      (match s.order.issued.established with
      | .yes => ordered s.order.issued event s.recordedOrderBeforeExecutionAtSharedMark
          "Positiv belegte technische Auftragserteilung ist nicht jünger als ihre zugeordnete Ausführung" source
      | .disputed => fact source "Die zugeordnete Auftragserteilung zur ausgeführten Zahlung ist streitig" .disputed
      | _ => .top),
      check event]

inductive Extent where
  | singleOrder (order : String)
  | series (identifier : String)
  deriving BEq, Repr

def Extent.includes (extent : Extent) (s : Subject) (source : String) : Guard :=
  match extent with
  | .singleOrder order => .check "Zustimmung bezeichnet genau diesen Zahlungsauftrag" (!order.isEmpty && order == s.order.id)
  | .series id => .all [
    .check "Zahlungsserie ist bezeichnet" !id.isEmpty,
    s.belongsToSeries.checked "Zugehörigkeit dieses Auftrags zur genau bestimmten Zahlungsserie" [source] fun
      | none => fact source "Einzelzahlung ist von der bezeichneten Serie erfasst" .no
      | some actual => .check "Auftrag gehört zur konkret zugestandenen Zahlungsserie" (id == actual)]

inductive Channel where
  | procedure (name : String)
  | instrument (specific : InstrumentReference)
  | unknown | disputed
  deriving Repr

structure MethodAgreement where
  scope : Reference
  agreement : Occurrence
  channel : Channel
  agreedBetweenProviderAndPayer : Evidence := .unknown
  deriving Repr

def MethodAgreement.procedureAdmitted (a : MethodAgreement) (name : String) : Guard :=
  match a.channel with
  | .procedure chosen =>
    .check "Genutzte Form und Vorgehensweise entsprechen der konkret vereinbarten Methode" (!name.isEmpty && name == chosen)
  | .instrument _ => fact formSource "Diese andere Form ist vereinbart" .no
  | .unknown => gap formSource "Vereinbarte Form und Vorgehensweise für genau diese Zustimmung"
  | .disputed => fact formSource "Geeignete ausdrücklich vereinbarte Form der Zustimmung ist streitig" .disputed

def MethodAgreement.instrumentAdmitted (a : MethodAgreement) (i : Instrument) : Guard :=
  match a.channel with
  | .instrument chosen => .check "Verwendet wird genau das vereinbarte Zahlungsinstrument" (chosen == i.ref)
  | .procedure _ => fact instrumentSource "Zustimmung mittels dieses Instruments ist vereinbart" .no
  | .unknown => gap instrumentSource "Vereinbarung zur Autorisierung mittels genau dieses Zahlungsinstruments"
  | .disputed => fact instrumentSource "Vereinbarung zur Zustimmung mittels des Instruments ist streitig" .disputed

inductive UsedChannel where
  | procedure (name : String)
  | instrument (specific : Instrument) (payerUsedItForThisConsent : Evidence)
  | unknown | disputed
  deriving Repr

structure ApprovalAgreement where
  scope : Reference
  extent : Extent
  agreement : Occurrence
  allowsSubsequentApprovalForThesePayments : Evidence := .unknown
  beforeApprovalAtSharedMark : Evidence := .unknown
  beforeExecutionAtSharedMark : Evidence := .unknown
  deriving Repr

inductive ApprovalProfile where
  | priorToApproval
  | priorToExecution
  | legallyOpenIfDifferent
  deriving Repr

inductive Timing where
  | priorConsent (beforeExecutionAtSharedMark : Evidence)
  | subsequentApproval (agreement : ApprovalAgreement) (afterExecutionAtSharedMark : Evidence)
      (profile : ApprovalProfile)
  | unknown | disputed
  deriving Repr

structure Grant where
  scope : Reference
  id : String
  extent : Extent
  issuer : String
  made : Occurrence
  channel : UsedChannel
  method : MethodAgreement
  timing : Timing
  actualAndLegalPayerConsentIsProven : Evidence := .unknown
  methodAgreementBeforeConsentAtSharedMark : Evidence := .unknown
  instrumentAgreedBeforeConsentAtSharedMark : Evidence := .unknown
  deriving Repr

def Grant.methodSatisfied (g : Grant) (c : PaymentServiceAgreements.Context) : Guard := .all [
  .check "Frühere Vereinbarung zu Art und Weise der Zustimmung betrifft genau diese Vertragsparteien"
    (g.method.scope == c.scope && g.scope == c.scope && !g.method.agreement.name.isEmpty),
  g.method.agreement.observed c.contract.asOf "Zahlungsdienstleister und Zahler legen Art und Weise der Zustimmung fest" [formSource],
  fact formSource "Vereinbarung bindet genau diesen Zahler und dessen Zahlungsdienstleister" g.method.agreedBetweenProviderAndPayer,
  chronology formSource [c.contract.concluded,g.method.agreement,g.made],
  ordered g.method.agreement g.made g.methodAgreementBeforeConsentAtSharedMark
    "Form der Zustimmung ist bei Abgabe bereits vereinbart" formSource,
  match g.channel with
  | .procedure name => g.method.procedureAdmitted name
  | .instrument tool used => .all [
      g.method.instrumentAdmitted tool,
      tool.agreedUnder c instrumentSource,
      chronology instrumentSource [c.contract.concluded,tool.agreement,g.method.agreement,g.made],
      ordered tool.agreement g.made g.instrumentAgreedBeforeConsentAtSharedMark
        "Instrument ist schon zum Zeitpunkt der behaupteten Zustimmung wirksam vereinbart" instrumentSource,
      fact instrumentSource "Genau der Zahler hat das Instrument für die konkrete Zustimmung verwendet" used]
  | .unknown => gap formSource "Tatsächlich verwendete Methode dieser Zustimmung"
  | .disputed => fact formSource "Konkrete Methode der geprüften Zustimmung ist streitig" .disputed]

private def ApprovalAgreement.coverage (a : ApprovalAgreement) (s : Subject) (g : Grant)
    (actual : Occurrence) (c : PaymentServiceAgreements.Context) (profile : ApprovalProfile) : Guard :=
  let beforeApproval := ordered a.agreement g.made a.beforeApprovalAtSharedMark
    "Genehmigungsmöglichkeit ist vor konkreter Genehmigung vereinbart" approvalSource
  let beforeExecution := ordered a.agreement actual a.beforeExecutionAtSharedMark
    "Abrede zur Genehmigung besteht schon vor Ausführung" approvalSource
  .all [
    .check "Abrede der späteren Genehmigung gehört genau diesem Zahlungsdienstverhältnis an" (a.scope == g.scope),
    a.extent.includes s approvalSource,
    a.agreement.observed c.contract.asOf "Konkrete Abrede zur Genehmigung ist durch Zahler und Dienstleister getroffen" [approvalSource],
    chronology approvalSource [c.contract.concluded,g.method.agreement,a.agreement,g.made,actual],
    fact approvalSource "Die frühere Abrede trägt diese konkrete Genehmigung nach Zahlungsausführung"
      a.allowsSubsequentApprovalForThesePayments,
    beforeApproval,
    match profile with
    | .priorToApproval => .top
    | .priorToExecution => beforeExecution
    | .legallyOpenIfDifferent =>
      if beforeExecution.established then beforeExecution
      else gap approvalSource "Ob die vor Genehmigung, aber nach Ausführung belegte Abrede nach § 675j genügt, ist für diesen Fall offen"]

def Grant.base (g : Grant) (s : Subject) (c : PaymentServiceAgreements.Context) : Guard := .all [
  s.identified c effectSource,
  .check "Zustimmung stammt vom konkreten Zahler und trägt eine eindeutige Aktenkennung"
    (g.scope == s.scope && g.issuer == s.transaction.payer && !g.id.isEmpty && !g.made.name.isEmpty),
  g.extent.includes s effectSource,
  g.made.observed c.contract.asOf "Die konkrete Zustimmung ist erklärt" [effectSource],
  fact effectSource "Die Erklärung ist dem Zahler zuzurechnen und für genau diese Zahlung gesetzlich als Zustimmung wirksam"
    g.actualAndLegalPayerConsentIsProven,
  g.methodSatisfied c]

def Grant.authorizesAtExecution (g : Grant) (s : Subject) (c : PaymentServiceAgreements.Context) : Guard := .all [
  g.base s c,
  s.execution c effectSource fun executed =>
    match g.timing with
    | .priorConsent same => .all [
      chronology previousSource [c.contract.concluded,s.order.issued,g.method.agreement,g.made,executed],
      ordered g.made executed same "Einwilligung geht der Ausführung voraus" previousSource]
    | .subsequentApproval earlier same profile => .all [
      ordered executed g.made same "Genehmigung folgt der bereits ausgeführten Zahlung" approvalSource,
      earlier.coverage s g executed c profile]
    | .unknown => gap effectSource "Zeitpunkt und rechtlicher Weg der Zustimmung zum Zahlungsvorgang"
    | .disputed => fact effectSource "Einwilligung oder Genehmigung der Zahlung ist streitig" .disputed]

inductive Revocability where
  | decidedUnderSection675p (order : String) (orderIsLegallyRevocableAtReceipt : Evidence)
  | withSmallInstrument (order : String) (ordinaryRevocability : Evidence) (deviation : Deviation) (instrument : SmallInstrument)
  | unknown | disputed
  deriving Repr

structure Withdrawal where
  scope : Reference
  id : String
  issuer : String
  receiver : String
  target : Extent
  received : Occurrence
  qualifiesAtItsReceipt : Evidence := .unknown
  followsConsentAtSharedMark : Evidence := .unknown
  beforeExecutionAtSharedMark : Evidence := .unknown
  revocable : Revocability
  law : Application
  deriving Repr

private def Revocability.permits (r : Revocability) (w : Withdrawal) (s : Subject)
    (c : PaymentServiceAgreements.Context) : Guard :=
  match r with
  | .decidedUnderSection675p order revocable => .all [
    .check "Revokabilitätsprüfung betrifft genau den Zahlungsauftrag" (order == s.order.id),
    fact revocationSource "Der konkrete Zahlungsauftrag ist bei Zugang des Widerrufs nach § 675p widerruflich" revocable]
  | .withSmallInstrument order ordinary d small => .all [
    .check "Kleinbetragsprüfung betrifft genau denselben Widerruf und Auftrag"
      (order == s.order.id && d.caseId == order && d.affected.name == w.received.name &&
        d.affected.atTime == w.received.atTime),
    fact revocationSource "Nach der allgemeinen Prüfung zu § 675p ist der bestimmte Auftrag widerruflich" ordinary,
    .deny (d.permitted small c .revocation)]
  | .unknown => gap revocationSource "Rechtlich konkrete Widerruflichkeit nach § 675p oder begrenzter Kleinbetragsvereinbarung"
  | .disputed => fact revocationSource "Widerruflichkeit des Zahlungsauftrags bei Erklärungsempfang ist streitig" .disputed

def Withdrawal.bound (w : Withdrawal) (g : Grant) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  .check "Der konkrete Widerruf derselben Zustimmung kommt vom Zahler und ist an dessen Zahlungsdienstleister gerichtet"
    (w.scope == g.scope && w.issuer == c.scope.user && w.receiver == c.scope.serviceProvider &&
      !w.id.isEmpty && !w.received.name.isEmpty && w.target == g.extent),
  w.received.observed c.contract.asOf "Der Zahlungsdienstleister empfängt den bestimmten Widerruf" [source],
  chronology source [c.contract.concluded,g.made,w.received],
  ordered g.made w.received w.followsConsentAtSharedMark
    "Tatsächlicher Widerruf erfolgt nach der konkret bezeichneten Zustimmung" source,
  fact source "Konkrete Erklärung ist dem Zahler zurechenbar und als Widerruf der bezeichneten Zustimmung rechtlich zugegangen"
    w.qualifiesAtItsReceipt]

def Withdrawal.revokesIndividual (w : Withdrawal) (g : Grant) (s : Subject) (c : PaymentServiceAgreements.Context) : Guard := .all [
  g.base s c,
  w.bound g c revocationSource,
  .check "Widerrufen ist die konkret zugeordnete Zustimmung zum Einzelauftrag"
    (w.target == .singleOrder s.order.id),
  w.law.inStatutoryForm c ⟨'j',2,1⟩ w.id w.received.atTime,
  w.revocable.permits w s c]

def Withdrawal.seriesRemovesAuthorization (w : Withdrawal) (g : Grant) (s : Subject)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  g.base s c,
  w.bound g c seriesSource,
  (match w.target with | .series _ => .top | .singleOrder _ => .bottom),
  w.law.inStatutoryForm c ⟨'j',2,2⟩ w.id w.received.atTime,
  s.execution c seriesSource fun occurred => .all [
    chronology seriesSource [c.contract.concluded,g.made,w.received,occurred],
    ordered w.received occurred w.beforeExecutionAtSharedMark
      "Die konkret geprüfte Serienzahlung folgt auf den Widerruf der Serienzustimmung" seriesSource]]

structure File where
  scope : Reference
  order : String
  selectedConsent : Datum (Option Grant)
  withdrawals : List Withdrawal
  withdrawalsReviewedForExactConsent : Evidence := .unknown
  deriving Repr

def File.paymentAuthorized (f : File) (s : Subject) (c : PaymentServiceAgreements.Context) : Guard :=
  let exact := f.scope == s.scope && f.order == s.order.id
  if !exact then gap effectSource "Zustimmungs- und Widerrufsakte für genau diese Zahlung"
  else f.selectedConsent.checked "Tatsächlich erkannte Zustimmung für genau diesen Zahlungsvorgang" [effectSource] fun
    | none => .all [s.identified c effectSource,fact effectSource "Zustimmung zum konkreten Zahlungsvorgang ist festgestellt" .no]
    | some actual =>
      let relevant := f.withdrawals.filter fun w => w.scope == s.scope && w.target == actual.extent &&
        w.issuer == c.scope.user && w.receiver == c.scope.serviceProvider
      let consistent := chronology effectSource ([c.contract.concluded,actual.made] ++ relevant.map (·.received))
      if !consistent.established then consistent
      else .all [
        actual.authorizesAtExecution s c,
        fact effectSource "Widersprechende oder widerrufende Erklärungen sind für genau diese Zustimmung bis zur Bewertung geprüft"
          f.withdrawalsReviewedForExactConsent,
        .deny (.any (relevant.map fun w =>
          .any [w.revokesIndividual actual s c,w.seriesRemovesAuthorization actual s c]))]

end GermanLegalLean.BGB.PaymentAuthorization
