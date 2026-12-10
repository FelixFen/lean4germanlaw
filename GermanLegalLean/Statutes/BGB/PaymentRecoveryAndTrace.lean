import GermanLegalLean.Statutes.BGB.PaymentExecutionRemedies
import GermanLegalLean.Statutes.BGB.PaymentCustomerIdentifiers

namespace GermanLegalLean.BGB.PaymentRecoveryAndTrace

open PaymentExecutionRemedies
open PaidBusinessManagement (fact gap chronology)
open PaymentTransferAmounts (ComponentReference)
open PaymentServiceAgreements (DatedEvent Fee ordered)
open PaymentCustomerIdentifiers (IdentifierEntry IdentifierScheme Execution CodeMatch Target)
open Obligations (Datum)

structure WrongCodeExecution where
  subject : ComponentReference
  payerEntry : IdentifierEntry
  scheme : IdentifierScheme
  paymentExecuted : Execution
  resolved : Datum CodeMatch
  intendedDestination : Datum Target
  payeeProviderOfErroneouslyPaidRecipient : String
  actualRecipientProviderLegallyIdentifiedForThisPayment : Evidence := .unknown
  erroneousUserEntryIsLegallyAssigned : Evidence := .unknown
  deriving Repr

def WrongCodeExecution.bound (w : WrongCodeExecution) (d : Dossier) : Guard :=
  let c := d.component
  .all [
    d.base recoverySource,.deny (d.receiptForExecution.removesReceipt c),
    w.subject.matches c recoverySource,
    .check "Fehlerhafte Kennung stammt vom konkret erstattungs- oder wiederbeschaffungsberechtigten Zahler"
      (w.payerEntry.user == c.order.payment.payer && !w.payeeProviderOfErroneouslyPaidRecipient.isEmpty),
    w.paymentExecuted.properRegardingRecipient w.payerEntry w.scheme c.order w.resolved w.paymentExecuted.reachedRecipient.recipient,
    w.intendedDestination.checked "Für den genauen Auftrag wirklich beabsichtigter Zahlungsempfänger oder dessen Konto" [wrongCodeSource] fun expected =>
      .check "Rechtlich beabsichtigte Zuordnung unterscheidet sich vom tatsächlich mit der angegebenen Kennung ermittelten Ziel"
        (expected.identified && expected.kind == w.paymentExecuted.reachedRecipient.kind &&
          expected != w.paymentExecuted.reachedRecipient),
    fact wrongCodeSource "Die konkrete Forderung wird durch eine dem Nutzer rechtlich zurechenbare fehlerhafte Kennungsangabe beeinflusst"
      w.erroneousUserEntryIsLegallyAssigned,
    fact cooperationSource "Beim Anbieter des tatsächlich durch die falsche Kennung ermittelten Empfängers ist der betroffene Zahlungsteil konkret zugeordnet"
      w.actualRecipientProviderLegallyIdentifiedForThisPayment]

def WrongCodeExecution.reviewForAmount (w : WrongCodeExecution) (d : Dossier) (lost : Datum Nat)
    (sameAmountPosition : Evidence) : IdentifierDefense :=
  .wrong ⟨w.subject,d.component.order.order.id,w.payerEntry.user,
    (if (w.bound d).established then .yes else if (w.bound d).established false then .no else .unknown),lost,sameAmountPosition⟩

structure EffortNotice where
  subject : ComponentReference
  requestedBy : String
  requestedFrom : String
  arrived : DatedEvent
  actualRequestForThisRecovery : Evidence := .unknown
  afterFailedPaymentAtSameMark : Evidence := .unknown
  deriving Repr

def EffortNotice.received (r : EffortNotice) (d : Dossier) (w : WrongCodeExecution) : Guard := .all [
  w.bound d,r.subject.matches d.component recoverySource,
  .check "Wiederbeschaffungsverlangen geht vom betroffenen Zahler an den eigenen Zahlungsdienstleister"
    (r.requestedBy == d.component.order.payment.payer && r.requestedFrom == d.component.order.context.scope.serviceProvider),
  r.arrived.observed d.component.order.context.contract.asOf "Wiederbeschaffungsverlangen ist tatsächlich beim zuständigen Auftragnehmer angekommen" recoverySource,
  chronology recoverySource [w.paymentExecuted.actual.event,r.arrived.event],
  ordered w.paymentExecuted.actual.event r.arrived.event r.afterFailedPaymentAtSameMark
    "Bemühungsverlangen folgt auf die konkret dokumentierte Ausführung mit fehlerhafter Kennung" recoverySource,
  fact recoverySource "Gegenstand des Verlangens sind Bemühungen der eigenen Bank um Wiedererlangung dieses Geldbetrags"
    r.actualRequestForThisRecovery]

structure RecoveryEfforts where
  subject : ComponentReference
  requestedBy : String
  actedBy : String
  worked : DatedEvent
  concreteMeasuresTakenWithinProviderMeans : Evidence := .unknown
  followingRelevantRequestAtSameMark : Evidence := .unknown
  deriving Repr

def RecoveryEfforts.fulfilled (r : RecoveryEfforts) (d : Dossier) (w : WrongCodeExecution) (ask : EffortNotice) : Guard := .all [
  ask.received d w,r.subject.matches d.component recoverySource,
  .check "Tatsächlich bemüht sich der für den betroffenen Zahler zuständige Dienstleister um den genau zugeordneten Betrag"
    (r.requestedBy == ask.requestedBy && r.actedBy == ask.requestedFrom),
  r.worked.observed d.component.order.context.contract.asOf "Bemühungen zur Wiederbeschaffung dieser Zahlung wurden tatsächlich verwirklicht"
    recoverySource,
  chronology recoverySource [w.paymentExecuted.actual.event,ask.arrived.event,r.worked.event],
  ordered ask.arrived.event r.worked.event r.followingRelevantRequestAtSameMark
    "Bemühungen sind dem konkret an den Dienstleister gerichteten Verlangen zeitlich zugeordnet" recoverySource,
  fact recoverySource "Die belegten Maßnahmen entsprechen im Einzelfall den tatsächlich vorhandenen Möglichkeiten dieses Dienstleisters"
    r.concreteMeasuresTakenWithinProviderMeans]

structure RecipientCooperation where
  subject : ComponentReference
  sentBy : String
  deliveredTo : String
  delivery : DatedEvent
  identifiesAllNecessaryRecoveryInformation : Evidence := .unknown
  cooperationAfterWrongExecutionAtSameMark : Evidence := .unknown
  deriving Repr

def RecipientCooperation.owed (r : RecipientCooperation) (d : Dossier) (w : WrongCodeExecution) : Guard := .all [
  w.bound d,r.subject.matches d.component cooperationSource,
  .check "Dienstleister des durch falsche Kennung bezeichneten Empfängers schuldet die Auskunft gegenüber dem Dienstleister des Zahlers"
    (r.sentBy == w.payeeProviderOfErroneouslyPaidRecipient && r.deliveredTo == d.component.order.context.scope.serviceProvider)]

def RecipientCooperation.fulfilled (r : RecipientCooperation) (d : Dossier) (w : WrongCodeExecution) : Guard := .all [
  r.owed d w,r.delivery.observed d.component.order.context.contract.asOf "Benötigte Informationen gehen dem Zahlerdienstleister tatsächlich zu"
    cooperationSource,
  chronology cooperationSource [w.paymentExecuted.actual.event,r.delivery.event],
  ordered w.paymentExecuted.actual.event r.delivery.event r.cooperationAfterWrongExecutionAtSameMark
    "Informationen dienen der Wiederbeschaffung gerade der ausgeführten konkreten Zahlung" cooperationSource,
  fact cooperationSource "Sämtliche nach dem konkreten Fall für die Wiedererlangung erforderlichen Informationen wurden übermittelt"
    r.identifiesAllNecessaryRecoveryInformation]

structure UnsuccessfulRecovery where
  subject : ComponentReference
  conclusion : DatedEvent
  adjudicatedImpossibilityEvenAfterAvailableCooperation : Evidence := .unknown
  afterEffortAtSameMark : Evidence := .unknown
  afterCooperationAtSameMark : Evidence := .unknown
  deriving Repr

def UnsuccessfulRecovery.bound (u : UnsuccessfulRecovery) (d : Dossier) (w : WrongCodeExecution)
    (ask : EffortNotice) (worked : RecoveryEfforts) (cooperation : RecipientCooperation) : Guard := .all [
  u.subject.matches d.component recoveryInformationSource,worked.fulfilled d w ask,cooperation.owed d w,
  u.conclusion.observed d.component.order.context.contract.asOf "Gesonderte Prüfung der tatsächlich verbleibenden Wiederbeschaffungsmöglichkeiten"
    recoveryInformationSource,
  chronology recoveryInformationSource [w.paymentExecuted.actual.event,ask.arrived.event,worked.worked.event,
    cooperation.delivery.event,u.conclusion.event],
  ordered worked.worked.event u.conclusion.event u.afterEffortAtSameMark
    "Feststellung der Unmöglichkeit setzt den konkreten vorherigen Wiederbeschaffungsversuch voraus" recoveryInformationSource,
  (if (cooperation.fulfilled d w).established then
    ordered cooperation.delivery.event u.conclusion.event u.afterCooperationAtSameMark
      "Verfügbare tatsächlich erteilte Auskünfte wurden bei den Bemühungen mitberücksichtigt" recoveryInformationSource
   else .top),
  fact recoveryInformationSource "Trotz einschlägiger rechtlich beurteilter Bemühungen, verfügbarer Informationen und Kooperationsmöglichkeiten ist die Wiedererlangung konkret nicht möglich"
    u.adjudicatedImpossibilityEvenAfterAvailableCooperation]

structure WrittenInformationRequest where
  subject : ComponentReference
  applicant : String
  addressedTo : String
  reached : DatedEvent
  submittedInLegalWrittenForm : Evidence := .unknown
  legallyRequestsInformationForRecoveryClaim : Evidence := .unknown
  availabilityOfRecoveryAlreadyAssessedAtSameMark : Evidence := .unknown
  deriving Repr

def WrittenInformationRequest.informationOwed (r : WrittenInformationRequest) (d : Dossier) (w : WrongCodeExecution)
    (ask : EffortNotice) (worked : RecoveryEfforts) (cooperation : RecipientCooperation) (failure : UnsuccessfulRecovery) : Guard := .all [
  failure.bound d w ask worked cooperation,r.subject.matches d.component recoveryInformationSource,
  .check "Schriftlicher Informationsantrag gelangt vom berechtigten Zahler zum eigenen Anbieter"
    (r.applicant == d.component.order.payment.payer && r.addressedTo == d.component.order.context.scope.serviceProvider),
  r.reached.observed d.component.order.context.contract.asOf "Der konkret auf Anspruchsgeltendmachung gerichtete Informationsantrag ging tatsächlich ein"
    recoveryInformationSource,
  chronology recoveryInformationSource [worked.worked.event,failure.conclusion.event,r.reached.event],
  ordered failure.conclusion.event r.reached.event r.availabilityOfRecoveryAlreadyAssessedAtSameMark
    "Antrag betrifft die bereits rechtlich geprüfte unmögliche Wiedererlangung dieses Betrags" recoveryInformationSource,
  fact recoveryInformationSource "Schriftform des konkreten Antrags ist nach der einschlägigen rechtlichen Formprüfung belegt"
    r.submittedInLegalWrittenForm,
  fact recoveryInformationSource "Antrag dient der konkreten Geltendmachung des Erstattungsanspruchs des Zahlers"
    r.legallyRequestsInformationForRecoveryClaim]

structure InformationToPayer where
  subject : ComponentReference
  sourceRequest : String
  sender : String
  recipient : String
  delivered : DatedEvent
  allAvailableForRecoveryAction : Evidence := .unknown
  receivesAfterRequestAtSameMark : Evidence := .unknown
  deriving Repr

def InformationToPayer.fulfilled (i : InformationToPayer) (r : WrittenInformationRequest) (d : Dossier) (owed : Guard) : Guard := .all [
  owed,i.subject.matches d.component recoveryInformationSource,
  .check "Auskunft wird auf konkreten Antrag dem betroffenen Zahler von seinem verpflichteten Anbieter erteilt"
    (i.sourceRequest == r.reached.event.name && i.sender == r.addressedTo && i.recipient == r.applicant),
  i.delivered.observed d.component.order.context.contract.asOf "Informationen sind dem genau betroffenen Zahler tatsächlich zugegangen"
    recoveryInformationSource,
  chronology recoveryInformationSource [r.reached.event,i.delivered.event],
  ordered r.reached.event i.delivered.event i.receivesAfterRequestAtSameMark
    "Belegte tatsächliche Information bezieht sich auf den zuvor zugegangenen Antrag" recoveryInformationSource,
  fact recoveryInformationSource "Die mitgeteilten Informationen umfassen alles dafür derzeit Verfügbare"
    i.allAvailableForRecoveryAction]

inductive RecoveryActivity where
  | efforts (notice : EffortNotice) (efforts : RecoveryEfforts)
  | cooperation (cooperation : RecipientCooperation)
  | claimantInformation (notice : WrittenInformationRequest) (response : InformationToPayer)
      (originalEffort : EffortNotice) (efforts : RecoveryEfforts)
      (cooperation : RecipientCooperation) (failure : UnsuccessfulRecovery)
  deriving Repr

def RecoveryActivity.withProof (a : RecoveryActivity) (d : Dossier) (w : WrongCodeExecution)
    (next : DatedEvent → Guard) : Guard :=
  match a with
  | .efforts ask made => .all [made.fulfilled d w ask,next made.worked]
  | .cooperation informed => .all [informed.fulfilled d w,next informed.delivery]
  | .claimantInformation ask answered route worked assistance failure => .all [
    answered.fulfilled ask d (ask.informationOwed d w route worked assistance failure),
    next answered.delivered]

def recoveryFeeOwed (d : Dossier) (w : WrongCodeExecution) (work : RecoveryActivity)
    (fee : Fee) (exactActivityLegallyChargeableToThisUser : Evidence) (next : Nat → Guard) : Guard :=
  let c := d.component.order.context
  work.withProof d w fun done =>
    let proper : Guard := .all [
      c.framework recoveryFeeSource,
      .check "Vereinbartes Entgelt ist dem konkreten Rahmenverhältnis und dem tatsächlichen Wiederbeschaffungsvorgang zugeordnet"
        (fee.scope == c.scope && fee.item == d.component.order.payment.id),
      chronology recoveryFeeSource [c.contract.concluded,fee.agreement,done.event],
      fact recoveryFeeSource "Die konkrete Tätigkeit ist nach § 675y Abs. 5 Satz 2 bis 4 in diesem Vertragsverhältnis entgeltfähig"
        exactActivityLegallyChargeableToThisUser]
    let reviewed : Fee := {fee with basis := .ancillary (.specificallyAssessed
      ⟨c.scope,d.component.order.payment.id,.recoveringFromWrongIdentifier,done.event,if proper.established then .yes else .unknown,.unknown⟩)}
    let result := reviewed.amountOwed c
    .all [proper,result.1,(match result.2 with
      | none => gap recoveryFeeSource "Zulässiger konkreter Betrag des Wiederbeschaffungsentgelts"
      | some amount => next amount)]

inductive OwnProvider where
  | payer
  | payee (role : PayeeRole)
  | initiator (relationship : PaymentServiceAgreements.Context)
  deriving Repr

def OwnProvider.withRelationship (o : OwnProvider) (d : Dossier) (source : String)
    (next : PaymentServiceAgreements.Context → Guard) : Guard :=
  let c := d.component
  match o with
  | .payer => next c.order.context
  | .payee side => .all [side.bound d source,next side.relationship]
  | .initiator relationship =>
    match c.order.order.route with
    | .throughInitiation provider recognized => .all [
      relationship.common source,relationship.temporal.current c.order.payment.id relationship.evaluated source,
      .check "Anfragender Zahlungsdienstnutzer und Anbieter sind im konkreten Auslösedienstvertrag rechtlich zugeordnet"
        (relationship.scope.user == c.order.payment.payer && relationship.scope.serviceProvider == provider &&
          relationship.evaluated.tick? == c.order.context.evaluated.tick?),
      fact source "Bezeichneter Anbieter ist am Zahlungsvorgang tatsächlich als Auslösedienst beteiligt" recognized,
      next relationship]
    | .unknown => gap source "Ob der konkret bezeichnete Zahlungsdienstleister rechtlich tatsächlich als Auslösedienst beteiligt war"
    | .disputed => fact source "Rechtlich einschlägiger Auslösedienst ist streitig" .disputed
    | _ => .bottom

def OwnProvider.withParties (o : OwnProvider) (d : Dossier) (source : String)
    (next : String → String → Guard) : Guard :=
  o.withRelationship d source fun relationship => next relationship.scope.user relationship.scope.serviceProvider

inductive CostType where
  | fee | interest
  deriving Repr

inductive CostAction where
  | invoiced | debitedToPaymentAccount
  deriving Repr

structure IncidentCost where
  subject : ComponentReference
  ownProvider : OwnProvider
  subscriber : String
  chargedBy : String
  kind : CostType
  action : CostAction
  occurred : DatedEvent
  paymentAccountForCharge : Datum (Option PaymentServiceAgreements.Account)
  amountMinorUnits : Datum Nat
  exactlyCausedByTheDefectiveOrMissingExecution : Evidence := .unknown
  deriving Repr

def IncidentCost.withRepayment (a : IncidentCost) (d : Dossier) (b : ExecutionProblem) (next : Nat → Guard) : Guard := .all [
  d.base chargesSource,.deny (d.receiptForExecution.removesReceipt d.component),
  a.subject.matches d.component chargesSource,b.notOrIncorrect d chargesSource,
  a.ownProvider.withRelationship d chargesSource fun relationship => .all [
    .check "Entgelt oder Zins wurde dem konkret betroffenen Nutzer durch seinen eigenen Zahlungsdienstleister in Rechnung gestellt oder belastet"
      (relationship.scope.user == a.subscriber && relationship.scope.serviceProvider == a.chargedBy),
    fact chargesSource "Der rechtliche Anspruch betrifft einen tatsächlich individuell berechneten Zins oder ein individuell berechnetes Entgelt"
      (match a.kind with | .interest | .fee => .yes),
    a.occurred.observed d.component.order.context.contract.asOf
      (match a.action with | .invoiced => "Entgelt oder Zins ist für die konkrete Zahlung tatsächlich in Rechnung gestellt"
                           | .debitedToPaymentAccount => "Entgelt oder Zins wurde auf das Konto des Nutzers tatsächlich gebucht") chargesSource,
    (match a.action with
    | .invoiced => .top
    | .debitedToPaymentAccount =>
      a.paymentAccountForCharge.checked "Tatsächlich belastetes Zahlungskonto für das konkrete Entgelt oder den Zins" [chargesSource] fun
        | none => .bottom
        | some account => .all [account.belongs relationship.scope chargesSource,
          .check "Belastetes Zahlungskonto ist für den individuell gebundenen Zahlungsdienstnutzer bestimmt"
            (account.namedHolders.contains relationship.scope.user)]),
    chronology chargesSource [d.component.order.order.issued,a.occurred.event],
    fact chargesSource "Entgelt oder Zins hängt rechtlich mit der nicht oder fehlerhaft ausgeführten konkreten Zahlung zusammen"
      a.exactlyCausedByTheDefectiveOrMissingExecution,
    a.amountMinorUnits.checked "Maßgeblicher individueller Entgelt- oder Zinsbetrag" [chargesSource] fun amount =>
      .all [.check "Nur tatsächlich positiv berechnete oder belastete Kosten werden erstattet" (amount > 0),next amount]]]

structure TraceRequest where
  subject : ComponentReference
  ownerOfService : OwnProvider
  requester : String
  recipient : String
  arrived : DatedEvent
  properRequestToTraceThisOrder : Evidence := .unknown
  afterOrderAtSameMark : Evidence := .unknown
  deriving Repr

def TraceRequest.owed (r : TraceRequest) (d : Dossier) (b : ExecutionProblem) : Guard := .all [
  d.base traceSource,.deny (d.receiptForExecution.removesReceipt d.component),
  r.subject.matches d.component traceSource,b.notOrIncorrect d traceSource,
  r.ownerOfService.withParties d traceSource fun who provider => .all [
    .check "Verlangen stammt vom auslösenden Zahlungsdienstnutzer oder von dem Nutzer, über den die Zahlung ausgelöst wurde"
      (r.requester == who && r.recipient == provider),
    .any [
      .all [d.payerTriggered traceSource,.check "Anfrage gehört zur Zahlerseite des Auslösungswegs" (who == d.component.order.payment.payer)],
      .all [d.payeeTriggered traceSource,.check "Anfrage gehört zur Empfängerseite des Auslösungswegs" (who == d.component.order.payment.payee)]],
    r.arrived.observed d.component.order.context.contract.asOf "Nachverfolgungsverlangen hat den konkret verantwortlichen Dienstleister erreicht"
      traceSource,
    chronology traceSource [d.component.order.order.issued,r.arrived.event],
    ordered d.component.order.order.issued r.arrived.event r.afterOrderAtSameMark
      "Nachforschung bezieht sich auf einen bereits erteilten konkreten Auftrag" traceSource,
    fact traceSource "Angefragter Dienstleister soll genau den bezeichneten Zahlungsauftrag tatsächlich nachvollziehen"
      r.properRequestToTraceThisOrder]]

structure TracingOutcome where
  subject : ComponentReference
  traced : DatedEvent
  notified : DatedEvent
  notifier : String
  addressee : String
  resultConcernsPreciselyThisPayment : Evidence := .unknown
  actualResultCommunicated : Evidence := .unknown
  traceAfterRequestAtSameMark : Evidence := .unknown
  communicationAfterTraceAtSameMark : Evidence := .unknown
  deriving Repr

def TracingOutcome.fulfilled (a : TracingOutcome) (r : TraceRequest) (d : Dossier) (b : ExecutionProblem) : Guard := .all [
  r.owed d b,a.subject.matches d.component traceSource,
  .check "Ergebnis der Nachforschung stammt vom zuständigen Anbieter und geht gerade dem anfragenden Zahlungsdienstnutzer zu"
    (a.notifier == r.recipient && a.addressee == r.requester),
  a.traced.observed d.component.order.context.contract.asOf "Konkreter Zahlungsauftrag wurde tatsächlich nachvollzogen" traceSource,
  a.notified.observed d.component.order.context.contract.asOf "Ergebnis wurde dem konkret anfragenden Nutzer tatsächlich mitgeteilt" traceSource,
  chronology traceSource [d.component.order.order.issued,r.arrived.event,a.traced.event,a.notified.event],
  ordered r.arrived.event a.traced.event a.traceAfterRequestAtSameMark
    "Tatsächliche Nachforschung ist dem zuvor zugegangenen konkreten Verlangen zugeordnet" traceSource,
  ordered a.traced.event a.notified.event a.communicationAfterTraceAtSameMark
    "Tatsächliche Mitteilung enthält das Ergebnis der vorherigen Nachforschung" traceSource,
  fact traceSource "Das ermittelte Ergebnis behandelt genau den bezeichneten Zahlungsauftrag" a.resultConcernsPreciselyThisPayment,
  fact traceSource "Belegte Mitteilung nennt das tatsächliche Ergebnis der konkreten Nachforschung" a.actualResultCommunicated]

end GermanLegalLean.BGB.PaymentRecoveryAndTrace
