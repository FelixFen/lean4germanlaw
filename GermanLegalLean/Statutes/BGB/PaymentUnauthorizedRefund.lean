import GermanLegalLean.Statutes.BGB.PaymentAuthorization
import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstruments

namespace GermanLegalLean.BGB.PaymentUnauthorizedRefund

open PaidBusinessManagement (fact gap chronology)
open PaymentAuthorization (Grant)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentOrderAccess (Calendar before lastMoment)
open PaymentServiceScope (Reference)
open SmallValuePaymentInstruments (SmallInstrument Deviation Position ElectronicAssessment)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

abbrev expenseSource := "bgb.675u.1.no-provider-reimbursement-for-unauthorized-payment"
abbrev refundSource := "bgb.675u.2.prompt-refund-of-payment-amount"
abbrev restoreSource := "bgb.675u.2.restore-account-position-as-without-debit"
abbrev clockSource := "bgb.675u.3.prompt-performance-by-next-business-day-after-report-or-knowledge"
abbrev suspicionSource := "bgb.675u.4.written-grounded-payer-fraud-report-triggers-prompt-review"
abbrev clearanceSource := "bgb.675u.4.perform-if-fraud-suspicion-is-not-confirmed"
abbrev servicingProviderSource := "bgb.675u.5.account-servicing-provider-remains-responsible-with-payment-initiator"

inductive AuthorizationReview where
  | identifiedLack (authorizationDefinitelyAbsentForThisPayment : Evidence)
  | supportedAuthorization (grant : Grant)
  | unknown | disputed
  deriving Repr

structure Case where
  relationship : PaymentServiceAgreements.Context
  subject : PaymentAuthorization.Subject
  executed : DatedEvent
  legalReview : AuthorizationReview
  originalAmountMinorUnits : Datum Nat
  actualBankActedForPayer : Evidence := .unknown
  deriving Repr

def Case.completed (c : Case) (source : String) : Guard := .all [
  c.relationship.common source,
  c.relationship.temporal.current c.subject.transaction.id c.relationship.evaluated source,
  .check "Ausgeführter Zahlungsvorgang gehört zum vertraglich zugeordneten Zahlungsdienstleister des Zahlers"
    (c.subject.scope == c.relationship.scope && c.subject.transaction.payer == c.relationship.scope.user &&
      (c.relationship.role == .payer || c.relationship.role == .both)),
  .check "Technische Auftragsakte erfasst genau diese schuldrechtlich zugeordnete Zahlung"
    (c.subject.order.scope == c.subject.scope && c.subject.order.payment == c.subject.transaction.id &&
      !c.subject.order.id.isEmpty),
  fact source "Geprüfte Zahlung und technische Auftragsakte sind demselben Zahler tatsächlich und rechtlich zugeordnet"
    c.subject.theAssignmentsLegallyMatchThePayersPayment,
  fact source "Geprüfter Anbieter ist der für den Zahler verantwortliche Zahlungsdienstleister" c.actualBankActedForPayer,
  match c.subject.executed with
  | .found none => fact source "Ausgeführter Zahlungsauftrag und dokumentierte Ausführung sind unterschiedlich belegt"
      (if c.executed.event.established == .yes then .disputed else .no)
  | _ => c.subject.execution c.relationship source fun happened => .all [
    c.executed.observed c.relationship.contract.asOf "Die tatsächlich ausgeführte Zahlung ist für diese Rechtsfolge konkret datiert" source,
    chronology source [c.relationship.contract.concluded,c.subject.order.issued,c.executed.event,happened],
    .check "Datierte Ausführung gehört genau zu dem in der Autorisierungsakte bestätigten Vorgang"
      (happened.name == c.executed.event.name && happened.atTime == c.executed.event.atTime)]]

def Case.unauthorized (c : Case) (source : String) : Guard := .all [
  c.completed source,
  match c.legalReview with
  | .identifiedLack confirmed =>
    fact source "Fehlen der rechtlich erforderlichen Zustimmung für genau diese ausgeführte Zahlung ist positiv festgestellt" confirmed
  | .supportedAuthorization g =>
    let positive := g.authorizesAtExecution c.subject c.relationship
    if positive.established then fact source "Für genau diesen ausgeführten Zahlungsvorgang ist wirksame Autorisierung belegt" .no
    else if positive.established false then gap source "Aus dem Scheitern dieses Zustimmungsbelegs folgt für die Akte keine vollständige Feststellung fehlender Autorisierung"
    else positive
  | .unknown => gap source "Autorisierung des konkreten ausgeführten Zahlungsvorgangs ist nicht festgestellt"
  | .disputed => fact source "Autorisierung der konkret ausgeführten Zahlung ist streitig" .disputed]

inductive Rules where
  | statutory (noEffectiveDepartureForTheQuestion : Evidence)
  | smallInstrument (instrument : SmallInstrument) (departure : Deviation)
  | electronicValue (payment : String) (stored : ElectronicAssessment) (usedForThisPayment : Evidence)
  | unknown | disputed
  deriving Repr

def Rules.applies (r : Rules) (c : Case) (position : Position) (source : String) : Guard :=
  match r with
  | .statutory applies => fact source "Für diesen Vorgang gilt die bezeichnete gesetzliche Position" applies
  | .smallInstrument instrument departure =>
    if departure.caseId != c.subject.transaction.id || departure.affected.name != c.executed.event.name ||
        departure.affected.atTime != c.executed.event.atTime then
      gap source "Kleinbetragsregel betrifft genau den ausgeführten Zahlungsvorgang und die konkrete Rechtsposition"
    else .deny (departure.permitted instrument c.relationship position)
  | .electronicValue payment stored used =>
    if payment != c.subject.transaction.id then
      gap source "Bezeichneter E-Geld-Speicher ist der konkreten Zahlung zuzuordnen"
    else .deny (.all [
      fact source "Geprüftes konkret gespeichertes E-Geld wurde für die bezeichnete Zahlung tatsächlich verwendet" used,
      stored.excludesLiabilityRules c.relationship position])
  | .unknown => gap source "Mögliche zulässige gesetzliche Abweichung zur konkreten Erstattungsposition"
  | .disputed => fact source "Abweichung zur konkreten Rechtsposition ist streitig" .disputed

structure ServicingReview where
  scope : Reference
  payment : String
  namedDebtor : String
  accountServicingProviderForThePayer : Evidence := .unknown
  deriving Repr

def ServicingReview.debtor (d : ServicingReview) (c : Case) : Guard := .all [
  .check "Geprüfter Anspruch richtet sich gegen den Zahlerdienstleister der konkret bezeichneten Zahlung"
    (d.scope == c.relationship.scope && d.payment == c.subject.transaction.id && d.namedDebtor == c.relationship.scope.serviceProvider),
  match c.subject.order.route with
  | .throughInitiation caller recognized => .all [
    .check "Auslösedienst unterscheidet sich vom verpflichteten kontoführenden Anbieter" (!caller.isEmpty && caller != d.namedDebtor),
    fact servicingProviderSource "Zahlung wurde über den konkret bezeichneten Zahlungsauslösedienst ausgelöst" recognized,
    fact servicingProviderSource "Tatsächlich verpflichteter Zahlungsdienstleister führt das betroffene Zahlungskonto des Zahlers"
      d.accountServicingProviderForThePayer]
  | .direct _ | .throughPayee _ => .top
  | .unknown => gap servicingProviderSource "Rechtlich verantwortliche Stelle bei einem noch nicht festgestellten Auslösungsweg"
  | .disputed => fact servicingProviderSource "Zuordnung von Auslösungsdienst und kontoführendem Zahlungsdienstleister ist streitig" .disputed
  | .other => gap servicingProviderSource "Zuordnung der verantwortlichen Stelle bei einem sonstigen dokumentierten Zahlungsweg"]

def Case.expensesBarred (c : Case) (r : Rules) : Guard := .all [
  c.unauthorized expenseSource,r.applies c .bankUnauthorizedExpenses expenseSource]

structure ClaimScope where
  payment : String
  relevantClaimUnprecludedAfterRequiredNotifications : Evidence := .unknown
  deriving Repr

def ClaimScope.applies (g : ClaimScope) (c : Case) (source : String) : Guard :=
  if g.payment != c.subject.transaction.id then
    gap source "Ausschlussfristenprüfung muss den konkret erstattungsrelevanten Zahlungsvorgang nach § 676b betreffen"
  else fact source "Anspruch ist im konkret einschlägigen Umfang, insbesondere nach § 676b, noch nicht ausgeschlossen"
    g.relevantClaimUnprecludedAfterRequiredNotifications

def Case.refundEntitlement (c : Case) (r : Rules) (d : ServicingReview) (g : ClaimScope) : Guard := .all [
  c.unauthorized refundSource,r.applies c .bankRefundUnauthorized refundSource,d.debtor c,g.applies c refundSource]

structure AffectedDebit where
  scope : Reference
  payment : String
  account : Account
  debit : DatedEvent
  interestDateWithoutTheSpecificDebit : Datum Moment
  exactRelevantAccountWasDebited : Evidence := .unknown
  deriving Repr

def AffectedDebit.bound (a : AffectedDebit) (c : Case) : Guard := .all [
  .check "Der rückgängig zu machende Kontovorgang betrifft genau die unautorisierte Auszahlung und das benannte Konto"
    (a.scope == c.relationship.scope && a.payment == c.subject.transaction.id &&
      a.account.namedHolders.contains c.subject.transaction.payer),
  a.account.belongs c.relationship.scope restoreSource,
  a.debit.observed c.relationship.contract.asOf "Zahlungskonto des Zahlers wurde konkret mit dieser Zahlung belastet" restoreSource,
  chronology restoreSource [c.relationship.contract.concluded,c.executed.event,a.debit.event],
  fact restoreSource "Belastung auf dem genau betroffenen Konto beruht gerade auf dem geprüften Zahlungsvorgang"
    a.exactRelevantAccountWasDebited]

def Case.restorationEntitlement (c : Case) (r : Rules) (d : ServicingReview) (g : ClaimScope)
    (account : Datum (Option AffectedDebit)) : Guard := .all [
  c.refundEntitlement r d g,
  account.checked "Tatsächliche kontobezogene Belastung dieser unautorisierten Zahlung" [restoreSource] fun
    | none => .bottom
    | some debit => debit.bound c]

inductive AwarenessKind where
  | notification | independentlyLearned
  deriving Repr

structure Awareness where
  scope : Reference
  payment : String
  provider : String
  received : DatedEvent
  kind : AwarenessKind
  legallyAwareOfTheUnauthorizedNatureOfThisPayment : Evidence := .unknown
  paymentAlreadyOccurredAtSameMark : Evidence := .unknown
  deriving Repr

def Awareness.withMoment (a : Awareness) (c : Case) (d : ServicingReview) (next : Moment → Guard) : Guard :=
  if a.scope != c.relationship.scope || a.payment != c.subject.transaction.id || a.provider != d.namedDebtor then
    gap clockSource "Anzeige oder Kenntnis ist dem rechtlich zuständigen Zahlungsdienstleister und genau dieser ausgeführten Zahlung zuzuordnen"
  else .all [
    a.received.observed c.relationship.contract.asOf
      (match a.kind with | .notification => "Genau diese unautorisierte Zahlung wurde dem verpflichteten Anbieter angezeigt"
                         | .independentlyLearned => "Verpflichteter Anbieter erlangte eine eigenständige Kenntnis dieser unautorisierten Zahlung") clockSource,
    chronology clockSource [c.relationship.contract.concluded,c.executed.event,a.received.event],
    ordered c.executed.event a.received.event a.paymentAlreadyOccurredAtSameMark
      "Fristauslöser bezieht sich auf den tatsächlich ausgeführten unautorisierten Zahlungsvorgang" clockSource,
    fact clockSource "Gegenstand der Anzeige oder anderweitigen Kenntnis ist gerade die fehlende Autorisierung des ausgeführten Vorgangs"
      a.legallyAwareOfTheUnauthorizedNatureOfThisPayment,
    a.received.localTime.checked "Rechtlich zugeordneter Eingang oder Kenntniserlangung in maßgeblicher Ortszeit" [clockSource] next]

structure AwarenessFile where
  notification : Datum (Option Awareness)
  otherKnowledge : Datum (Option Awareness)
  earliestApplicableEventsHaveBeenIdentified : Evidence := .unknown
  deriving Repr

def AwarenessFile.withExactClock (a : AwarenessFile) (c : Case) (d : ServicingReview) (calendar : Calendar)
    (next : Moment → Guard) : Guard := .all [
  .check "Geschäftstagsakte gehört zum zuständigen Dienstleister und konkret geprüften Zahlungsvorgang"
    (calendar.scope == c.relationship.scope && calendar.serviceProvider == d.namedDebtor &&
      calendar.payment == c.subject.transaction.id),
  fact clockSource "Kalender des für die Erstattung zuständigen Anbieters ist rechtlich zugeordnet" calendar.legallyControlsThisClock,
  fact clockSource "Akte erfasst die für diesen Zahlungsdienstleister zuerst wirksame Anzeige oder Kenntnis"
    a.earliestApplicableEventsHaveBeenIdentified,
  a.notification.checked "Früheste einschlägige Anzeige beim genau zuständigen Zahlungsdienstleister" [clockSource] fun notice =>
    a.otherKnowledge.checked "Früheste anderweitige einschlägige Kenntnis beim genau zuständigen Zahlungsdienstleister" [clockSource] fun other =>
      let afterwards := fun t : Moment => calendar.withBusinessDay .forward t.day 1 clockSource (next ∘ lastMoment)
      match notice,other with
      | none,none => fact clockSource "Maßgebliche Anzeige oder anderweitige Kenntnis ist bereits eingetreten" .no
      | some relevant,none | none,some relevant => relevant.withMoment c d afterwards
      | some notified,some learned => .all [
        chronology clockSource [c.executed.event,notified.received.event,learned.received.event],
        notified.withMoment c d fun first => learned.withMoment c d fun second =>
          afterwards (if first.noLaterThan second then first else second)]]

structure FraudSuspicion where
  scope : Reference
  payment : String
  reportingProvider : String
  suspiciousPayer : String
  competentAuthority : String
  submitted : DatedEvent
  reasonablePayerFraudGroundsForThisPayment : Evidence := .unknown
  groundsWereActuallyCommunicatedInWritingToCompetentAuthority : Evidence := .unknown
  reportAfterPaymentAtSameMark : Evidence := .unknown
  deriving Repr

def FraudSuspicion.reportTimely (s : FraudSuspicion) (c : Case) (d : ServicingReview) (endAt : Moment) : Guard := .all [
  .check "Verdachtsmitteilung betrifft genau diesen Zahler, diese konkrete Zahlung und den verpflichteten Anbieter"
    (s.scope == c.relationship.scope && s.payment == c.subject.transaction.id && s.reportingProvider == d.namedDebtor &&
      s.suspiciousPayer == c.subject.transaction.payer && !s.competentAuthority.isEmpty),
  s.submitted.observed c.relationship.contract.asOf "Berechtigte Betrugsverdachtsgründe wurden an zuständige Stelle mitgeteilt" suspicionSource,
  chronology suspicionSource [c.relationship.contract.concluded,c.executed.event,s.submitted.event],
  ordered c.executed.event s.submitted.event s.reportAfterPaymentAtSameMark
    "Behördenmeldung betrifft den bereits ausgeführten Vorgang" suspicionSource,
  fact suspicionSource "Berechtigte Gründe betreffen das betrügerische Verhalten des Zahlers in genau diesem Erstattungsfall"
    s.reasonablePayerFraudGroundsForThisPayment,
  fact suspicionSource "Die konkreten Gründe sind rechtzeitig schriftlich der zuständigen Behörde zugeleitet worden"
    s.groundsWereActuallyCommunicatedInWritingToCompetentAuthority,
  s.submitted.localTime.checked "Belegter Zeitpunkt der Mitteilung an die zuständige Behörde" [suspicionSource] fun t =>
    .check "Meldung wurde noch innerhalb der sonst geltenden Höchstfrist wirksam" (t.noLaterThan endAt)]

inductive ReviewFile where
  | noQualifyingReport (noneInApplicablePeriodEstablished : Evidence)
  | report (suspicion : FraudSuspicion)
  | unknown | disputed
  deriving Repr

def ReviewFile.exception (r : ReviewFile) (c : Case) (named : ServicingReview) (deadline : Moment) : Guard :=
  match r with
  | .noQualifyingReport confirmed =>
    .deny (fact suspicionSource "Keine geeignete Verdachtsmitteilung geht bis zum maßgeblichen Höchstfristende ein" confirmed)
  | .report s => s.reportTimely c named deadline
  | .unknown => gap suspicionSource "Etwaige rechtzeitig zugegangene Schriftmitteilung berechtigter Betrugsgründe"
  | .disputed => fact suspicionSource "Rechtlich tragender und rechtzeitig schriftlich mitgeteilter Betrugsverdacht ist streitig" .disputed

def Case.withStandardDeadline (c : Case) (rules : Rules) (d : ServicingReview) (g : ClaimScope)
    (knowledge : AwarenessFile) (calendar : Calendar) (review : ReviewFile) (next : Moment → Guard) : Guard := .all [
  c.refundEntitlement rules d g,knowledge.withExactClock c d calendar fun ending =>
    .all [.deny (review.exception c d ending),next ending]]

def Case.promptReviewOwed (c : Case) (rules : Rules) (d : ServicingReview) (g : ClaimScope)
    (knowledge : AwarenessFile) (calendar : Calendar) (r : FraudSuspicion) : Guard := .all [
  c.refundEntitlement rules d g,knowledge.withExactClock c d calendar (r.reportTimely c d)]

structure SuspicionFinding where
  scope : Reference
  payment : String
  examinedSuspicion : String
  closing : DatedEvent
  reviewedWithoutCulpableDelay : Evidence := .unknown
  suspicionNotConfirmed : Evidence := .unknown
  reportBeforeFindingAtSameMark : Evidence := .unknown
  deriving Repr

def SuspicionFinding.identifies (f : SuspicionFinding) (c : Case) (r : FraudSuspicion) : Guard := .all [
  .check "Abgeschlossene Prüfung behandelt genau denselben schriftlich gemeldeten Verdachtsfall"
    (f.scope == c.relationship.scope && f.payment == c.subject.transaction.id && f.examinedSuspicion == r.submitted.event.name),
  f.closing.observed c.relationship.contract.asOf "Prüfung dieses individuellen Betrugsverdachts ist tatsächlich abgeschlossen" clearanceSource,
  chronology clearanceSource [c.executed.event,r.submitted.event,f.closing.event],
  ordered r.submitted.event f.closing.event f.reportBeforeFindingAtSameMark
    "Abschluss gehört zur ausgewiesenen Prüfung nach der rechtzeitig erstatteten Verdachtsmeldung" clearanceSource]

def SuspicionFinding.reviewFulfilled (f : SuspicionFinding) (c : Case) (rules : Rules)
    (d : ServicingReview) (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar)
    (r : FraudSuspicion) : Guard :=
  .all [c.promptReviewOwed rules d g knowledge calendar r,f.identifies c r,
    fact suspicionSource "Der verantwortliche Zahlungsdienstleister prüfte nach dem ihm rechtlich möglichen Ablauf unverzüglich"
      f.reviewedWithoutCulpableDelay]

def SuspicionFinding.performanceOwedAfterReview (f : SuspicionFinding) (c : Case) (rules : Rules)
    (d : ServicingReview) (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar) (r : FraudSuspicion) : Guard := .all [
  c.promptReviewOwed rules d g knowledge calendar r,f.identifies c r,
  fact clearanceSource "Der Betrugsverdacht gegen den Zahler hat sich nach Prüfung nicht bestätigt" f.suspicionNotConfirmed]

structure ActualRefund where
  scope : Reference
  payment : String
  paidBy : String
  paidTo : String
  refunded : DatedEvent
  amountMinorUnits : Datum Nat
  sameAmountBasis : Evidence := .unknown
  actuallySettlesThisPayersRefund : Evidence := .unknown
  paidWithoutCulpableDelay : Evidence := .unknown
  afterExecutionAtSameMark : Evidence := .unknown
  deriving Repr

def ActualRefund.amountFulfilled (a : ActualRefund) (c : Case) (d : ServicingReview) : Guard := .all [
  .check "Erstattung gilt genau diesem Vorgang, dem verantwortlichen Anbieter und dem berechtigten Zahler"
    (a.scope == c.relationship.scope && a.payment == c.subject.transaction.id &&
      a.paidBy == d.namedDebtor && a.paidTo == c.subject.transaction.payer),
  a.refunded.observed c.relationship.contract.asOf "Geschuldete Rückzahlung wurde tatsächlich an den Zahler erbracht" refundSource,
  chronology refundSource [c.executed.event,a.refunded.event],
  ordered c.executed.event a.refunded.event a.afterExecutionAtSameMark
    "Erstattung betrifft den zuvor ausgeführten Zahlungsvorgang" refundSource,
  fact refundSource "Diese Leistung tilgt rechtlich gerade die bezeichnete Rückzahlungspflicht des Anbieters"
    a.actuallySettlesThisPayersRefund,
  let comparable := fact refundSource "Der geschuldete und zurückgezahlte Betrag sind auf derselben rechtlichen Vergleichsgrundlage festgestellt"
    a.sameAmountBasis
  if !comparable.established then comparable
  else .all [comparable,c.originalAmountMinorUnits.checked "Zahlungsbetrag des nicht autorisierten Vorgangs" [refundSource] fun due =>
    a.amountMinorUnits.checked "An den Zahler erstatteter Betrag" [refundSource] fun paid =>
      .check "Gezahlter Betrag entspricht genau dem ursprünglichen positiven Zahlungsbetrag" (due > 0 && due == paid)]]

def ActualRefund.ordinaryTimely (a : ActualRefund) (c : Case) (rules : Rules) (d : ServicingReview)
    (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar) (review : ReviewFile) : Guard :=
  c.withStandardDeadline rules d g knowledge calendar review fun ending => .all [
    a.amountFulfilled c d,
    fact clockSource "Rückzahlung erfolgte ohne schuldhaftes Zögern" a.paidWithoutCulpableDelay,
    a.refunded.localTime.checked "Konkreter Zeitpunkt der Rückzahlung" [clockSource] fun t =>
      .check "Rückzahlung erfolgt spätestens am Ende des maßgeblichen nächsten Geschäftstages" (t.noLaterThan ending)]

def ActualRefund.timelyAfterReview (a : ActualRefund) (c : Case) (rules : Rules) (d : ServicingReview)
    (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar) (report : FraudSuspicion)
    (finding : SuspicionFinding) (reviewBeforeRefundAtSameMark : Evidence := .unknown) : Guard := .all [
  finding.performanceOwedAfterReview c rules d g knowledge calendar report,
  a.amountFulfilled c d,
  chronology clearanceSource [c.executed.event,report.submitted.event,finding.closing.event,a.refunded.event],
  ordered finding.closing.event a.refunded.event reviewBeforeRefundAtSameMark
    "Geprüfte Rückzahlung nach dem konkret erledigten Sonderverfahren ist zeitlich zugeordnet" clearanceSource,
  fact clearanceSource "Rückzahlung erfolgte nach Wegfall des Verdachts ohne schuldhaftes Zögern" a.paidWithoutCulpableDelay]

structure RestoringEntry where
  scope : Reference
  payment : String
  restoredAccount : String
  correction : DatedEvent
  valueActuallyUsed : Datum Moment
  counterfactualAccountPositionExactlyRestored : Evidence := .unknown
  afterDebitAtSameMark : Evidence := .unknown
  promptlyCorrected : Evidence := .unknown
  deriving Repr

def RestoringEntry.fulfilled (r : RestoringEntry) (a : AffectedDebit) (c : Case) (d : ServicingReview) : Guard := .all [
  a.bound c,d.debtor c,
  .check "Kontokorrektur betrifft das genau mit der unautorisierten Zahlung belastete Konto"
    (r.scope == c.relationship.scope && r.payment == a.payment && r.restoredAccount == a.account.id),
  r.correction.observed c.relationship.contract.asOf "Der Anbieter hat konkret die Kontoposition berichtigt" restoreSource,
  chronology restoreSource [c.executed.event,a.debit.event,r.correction.event],
  ordered a.debit.event r.correction.event r.afterDebitAtSameMark
    "Berichtigung folgt auf die konkrete zu entfernende Belastung" restoreSource,
  fact restoreSource "Die Korrekturbuchung stellt den tatsächlichen hypothetischen Kontostand ohne diese Belastung einschließlich anderer Buchungen her"
    r.counterfactualAccountPositionExactlyRestored,
  a.debit.localTime.checked "Zeitpunkt der tatsächlichen ursprünglichen Belastung als gesetzlicher Rückwertstellungsanker" [restoreSource] fun original =>
    let consistent := match a.interestDateWithoutTheSpecificDebit with
      | .found asserted =>
        if asserted.tick? == original.tick? then .top
        else fact restoreSource "Der vorgelegte Ausgangszeitpunkt der Rückwertstellung weicht von der tatsächlichen Belastung ab" .disputed
      | .disputed => fact restoreSource "Vorgelegter Ausgangszeitpunkt der Rückwertstellung ist streitig" .disputed
      | .unknown => .top
    if !consistent.established then consistent
    else r.valueActuallyUsed.checked "In der tatsächlichen Berichtigung verwendete Zinswertstellung" [restoreSource] fun actual =>
      .check "Wertstellung entspricht dem Zeitpunkt der ursprünglichen Belastung" (actual.tick? == original.tick?)]

def RestoringEntry.ordinaryTimely (r : RestoringEntry) (a : AffectedDebit) (c : Case) (rules : Rules)
    (d : ServicingReview) (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar) (review : ReviewFile) : Guard :=
  c.withStandardDeadline rules d g knowledge calendar review fun ending => .all [
    r.fulfilled a c d,
    fact clockSource "Die konkrete Kontoposition ist ohne schuldhaftes Zögern berichtigt" r.promptlyCorrected,
    r.correction.localTime.checked "Konkreter Zeitpunkt der Wiederherstellung der Kontoposition" [clockSource] fun altered =>
      .check "Kontokorrektur erfolgte spätestens innerhalb der konkret maßgeblichen Höchstfrist" (altered.noLaterThan ending)]

def RestoringEntry.timelyAfterReview (r : RestoringEntry) (a : AffectedDebit) (c : Case) (rules : Rules)
    (d : ServicingReview) (g : ClaimScope) (knowledge : AwarenessFile) (calendar : Calendar) (report : FraudSuspicion)
    (finding : SuspicionFinding) (reviewBeforeRestorationAtSameMark : Evidence := .unknown) : Guard := .all [
  finding.performanceOwedAfterReview c rules d g knowledge calendar report,
  r.fulfilled a c d,
  chronology clearanceSource [c.executed.event,a.debit.event,report.submitted.event,finding.closing.event,r.correction.event],
  ordered finding.closing.event r.correction.event reviewBeforeRestorationAtSameMark
    "Geprüfte Wiederherstellung nach dem konkret erledigten Sonderverfahren ist zeitlich zugeordnet" clearanceSource,
  fact clearanceSource "Wiederherstellung erfolgte nach Wegfall des Verdachts unverzüglich" r.promptlyCorrected]

end GermanLegalLean.BGB.PaymentUnauthorizedRefund
