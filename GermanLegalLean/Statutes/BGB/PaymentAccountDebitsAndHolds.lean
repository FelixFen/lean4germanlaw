import GermanLegalLean.Statutes.BGB.PaymentOrderAccess
import GermanLegalLean.Statutes.BGB.PaymentInstrumentForTransaction

namespace GermanLegalLean.BGB.PaymentAccountDebitsAndHolds

open PaidBusinessManagement (fact gap chronology)
open PaymentOrderAccess (Calendar LegalReceiptTime OrderCase Receipt before)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentInstrument (Instrument)
open PaymentServiceScope (Reference)
open AvoidanceGrounds (Moment)
open Obligations (Datum)

abbrev debitValueSource := "bgb.675t.3.1.value-date-no-earlier-than-account-debit"
abbrev orderFirstSource := "bgb.675t.3.2.no-account-debit-before-receipt-of-order"
abbrev holdSource := "bgb.675t.4.1.hold-available-funds-for-card-based-payment"
abbrev payeeInitiationSource := "bgb.675t.4.1.1.payment-triggered-by-or-through-payee"
abbrev consentSource := "bgb.675t.4.1.2.payer-consents-to-exact-held-amount"
abbrev releaseSource := "bgb.675t.4.2.prompt-release-on-exact-amount-notice-or-order-receipt"

structure Debit where
  scope : Reference
  order : String
  payment : String
  account : Account
  actuallyDebited : DatedEvent
  valueForInterest : Datum Moment
  isDebitOfPaymentAmountForThisOrder : Evidence := .unknown
  accountRelationshipOperativeAtSameMark : Evidence := .unknown
  deriving Repr

def Debit.bound (d : Debit) (q : OrderCase) (source : String) : Guard := .all [
  q.bound source,
  .check "Belastung betrifft den konkret bezeichneten Zahlerauftrag und Zahlungsvorgang"
    (d.scope == q.context.scope && d.order == q.order.id && d.payment == q.payment.id &&
      d.account.namedHolders.contains q.payment.payer),
  d.account.belongs q.context.scope source,
  d.actuallyDebited.observed q.context.contract.asOf "Zahlungskonto des Zahlers ist tatsächlich belastet" source,
  chronology source [q.context.contract.concluded,q.order.issued,d.actuallyDebited.event],
  ordered q.context.contract.concluded d.actuallyDebited.event d.accountRelationshipOperativeAtSameMark
    "Zu beurteilendes Zahlungskonto und Zahlungsdienstverhältnis bestehen bei der Belastung" source,
  fact source "Belastung des konkret geprüften Kontos erfasst rechtlich diesen Zahlungsbetrag" d.isDebitOfPaymentAmountForThisOrder]

def Debit.valueDatePermissible (d : Debit) (q : OrderCase) : Guard := .all [
  d.bound q debitValueSource,
  d.actuallyDebited.localTime.checked "Zeitpunkt der tatsächlichen Kontobelastung" [debitValueSource] fun charged =>
    d.valueForInterest.checked "Für die tatsächliche Zinsberechnung zugrunde gelegte Wertstellung dieser Belastung" [debitValueSource] fun interest =>
      .check "Wertstellung wird frühestens ab dem Zeitpunkt gerade dieser Belastung zugrunde gelegt" (charged.noLaterThan interest)]

inductive ReceiptAtDebit where
  | received (receipt : Receipt) (calendar : Calendar) (receiptByDebitAtSharedMark : Evidence)
  | absent (order : String) (notReceivedThroughDebit : Evidence)
  | unknown | disputed
  deriving Repr

def ReceiptAtDebit.priorOrAtCharge (r : ReceiptAtDebit) (d : Debit) (q : OrderCase) : Guard :=
  match r with
  | .received recorded calendar shared => .all [
    chronology orderFirstSource [q.context.contract.concluded,q.order.issued,recorded.actual.event,d.actuallyDebited.event],
    recorded.withOrdinaryTime q calendar fun verified => verified.precedes d.actuallyDebited shared orderFirstSource]
  | .absent order confirmed =>
    if order != q.order.id then gap orderFirstSource "Negativbefund zum Zugang genau dieses Auftrags bis zu der konkreten Belastung"
    else .deny (fact orderFirstSource "Der Zahlungsauftrag ist bis zu dieser Kontobelastung dem Zahlerdienstleister nachweislich nicht zugegangen"
      confirmed)
  | .unknown => gap orderFirstSource "Rechtlicher Zugang des konkret belasteten Auftrags im Zeitpunkt der Belastung"
  | .disputed => fact orderFirstSource "Rechtlicher Zugang des nachfolgend belasteten Auftrags ist streitig" .disputed

def Debit.permissibleTiming (d : Debit) (q : OrderCase) (receipt : ReceiptAtDebit) : Guard := .all [
  d.bound q orderFirstSource,receipt.priorOrAtCharge d q]

def Debit.premature (d : Debit) (q : OrderCase) (receipt : ReceiptAtDebit) : Guard := .all [
  d.bound q orderFirstSource,.deny (receipt.priorOrAtCharge d q)]

inductive CardInitiation where
  | byOrThroughPayee (who : String) (classifiedForThisCardPayment : Evidence)
  | otherwise (legallyAnotherInitiation : Evidence)
  | unknown | disputed
  deriving Repr

structure CardContext where
  relationship : PaymentServiceAgreements.Context
  payment : String
  payer : String
  payee : String
  card : Instrument
  account : Account
  initiated : DatedEvent
  byCardLegallyForThisPayment : Evidence := .unknown
  route : CardInitiation
  contractInForceAtSameMark : Evidence := .unknown
  instrumentInForceAtSameMark : Evidence := .unknown
  deriving Repr

def CardContext.bound (c : CardContext) : Guard := .all [
  c.relationship.common holdSource,
  c.relationship.temporal.current c.payment c.relationship.evaluated holdSource,
  .check "Payerbank hält das konkret bezeichnete Zahlungskonto des Zahlers mit zugeordnetem Kartenvorgang"
    (!c.payment.isEmpty && c.payer == c.relationship.scope.user && !c.payee.isEmpty && c.account.namedHolders.contains c.payer),
  c.account.belongs c.relationship.scope holdSource,
  c.initiated.observed c.relationship.contract.asOf "Konkret bezeichneter kartengebundener Vorgang ist ausgelöst" holdSource,
  PaymentInstrumentForTransaction.appliesByTime c.card c.relationship c.payment c.initiated.event
    c.instrumentInForceAtSameMark holdSource,
  chronology holdSource [c.relationship.contract.concluded,c.card.agreement,c.initiated.event],
  ordered c.relationship.contract.concluded c.initiated.event c.contractInForceAtSameMark
    "Zahlungsdienstverhältnis bestand in der konkreten Auslösung bereits" holdSource,
  fact holdSource "Tatsächlicher Zahlungsvorgang fällt rechtlich unter einen kartengebundenen Vorgang"
    c.byCardLegallyForThisPayment]

def CardContext.recipientInitiated (c : CardContext) : Guard :=
  match c.route with
  | .byOrThroughPayee who proven => .all [
    .check "Die kartengebundene Auslösung ist dem genau in diesem Zahlungsvorgang betroffenen Empfänger zugeordnet" (who == c.payee),
    fact payeeInitiationSource "Kartengebundene Zahlung wurde von oder über genau diesen Zahlungsempfänger ausgelöst" proven]
  | .otherwise reviewed => .deny (fact payeeInitiationSource "Auslösung ist rechtlich kein Empfängerweg für diesen Kartenvorgang" reviewed)
  | .unknown => gap payeeInitiationSource "Rechtlicher Auslösungsweg des konkret bezeichneten Kartenvorgangs"
  | .disputed => fact payeeInitiationSource "Auslösung durch oder über den Zahlungsempfänger ist streitig" .disputed

structure HeldAmount where
  scope : Reference
  payment : String
  account : String
  byProvider : String
  held : DatedEvent
  amountMinorUnits : Datum Nat
  actualBlockOfAvailableFundsForThisPayment : Evidence := .unknown
  afterInitiationAtSameMark : Evidence := .unknown
  merelyBasedOnCoverageConfirmation : Evidence := .unknown
  deriving Repr

def HeldAmount.bound (h : HeldAmount) (c : CardContext) : Guard := .all [
  c.bound,
  .check "Sperre betrifft genau den Zahlungsdienstleister des Zahlers, sein Zahlungskonto und diesen Kartenvorgang"
    (h.scope == c.relationship.scope && h.payment == c.payment && h.account == c.account.id &&
      h.byProvider == c.relationship.scope.serviceProvider),
  h.held.observed c.relationship.contract.asOf "Verfügbarer Geldbetrag ist für genau diese Zahlung tatsächlich gesperrt" holdSource,
  chronology holdSource [c.relationship.contract.concluded,c.card.agreement,c.initiated.event,h.held.event],
  ordered c.initiated.event h.held.event h.afterInitiationAtSameMark
    "Konkrete Zahlungsauslösung liegt beim Sperrvorgang bereits vor" holdSource,
  fact holdSource "Zum konkreten Rechtsgrund der Sperre gehörten unmittelbar verfügbare Gelder dieses Zahlers"
    h.actualBlockOfAvailableFundsForThisPayment]

structure AmountConsent where
  scope : Reference
  payment : String
  account : String
  payer : String
  agreed : DatedEvent
  exactlyConsentedAmount : Datum Nat
  explicitlyAndEffectivelyConsentsToHold : Evidence := .unknown
  amountCanBeComparedInSameAccountCurrency : Evidence := .unknown
  agreementAlreadyInForceAtSameMark : Evidence := .unknown
  deriving Repr

def AmountConsent.covers (a : AmountConsent) (h : HeldAmount) (c : CardContext) : Guard := .all [
  .check "Zustimmung bindet die konkrete kartengebundene Betragsperre auf dem Zahlungskonto genau dieses Zahlers"
    (a.scope == h.scope && a.payment == h.payment && a.account == h.account && a.payer == c.payer),
  a.agreed.observed c.relationship.contract.asOf "Der Zahler hat die bezeichnete Erklärung zum gesperrten Betrag tatsächlich abgegeben"
    consentSource,
  chronology consentSource [c.relationship.contract.concluded,c.card.agreement,c.initiated.event,a.agreed.event,h.held.event],
  ordered a.agreed.event h.held.event a.agreementAlreadyInForceAtSameMark
    "Konkrete Zustimmung liegt wirksam vor Sperrung des Geldbetrags vor" consentSource,
  fact consentSource "Diese Erklärung stimmt ausdrücklich der Sperrung und nicht lediglich dem späteren Zahlungsvorgang zu"
    a.explicitlyAndEffectivelyConsentsToHold,
  let basis := fact consentSource "Beide Beträge sind für dieses Konto in der gemeinsam rechtlich relevanten Währung festgestellt"
    a.amountCanBeComparedInSameAccountCurrency
  if !basis.established then basis
  else .all [basis,
    a.exactlyConsentedAmount.checked "Exakt bewilligter Sperrbetrag dieses Zahlers" [consentSource] fun agreed =>
      h.amountMinorUnits.checked "Tatsächlich gesperrter Betrag auf dem Zahlungskonto des Zahlers" [consentSource] fun held =>
        .check "Tatsächlich gesperrter positiver Betrag entspricht genau der Zustimmung" (held > 0 && agreed == held)]]

def HeldAmount.entitled (h : HeldAmount) (c : CardContext) (a : AmountConsent) : Guard := .all [
  h.bound c,c.recipientInitiated,a.covers h c,
  .deny (fact holdSource "Sperre wird ausschließlich auf eine Deckungsbestätigung nach § 45 ZAG gestützt"
    h.merelyBasedOnCoverageConfirmation)]

structure ExactPaymentNotice where
  scope : Reference
  payment : String
  payerProvider : String
  received : DatedEvent
  actualAmountMinorUnits : Datum Nat
  noticeLegallyOfFinalExactAmountOfThisPayment : Evidence := .unknown
  deriving Repr

def ExactPaymentNotice.withTrigger (n : ExactPaymentNotice) (c : CardContext)
    (next : LegalReceiptTime → Guard) : Guard := .all [
  .check "Genauer Zahlungsbetrag ist für genau diese Zahlung dem kontoführenden Zahlerdienstleister mitgeteilt"
    (n.scope == c.relationship.scope && n.payment == c.payment && n.payerProvider == c.relationship.scope.serviceProvider),
  n.received.observed c.relationship.contract.asOf "Der für die Ausführung genaue konkrete Betrag wurde tatsächlich mitgeteilt" releaseSource,
  chronology releaseSource [c.relationship.contract.concluded,c.initiated.event,n.received.event],
  fact releaseSource "Dieser Betrag ist tatsächlich genau für den konkret bezeichneten Vorgang rechtlich mitgeteilt worden"
    n.noticeLegallyOfFinalExactAmountOfThisPayment,
  n.actualAmountMinorUnits.checked "Der für diesen Umsatz mitgeteilte genaue abschließende Zahlungsbetrag" [releaseSource] fun _ =>
    n.received.localTime.checked "Zeitpunkt mitgeteilten genauen Zahlungsbetrags" [releaseSource] fun t => next (.exact n.received t)]

structure MatchingOrderReceipt where
  order : OrderCase
  received : Receipt
  calendar : Calendar
  legallyCorrespondsToThisCardPayment : Evidence := .unknown
  deriving Repr

def MatchingOrderReceipt.withTrigger (m : MatchingOrderReceipt) (c : CardContext)
    (next : LegalReceiptTime → Guard) : Guard := .all [
  .check "Zugegangener Auftrag betrifft dieselbe kartengebundene Zahlung und das entsprechende Zahlungsdienstverhältnis"
    (m.order.payment.id == c.payment && m.order.context.scope == c.relationship.scope &&
      m.order.payment.payer == c.payer && m.order.payment.payee == c.payee &&
      m.order.context.evaluated.tick? == c.relationship.evaluated.tick?),
  chronology releaseSource [c.initiated.event,m.order.order.issued,m.received.actual.event],
  fact releaseSource "Rechtlich zugegangener Auftrag ist genau dieser Sperre und Zahlung zugeordnet" m.legallyCorrespondsToThisCardPayment,
  m.received.withOrdinaryTime m.order m.calendar next]

structure Triggers where
  notifiedAmount : Datum (Option ExactPaymentNotice)
  orderReceipt : Datum (Option MatchingOrderReceipt)
  deriving Repr

def Triggers.withEither (x : Triggers) (c : CardContext) (next : LegalReceiptTime → Guard) : Guard :=
  .any [
    x.notifiedAmount.checked "Dem Zahlerdienstleister mitgeteilter endgültiger Zahlbetrag" [releaseSource] fun
      | none => .bottom
      | some notice => notice.withTrigger c next,
    x.orderReceipt.checked "Tatsächlicher Zugang des genau zugeordneten kartengebundenen Auftrags" [releaseSource] fun
      | none => .bottom
      | some order => order.withTrigger c next]

def HeldAmount.releaseOwed (h : HeldAmount) (c : CardContext) (x : Triggers) : Guard := .all [
  h.bound c,x.withEither c fun t =>
    match t with
    | .exact _ moment => .check "Konkreter Freigabeanlass liegt vor dem Bewertungszeitpunkt" (moment.noLaterThan c.relationship.evaluated)
    | .duringDay day =>
      match compare day c.relationship.evaluated.day with
      | .lt => .top
      | .eq => gap releaseSource "Aus dem rechtlich zugeordneten Zugangstag folgt ohne Uhrzeit der genaue Freigabezeitpunkt noch nicht"
      | .gt => .bottom]

structure ReleaseAct where
  scope : Reference
  payment : String
  heldEvent : String
  released : DatedEvent
  amountReleasedMinorUnits : Datum Nat
  amountActuallyDebitedLegallyMinorUnits : Datum Nat
  actualHoldCancelledInFull : Evidence := .unknown
  allOtherRemovedAmountsWereLegallyAppliedToThisExecution : Evidence := .unknown
  matchedAmountsUseSameUnit : Evidence := .unknown
  genuinelyPromptFromEachApplicableTrigger : Evidence := .unknown
  holdPrecedesReleaseAtSameMark : Evidence := .unknown
  deriving Repr

def ReleaseAct.fulfilled (a : ReleaseAct) (h : HeldAmount) (c : CardContext) (x : Triggers) : Guard := .all [
  h.releaseOwed c x,
  .check "Freigabe erfasst die konkret geprüfte Sperre desselben kartengebundenen Zahlungsvorgangs"
    (a.scope == h.scope && a.payment == h.payment && a.heldEvent == h.held.event.name),
  a.released.observed c.relationship.contract.asOf "Das Sperrverhältnis ist tatsächlich beendet" releaseSource,
  chronology releaseSource ([c.relationship.contract.concluded,h.held.event,a.released.event] ++
    (x.notifiedAmount.value?.join).toList.map (·.received.event) ++
    (x.orderReceipt.value?.join).toList.map (·.received.actual.event)),
  ordered h.held.event a.released.event a.holdPrecedesReleaseAtSameMark
    "Freigabe setzt die gleiche konkrete Sperre voraus" releaseSource,
  fact releaseSource "Freigabe erfolgte unter Berücksichtigung des ersten einschlägigen Anlasses unverzüglich"
    a.genuinelyPromptFromEachApplicableTrigger,
  fact releaseSource "Die Sperre wurde insgesamt aufgehoben. Eine rechtmäßig ausgeführte Belastung ist als eigener Vorgang zugeordnet"
    a.actualHoldCancelledInFull,
  fact releaseSource "Nur rechtmäßig ausgeführte Teilbeträge wurden anstelle der erneuten Verfügbarkeit berücksichtigt"
    a.allOtherRemovedAmountsWereLegallyAppliedToThisExecution,
  let amounts := fact releaseSource "Beträge der aufgehobenen Sperre sind in derselben Kontowährung festgestellt" a.matchedAmountsUseSameUnit
  if !amounts.established then amounts
  else .all [amounts,h.amountMinorUnits.checked "Ursprünglich gesperrter Betrag" [releaseSource] fun held =>
    a.amountReleasedMinorUnits.checked "Wieder in die Verfügbarkeit übernommener Teilbetrag" [releaseSource] fun released =>
      a.amountActuallyDebitedLegallyMinorUnits.checked "Gesondert rechtmäßig belasteter Anteil derselben Zahlung" [releaseSource] fun debited =>
        .check "Der positive gesperrte Betrag ist vollständig wieder verfügbar oder bereits rechtmäßig belastet"
          (held > 0 && released + debited == held)]]

end GermanLegalLean.BGB.PaymentAccountDebitsAndHolds
