import GermanLegalLean.Statutes.BGB.PaymentAuthorization
import GermanLegalLean.Statutes.BGB.PaymentTermsMandatory
import GermanLegalLean.Statutes.BGB.PaymentTransferContext
import GermanLegalLean.Statutes.BGB.PaymentTransferAmounts

namespace GermanLegalLean.BGB.PaymentAuthorizedRefund

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentTransferAmounts (ComponentReference)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

abbrev conditionalSource := "bgb.675x.1.1.authorized-payee-triggered-payment-can-be-refunded"
abbrev amountSource := "bgb.675x.1.1.1.exact-amount-was-not-given-in-authorization"
abbrev surpriseSource := "bgb.675x.1.1.2.amount-exceeds-reasonable-expectations"
abbrev conversionSource := "bgb.675x.1.1.2.agreed-reference-rate-disregards-currency-conversion-reasons"
abbrev valueDateSource := "bgb.675x.1.2.credit-value-date-no-later-than-original-debit-business-day"
abbrev payerProofSource := "bgb.675x.1.3.payer-proves-conditional-requirements-on-provider-request"
abbrev sepaSource := "bgb.675x.2.1.unconditional-refund-for-sepa-core-and-b2b-direct-debit"
abbrev agreementSource := "bgb.675x.3.1.waiver-with-direct-consent-and-agreed-prior-notice"
abbrev assertionSource := "bgb.675x.4.1.assert-refund-within-eight-weeks-of-charge"
abbrev responseSource := "bgb.675x.5.1.ten-business-days-for-full-refund-or-reasons-for-refusal"
abbrev complaintSource := "bgb.675x.5.2.refusal-notice-includes-complaint-and-arbitration-paths"
abbrev sepaNoRefusalSource := "bgb.675x.5.3.no-refusal-of-timely-sepa-refund"
abbrev conditionalExcludedSource := "bgb.675x.6.1.1.conditional-refund-excluded-for-mixed-eea-component"
abbrev possibleDepartureSource := "bgb.675x.6.1.2.sections-two-through-five-may-be-varied-for-mixed-eea-component"

inductive Authorization where
  | assessed (subject : ComponentReference) (payer : String) (legallyAuthorized : Evidence)
  | derived (grant : PaymentAuthorization.Grant) (subject : PaymentAuthorization.Subject)
  | unknown | disputed
  deriving Repr

structure Charge where
  subject : ComponentReference
  confirmingAuthorization : Authorization
  performed : DatedEvent
  charged : DatedEvent
  chargedAmountMinorUnits : Datum Nat
  affectedAccount : Datum (Option Account)
  actualChargeAndAuthorizedPullAssignedToThisPayment : Evidence := .unknown
  executionAfterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def Authorization.applies (a : Authorization) (c : PaymentTransferContext.Context) (execution : DatedEvent) : Guard :=
  match a with
  | .assessed subject who proven => .all [
    subject.matches c conditionalSource,
    .check "Die rechtlich geprüfte Zustimmung stammt vom konkret verpflichteten Zahler" (who == c.order.payment.payer),
    fact conditionalSource "Die konkret ausgeführte Zahlung ist für diesen Zahler rechtlich autorisiert" proven]
  | .derived grant applied => .all [
    .check "Autorisierungsakt bezieht sich auf diesen konkreten Auftrag und Zahlungsdienstvertrag"
      (applied.scope == c.order.context.scope && applied.order.id == c.order.order.id &&
        applied.transaction.id == c.order.payment.id && applied.transaction.payer == c.order.payment.payer),
    applied.executed.checked "Autorisierungsbeleg betrifft den konkreten Vollzugszeitpunkt" [conditionalSource] fun
      | none => .bottom
      | some actual => .all [
        chronology conditionalSource [actual,execution.event],
        .check "Rechtlich autorisierte Ausführung und untersuchte tatsächliche Ausführung sind dasselbe Ereignis"
          (actual.name == execution.event.name && actual.atTime == execution.event.atTime)],
    grant.authorizesAtExecution applied c.order.context]
  | .unknown => gap conditionalSource "Wirksame Autorisierung des tatsächlich vom Empfänger ausgelösten Zahlungsvorgangs"
  | .disputed => fact conditionalSource "Autorisierung genau dieser Zahlung ist streitig" .disputed

def Charge.bound (a : Charge) (c : PaymentTransferContext.Context) (source : String) : Guard := .all [
  c.bound source,a.subject.matches c source,c.order.payment.qualifies,
  (match c.order.order.route with
  | .throughPayee named => .check "Zahlungsvorgang wurde vom oder über den tatsächlich zugeordneten Zahlungsempfänger ausgelöst"
      (named == c.order.payment.payee)
  | .unknown => gap source "Auslösung der tatsächlich belasteten Zahlung durch den Empfänger oder über ihn"
  | .disputed => fact source "Rechtlicher Auslösungsweg für diese belastete Zahlung ist streitig" .disputed
  | _ => .bottom),
  a.performed.observed c.order.context.contract.asOf "Der konkret bezeichnete autorisierte Zahlungsvorgang ist tatsächlich ausgeführt" source,
  a.charged.observed c.order.context.contract.asOf "Zahler wurde mit genau dem konkret geprüften Zahlungsbetrag belastet" source,
  chronology source [c.order.context.contract.concluded,c.order.order.issued,a.performed.event,a.charged.event],
  ordered c.order.order.issued a.performed.event a.executionAfterOrderAtSharedMark
    "Ausgeführte Zahlung betrifft den damals tatsächlich bereits erteilten Auftrag" source,
  fact source "Erfasste Belastung und Ausführung gehören belastbar zum gleichen Empfängerauftrag" a.actualChargeAndAuthorizedPullAssignedToThisPayment,
  a.confirmingAuthorization.applies c a.performed]

def conditionalExcludedInside (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound conditionalExcludedSource,c.geographic.placeOfComponent.isInEea conditionalExcludedSource,c.geographic.mixedProviders]

def mayDepartInside (c : PaymentTransferContext.Context) : Guard := .all [
  c.bound possibleDepartureSource,c.geographic.placeOfComponent.isInEea possibleDepartureSource,c.geographic.mixedProviders]

inductive Position where
  | conditional | sepa | waiver | assertion | response
  deriving BEq, Repr

def Position.paragraph : Position → Nat
  | .conditional => 1 | .sepa => 2 | .waiver => 3 | .assertion => 4 | .response => 5

inductive ScopeReview where
  | ordinary (noApplicableDepartureLegallyEstablished : Evidence)
  | evaluatedClause (clause : PaymentTermsMandatory.Clause) (component : String)
     (inForceAtSharedMark : Evidence)
  | unknown | disputed
  deriving Repr

def ScopeReview.applies (r : ScopeReview) (p : Position) (c : PaymentTransferContext.Context) (charge : Charge)
    (source : String) : Guard :=
  let territory := c.territoryFor c.order.context
  .all [
    (if p == .conditional then .all [.deny (conditionalExcludedInside c),.deny c.geographic.thirdStateScope] else .top),
    match r with
    | .ordinary noTerm => fact source "Die konkret geprüfte gesetzliche Position wurde nicht wirksam abbedungen" noTerm
    | .evaluatedClause term component sameMark =>
      let addressedClause := match term.target.location with
        | .payment675 'x' => term.target.paragraph == some p.paragraph && term.target.sentence.isNone
        | _ => false
      if !addressedClause || component != c.geographic.component || term.scope != c.order.context.scope ||
          term.payment != c.order.payment.id then
        gap source "Abweichende Vereinbarung muss denselben Absatz, Zahlungsvorgang und Bestandteil erfassen"
      else .deny (.all [
        term.bound territory source,chronology source [c.order.context.contract.concluded,term.agreed,charge.charged.event],
        ordered term.agreed charge.charged.event sameMark "Potentieller Ausschluss war für diese Zahlung bei Belastung bereits vereinbart" source,
        .any [term.professionalCanExcludeNorm territory,term.thirdStateAllowsDerogation territory,
          if p == .conditional then .bottom else mayDepartInside c]])
    | .unknown => gap source "Wirksame abweichende Vereinbarung zur konkret geprüften §-675x-Position"
    | .disputed => fact source "Abweichende Vereinbarung zur konkret geprüften §-675x-Position ist streitig" .disputed]

inductive RateReview where
  | notRelevant (noForeignExchangeReasonsClaimed : Evidence)
  | conversion (agreedReferenceRateUsed : Evidence) (expectedIgnoringExchangeReasons : Datum Nat)
  | unknown | disputed
  deriving Repr

structure Expectation where
  subject : ComponentReference
  exactAmountMissingWhenAuthorizing : Evidence := .unknown
  amountReasonablyExpectedMinorUnits : Datum Nat
  previousSpendingConsidered : Evidence := .unknown
  applicableFrameworkTermsConsidered : Evidence := .unknown
  otherSpecificCircumstancesConsidered : Evidence := .unknown
  currency : RateReview
  expectedAndChargedAmountsOnSameBasis : Evidence := .unknown
  deriving Repr

def Expectation.noExactAmount (e : Expectation) (c : PaymentTransferContext.Context) : Guard := .all [
  e.subject.matches c amountSource,
  fact amountSource "Bei konkret wirksamer Autorisierung dieses Vorgangs wurde der genaue Zahlungsbetrag tatsächlich nicht angegeben"
    e.exactAmountMissingWhenAuthorizing]

def Expectation.withRelevantAmount (e : Expectation) (continuation : Nat → Guard) : Guard :=
  let ordinary := e.amountReasonablyExpectedMinorUnits.checked
    "Betrag, den der Zahler nach bisherigem Ausgabeverhalten, Rahmenbedingungen und konkreten Umständen erwarten konnte" [surpriseSource] continuation
  match e.currency with
  | .notRelevant yesOrNo => .all [
    fact conversionSource "Für diese Überschreitung werden keine mit einem Währungsumtausch zusammenhängenden Gründe geltend gemacht"
      yesOrNo,ordinary]
  | .conversion reference noFx =>
    let used := fact conversionSource "Zwischen den Parteien vereinbarter Referenzwechselkurs wurde tatsächlich zugrunde gelegt" reference
    if used.established then .all [
      used,noFx.checked "Rechtlich erwartbarer Betrag bei ausgeklammerten Gründen des Währungsumtauschs" [conversionSource] continuation]
    else if used.established false then ordinary else used
  | .unknown => gap conversionSource "Ob Gründe des Währungsumtauschs nach einer konkret verwendeten Referenzwechselkursvereinbarung auszuscheiden sind"
  | .disputed => fact conversionSource "Rechtliche Behandlung des für diese Zahlung relevanten Währungsumtauschs ist streitig" .disputed

def Expectation.exceeded (e : Expectation) (c : PaymentTransferContext.Context) (charge : Charge) : Guard := .all [
  e.subject.matches c surpriseSource,
  fact surpriseSource "Das bisherige Ausgabeverhalten dieses Zahlers wurde für die konkrete Erwartung ausgewertet" e.previousSpendingConsidered,
  fact surpriseSource "Rechtlich anwendbare Bedingungen des konkreten Zahlungsdiensterahmenvertrags wurden berücksichtigt"
    e.applicableFrameworkTermsConsidered,
  fact surpriseSource "Weitere konkrete relevante Umstände dieser Einzelfallzahlung wurden einbezogen" e.otherSpecificCircumstancesConsidered,
  let comparable := fact surpriseSource "Tatsächlich belasteter und rechtlich erwartbarer Zahlungsbetrag sind auf gemeinsamem Maßstab ermittelt"
    e.expectedAndChargedAmountsOnSameBasis
  if !comparable.established then comparable
  else .all [comparable,e.withRelevantAmount fun expected =>
    charge.chargedAmountMinorUnits.checked "Tatsächlich belasteter Betrag des konkret geprüften Vorgangs" [surpriseSource] fun charged =>
      .check "Zahlungsbetrag übersteigt die rechtlich konkret hinreichend belegte Erwartung" (expected < charged)]]

inductive SepaDebit where
  | core (belongsToSchemeLegallyForThisPayment : Evidence)
  | businessToBusiness (belongsToSchemeLegallyForThisPayment : Evidence)
  | other | unknown | disputed
  deriving Repr

def SepaDebit.qualifies (scheme : SepaDebit) (c : PaymentTransferContext.Context) : Guard :=
  let euro : Guard := match c.geographic.currency with
    | .euro => .top
    | .other code _ =>
      if code == "EUR" then fact sepaSource "Abweichende Währungskennzeichnung der konkret behaupteten SEPA-Lastschrift" .disputed
      else .bottom
    | .unknown => gap sepaSource "Euro-Währung der rechtlich eingeordneten SEPA-Zahlung"
    | .disputed => fact sepaSource "Währung der konkret bezeichneten Lastschrift ist streitig" .disputed
  .all [euro,match scheme with
    | .core proper => fact sepaSource "Konkret geprüfte Lastschrift erfüllt die rechtliche Einordnung als SEPA-Basislastschrift" proper
    | .businessToBusiness proper =>
      fact sepaSource "Konkret geprüfte Lastschrift erfüllt die rechtliche Einordnung als SEPA-Firmenlastschrift" proper
    | .other => .bottom
    | .unknown => gap sepaSource "SEPA-Basislastschrift, SEPA-Firmenlastschrift oder davon verschiedener Zahlungsvorgang"
    | .disputed => fact sepaSource "Einordnung der konkret geprüften Lastschrift ist streitig" .disputed]

structure AdvanceNotice where
  subject : ComponentReference
  receivedBy : String
  sender : String
  reached : DatedEvent
  coversExactlyThisScheduledPayment : Evidence := .unknown
  aheadOfExecutionAtSharedMark : Evidence := .unknown
  deriving Repr

inductive AdvanceNoticeTerms where
  | noAdvanceNoticeAgreed (absenceEstablished : Evidence)
  | due (dueDate : Datum Date) (notice : Datum (Option AdvanceNotice))
  | unknown | disputed
  deriving Repr

def AdvanceNoticeTerms.events (n : AdvanceNoticeTerms) (c : PaymentTransferContext.Context) : List PerformanceBreach.Occurrence :=
  match n with
  | .due _ (.found (some event)) =>
    if (event.subject.matches c agreementSource).established then [event.reached.event] else []
  | _ => []

def AdvanceNoticeTerms.fulfilled (n : AdvanceNoticeTerms) (c : PaymentTransferContext.Context) (charge : Charge) : Guard :=
  match n with
  | .noAdvanceNoticeAgreed confirmed =>
    fact agreementSource "Für den genau bezeichneten Verzicht wurde keine Vorabunterrichtung vereinbart" confirmed
  | .due dueDate evidenceOfNotice =>
    dueDate.checked "Vereinbarter Fälligkeitstag genau dieses Zahlungsbetrags" [agreementSource] fun dueDay =>
      evidenceOfNotice.checked "Tatsächliche vereinbarte Vorabunterrichtung für diese Zahlung" [agreementSource] fun
      | none => .bottom
      | some event => .all [
        event.subject.matches c agreementSource,
        .check "Zahler erhält die Information über geplante Zahlung von seinem Dienstleister oder konkreten Empfänger"
          (event.receivedBy == c.order.payment.payer &&
            (event.sender == c.order.context.scope.serviceProvider || event.sender == c.order.payment.payee)),
        event.reached.observed c.order.context.contract.asOf "Vereinbarte Vorabinformation erreichte den konkret betroffenen Zahler" agreementSource,
        chronology agreementSource [charge.charged.event,charge.performed.event,event.reached.event],
        ordered event.reached.event charge.performed.event event.aheadOfExecutionAtSharedMark
          "Vorgelegte Unterrichtung betrifft eine zum Mitteilungszeitpunkt noch bevorstehende Zahlung"
          agreementSource,
        fact agreementSource "Diese Unterrichtung betraf tatsächlich die jetzt entsprechend zur Fälligkeit anstehende konkrete Zahlung"
          event.coversExactlyThisScheduledPayment,
        event.reached.localTime.checked "Maßgeblicher Tag der tatsächlich erhaltenen Vorabinformation" [agreementSource] fun notified =>
          match Deadlines.periodEnd notified.day .event (.weeks 4) with
          | .error _ => gap agreementSource "Rechtlich vorgesehener Vierwochenabstand zur konkret festgestellten Fälligkeit"
          | .ok anEnd => .check "Der Fälligkeitstag liegt frühestens vier Wochen nach der konkreten Unterrichtung"
              (compare anEnd.lastDay dueDay != .gt)]
  | .unknown => gap agreementSource "Ob Vorabunterrichtung zum Verzicht vereinbart war und vor der Zahlung stattfand"
  | .disputed => fact agreementSource "Konkrete Vereinbarung zur Vorabunterrichtung ist streitig" .disputed

structure Waiver where
  subject : ComponentReference
  payer : String
  provider : String
  agreed : DatedEvent
  directConsentReachesProvider : DatedEvent
  expresslyAgreedNoRefundForThisPayment : Evidence := .unknown
  directConsentBindsPreciselyThisAuthorizedPayment : Evidence := .unknown
  notice : AdvanceNoticeTerms
  waiverInForceAtSharedMark : Evidence := .unknown
  consentBeforeExecutionAtSharedMark : Evidence := .unknown
  subsequentDirectApprovalLegallySuffices : Evidence := .unknown
  deriving Repr

def Waiver.applies (w : Waiver) (charge : Charge) (c : PaymentTransferContext.Context) (scope : ScopeReview) : Guard := .all [
  scope.applies .waiver c charge agreementSource,w.subject.matches c agreementSource,
  .check "Verzichtsvereinbarung gehört zu Zahler und seinem konkret verpflichteten Zahlungsdienstleister"
    (w.payer == c.order.payment.payer && w.provider == c.order.context.scope.serviceProvider),
  w.agreed.observed c.order.context.contract.asOf "Ausschluss der Erstattung wurde zwischen diesen Parteien wirksam vereinbart" agreementSource,
  w.directConsentReachesProvider.observed c.order.context.contract.asOf "Zustimmung zur Ausführung erreicht den eigenen Dienstleister unmittelbar" agreementSource,
  chronology agreementSource ([c.order.context.contract.concluded,c.order.order.issued,
    charge.performed.event,charge.charged.event,w.agreed.event,w.directConsentReachesProvider.event] ++ w.notice.events c),
  ordered w.agreed.event charge.charged.event w.waiverInForceAtSharedMark
    "Konkret betrachteter Erstattungsverzicht war bei der Belastung bereits wirksam vereinbart" agreementSource,
  (if charge.performed.event.atTime < w.directConsentReachesProvider.event.atTime then
    fact agreementSource "Die später dem Zahlerdienstleister unmittelbar erteilte Genehmigung genügt in diesem konkreten Verzichtsfall"
      w.subsequentDirectApprovalLegallySuffices
   else ordered w.directConsentReachesProvider.event charge.performed.event w.consentBeforeExecutionAtSharedMark
     "Unmittelbare Zustimmung zu genau diesem Zahlungsvorgang ging seiner Ausführung voraus" agreementSource),
  fact agreementSource "Die Abrede sieht für diesen konkreten Vorgang wirksam den Ausschluss der Erstattung vor" w.expresslyAgreedNoRefundForThisPayment,
  fact agreementSource "Die Zustimmung zur Ausführung wurde für genau diesen autorisierten Vorgang unmittelbar dem eigenen Zahlungsdienstleister erteilt"
    w.directConsentBindsPreciselyThisAuthorizedPayment,
  w.notice.fulfilled c charge]

structure Rights where
  conditionalRules : ScopeReview
  sepaRules : ScopeReview
  waiverRules : ScopeReview
  expectation : Expectation
  scheme : SepaDebit
  waiver : Datum (Option Waiver)
  deriving Repr

def Rights.noEffectiveWaiver (g : Rights) (a : Charge) (c : PaymentTransferContext.Context) : Guard :=
  g.waiver.checked "Wirksamer Erstattungsverzicht oder belegtes Fehlen genau dieser Abrede" [agreementSource] fun
    | none => .top
    | some w => .deny (w.applies a c g.waiverRules)

def Rights.conditional (g : Rights) (a : Charge) (c : PaymentTransferContext.Context) : Guard := .all [
  a.bound c conditionalSource,g.conditionalRules.applies .conditional c a conditionalSource,
  g.noEffectiveWaiver a c,g.expectation.noExactAmount c,g.expectation.exceeded c a]

def Rights.unconditionalSepa (g : Rights) (a : Charge) (c : PaymentTransferContext.Context) : Guard := .all [
  a.bound c sepaSource,g.sepaRules.applies .sepa c a sepaSource,g.noEffectiveWaiver a c,g.scheme.qualifies c]

def Rights.eitherBasis (g : Rights) (a : Charge) (c : PaymentTransferContext.Context) : Guard :=
  .any [g.conditional a c,g.unconditionalSepa a c]

end GermanLegalLean.BGB.PaymentAuthorizedRefund
