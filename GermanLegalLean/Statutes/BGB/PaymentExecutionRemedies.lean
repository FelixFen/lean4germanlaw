import GermanLegalLean.Statutes.BGB.PaymentExecutionDeadlines

namespace GermanLegalLean.BGB.PaymentExecutionRemedies

open PaidBusinessManagement (fact gap chronology)
open PaymentTransferAmounts (ComponentReference)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentExecutionDeadlines (PayerPlan Arrival PayeePlan ForwardedOrder DirectDebitSettlement Clearance)
open PaymentOrderAccess (before)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

abbrev pushRefundSource := "bgb.675y.1.1.payer-refund-for-non-execution-or-defective-push-payment"
abbrev pushRestorationSource := "bgb.675y.1.2.restore-payer-account-after-defective-push-payment"
abbrev pushPispSource := "bgb.675y.1.3.account-servicing-provider-responsible-for-initiated-push-payment"
abbrev pushFeeSource := "bgb.675y.1.4.transfer-illegally-deducted-amount-to-payee"
abbrev pushReceiptSource := "bgb.675y.1.5.proof-of-full-receipt-removes-paragraph-one-liability"
abbrev pullForwardSource := "bgb.675y.2.1.payee-provider-must-transmit-or-repeat-order"
abbrev pullRefundSource := "bgb.675y.2.2.payer-refund-after-payee-provider-proves-its-own-performance"
abbrev pullFeeSource := "bgb.675y.2.3.make-illegally-deducted-amount-available-to-payee"
abbrev pushDemandSource := "bgb.675y.3.1.payer-demands-banks-assertion-of-retroactive-credit"
abbrev pushCreditSource := "bgb.675y.3.2.bank-demands-correct-value-date-on-payee-account"
abbrev latePispSource := "bgb.675y.3.3.account-servicing-provider-must-assert-after-payment-initiation"
abbrev timelyReceiptSource := "bgb.675y.3.4.proof-of-timely-recipient-provider-receipt-removes-liability"
abbrev pullCreditSource := "bgb.675y.4.1.payee-demands-correct-credit-after-late-forwarding"
abbrev timelyForwardRefundSource := "bgb.675y.4.2.payer-refund-after-payee-provider-proves-timely-forwarding"
abbrev merelyLateSource := "bgb.675y.4.3.no-payer-refund-if-only-late-receipt-is-proved"
abbrev merelyLateCreditSource := "bgb.675y.4.4.payee-provider-credits-as-if-payment-were-proper"
abbrev wrongCodeSource := "bgb.675y.5.1.no-refund-to-extent-of-execution-by-incorrect-user-identifier"
abbrev recoverySource := "bgb.675y.5.2.payer-may-require-reasonable-recovery-efforts"
abbrev cooperationSource := "bgb.675y.5.3.payee-provider-gives-recovery-information-to-payer-provider"
abbrev recoveryInformationSource := "bgb.675y.5.4.written-request-for-available-information-when-recovery-impossible"
abbrev recoveryFeeSource := "bgb.675y.5.5.framework-fee-for-the-defined-recovery-activities"
abbrev chargesSource := "bgb.675y.6.1.repay-fees-and-interest-connected-to-defective-execution"
abbrev traceSource := "bgb.675y.7.1.trace-on-request-and-communicate-outcome"
abbrev externalPartSource := "bgb.675y.8.1.paragraphs-one-through-four-inapplicable-in-mixed-eea-component"

structure Dossier where
  component : PaymentTransferContext.Context
  originalAmountMinorUnits : Datum Nat
  actuallyAuthorizedOrder : Evidence := .unknown
  payerProviderServesThisExactAccountIfInitiated : Evidence := .unknown
  receiptForExecution : Clearance
  prevailingProtectionAndClaimNotOtherwiseExcluded : Evidence := .unknown
  deriving Repr

def Dossier.base (d : Dossier) (source : String) : Guard := .all [
  d.component.bound source,
  fact source "Die tatsächlich eingereichte Zahlungsanweisung ist für diesen Vorgang rechtlich autorisiert"
    d.actuallyAuthorizedOrder,
  fact source "Weitere Anspruchsausschlüsse und besondere entgegenstehende Regelungen wurden für die konkret geprüfte Position beurteilt"
    d.prevailingProtectionAndClaimNotOtherwiseExcluded]

def Dossier.mixedInside (d : Dossier) : Guard := .all [
  d.component.bound externalPartSource,
  d.component.geographic.placeOfComponent.isInEea externalPartSource,
  d.component.geographic.mixedProviders]

def Dossier.core (d : Dossier) (source : String) : Guard := .all [
  d.base source,.deny d.mixedInside,.deny d.component.geographic.thirdStateScope,
  .deny (d.receiptForExecution.removesReceipt d.component)]

def Dossier.payerTriggered (d : Dossier) (source : String) : Guard :=
  let c := d.component
  match c.order.order.route with
  | .direct provider => .check "Zahler löste den konkret geprüften Vorgang bei seinem tatsächlich zuständigen Anbieter aus"
      (provider == c.order.context.scope.serviceProvider)
  | .throughInitiation caller proven => .all [
    .check "Der Zahlungsdienstleister, der das betroffene Konto führt, unterscheidet sich vom Auslösedienstleister"
      (!caller.isEmpty && caller != c.order.context.scope.serviceProvider),
    fact source "Konkrete Zahlung wurde durch einen wirksam zugeordneten Zahlungsauslösedienstleister ausgelöst" proven,
    fact source "Angegebener Zahlungsdienstleister führt beim genau betroffenen Auslösungsvorgang das Zahlungskonto des Zahlers"
      d.payerProviderServesThisExactAccountIfInitiated]
  | .throughPayee _ => .bottom
  | .unknown => gap source "Auslösung des Zahlungsvorgangs durch den Zahler oder einen Auslösedienstleister"
  | .disputed => fact source "Auslösung und Rolle des für den Zahler zuständigen Dienstleisters sind streitig" .disputed
  | .other => gap source "Rechtliche Zuordnung eines sonstigen Auslösungswegs"

def Dossier.payeeTriggered (d : Dossier) (source : String) : Guard :=
  match d.component.order.order.route with
  | .throughPayee who => .check "Konkreter Zahlungsvorgang wurde vom oder über den genau bezeichneten Zahlungsempfänger ausgelöst"
      (who == d.component.order.payment.payee)
  | .unknown => gap source "Auslösung dieses Zahlungsvorgangs durch oder über den Empfänger"
  | .disputed => fact source "Auslösung des betreffenden Vorgangs durch oder über den Empfänger ist streitig" .disputed
  | _ => .bottom

inductive ExecutionProblem where
  | notPerformed (noExecutionActuallyOccurred : Evidence) (performanceAlreadyDue : Evidence)
  | defective (error : DatedEvent) (concreteErrorOtherThanMereDelay : Evidence)
      (orderBeforeErrorAtSameMark : Evidence := .unknown)
  | latenessOnly (affirmativelyConfirmed : Evidence)
  | properlyPerformed (affirmativelyConfirmed : Evidence)
  | unknown | disputed
  deriving Repr

def ExecutionProblem.notOrIncorrect (b : ExecutionProblem) (d : Dossier) (source : String) : Guard :=
  let c := d.component
  match b with
  | .notPerformed absent due => .all [
    fact source "Der konkrete autorisierte Auftrag ist trotz Leistungsreife tatsächlich nicht ausgeführt worden" absent,
    fact source "Der Auftrag war rechtlich bereits auszuführen" due]
  | .defective defect confirmed shared => .all [
    defect.observed c.order.context.contract.asOf "Fehler der Durchführung genau des konkreten Zahlungsauftrags ist tatsächlich eingetreten" source,
    chronology source [c.order.context.contract.concluded,c.order.order.issued,defect.event],
    ordered c.order.order.issued defect.event shared "Konkreter Ausführungsfehler setzt den dazu bereits erteilten Auftrag voraus" source,
    fact source "Konkreter Ausführungsfehler betrifft eine qualitative Pflichtverletzung oder Teilnichterfüllung" confirmed]
  | .latenessOnly onlyLate =>
    if onlyLate == .yes then .deny (fact source "Der Vorgang ist nachweislich lediglich verspätet ausgeführt" .yes)
    else if onlyLate == .disputed then fact source "Qualifikation als bloße Verspätung für diese Zahlung ist streitig" .disputed
    else gap source "Fehlende Bestätigung bloßer Verspätung ersetzt den eigenen Nachweis einer Nicht- oder Fehlausführung nicht"
  | .properlyPerformed performed =>
    if performed == .yes then .deny (fact source "Der konkret zugeordnete Auftrag ist nachweislich ordnungsgemäß ausgeführt" .yes)
    else if performed == .disputed then fact source "Ordnungsgemäße Ausführung dieser Zahlung ist streitig" .disputed
    else gap source "Bei nicht belegter ordnungsgemäßer Ausführung ist die tatsächliche Art der Leistungsstörung eigenständig festzustellen"
  | .unknown => gap source "Tatsächliche Nichtausführung oder konkrete fehlerhafte Ausführung dieses Zahlungsauftrags"
  | .disputed => fact source "Qualitative Ausführung der betreffenden Zahlung ist streitig" .disputed

structure ReceiptProof where
  subject : ComponentReference
  payerProvider : String
  funds : Arrival
  submitted : DatedEvent
  actualProofReachesAdjudication : Evidence := .unknown
  noOtherDefectBeyondDelay : Evidence := .unknown
  proofAfterFundsAtSameMark : Evidence := .unknown
  deriving Repr

def ReceiptProof.full (p : ReceiptProof) (d : Dossier) (source : String) : Guard :=
  let c := d.component
  .all [
    p.subject.matches c source,p.funds.subject.matches c source,
    .check "Tatsächlich nachgewiesener Zahlungseingang betrifft den genauen Empfängerdienstleister und den nachweispflichtigen Zahlerdienstleister"
      (p.funds.recipientProvider == c.recipientProvider && p.payerProvider == c.order.context.scope.serviceProvider),
    p.submitted.observed c.order.context.contract.asOf "Zahlerdienstleister hat seinen fallbezogenen Nachweis vorgelegt" source,
    chronology source [c.order.order.issued,p.funds.posted.event,p.submitted.event],
    ordered p.funds.posted.event p.submitted.event p.proofAfterFundsAtSameMark
      "Der geführte Nachweis betrifft einen tatsächlich bereits eingetretenen Geldeingang" source,
    fact source "Die tatsächlich vorgelegten Beweise tragen den rechtlich verlangten Nachweis des Geldeingangs" p.actualProofReachesAdjudication,
    p.funds.withCountablePayment c c.order.context.evaluated fun actually =>
      d.originalAmountMinorUnits.checked "Ungekürzter Zahlungsbetrag des genau bezeichneten Vorgangs" [source] fun required =>
        .check "Der zuständige Empfängerdienstleister hat den vollständigen Zahlungsbetrag erhalten"
          (required > 0 && actually == required)]

def ReceiptProof.timed (p : ReceiptProof) (d : Dossier) (plan : PayerPlan) (onTime : Bool) (source : String) : Guard := .all [
  p.full d source,
  plan.withExecutionDeadline d.component fun latest =>
    p.funds.posted.localTime.checked "Tatsächliche Zeit des belegten vollständigen Geldeingangs" [source] fun t =>
      .check "Die konkret nachgewiesene Eingangszeit wird mit der gesetzlichen Ausführungsfrist verglichen"
        (onTime == t.noLaterThan latest)]

def ReceiptProof.merelyLate (p : ReceiptProof) (d : Dossier) (plan : PayerPlan) : Guard := .all [
  p.timed d plan false merelyLateSource,
  fact merelyLateSource "Außer der belegten Verspätung ist kein anderer konkret relevanter Ausführungsfehler festgestellt"
    p.noOtherDefectBeyondDelay]

structure WrongIdentifierReview where
  subject : ComponentReference
  order : String
  suppliedBy : String
  recordedMatchOfExecutionToWrongIdentifier : Evidence := .unknown
  excludedPartMinorUnits : Datum Nat
  thisPartLegallyResultsFromThisErrorOnSameAmountBasis : Evidence := .unknown
  deriving Repr

inductive IdentifierDefense where
  | noDefectiveUserIdentifier (verified : Evidence)
  | wrong (review : WrongIdentifierReview)
  | unknown | disputed
  deriving Repr

def IdentifierDefense.withExcludedPartFor (i : IdentifierDefense) (d : Dossier) (claimant : String)
    (next : Nat → Guard) : Guard :=
  match i with
  | .noDefectiveUserIdentifier known => .all [
    fact wrongCodeSource "Für diese Zahlung ist die anspruchsausschließende fehlerhafte Kundenkennung ausgeschlossen" known,next 0]
  | .wrong review => .all [
    review.subject.matches d.component wrongCodeSource,
    .check "Behaupteter Fehleingabebefund ist dem konkreten Auftrag und einem identifizierten beteiligten Zahlungsdienstnutzer zugeordnet"
      (review.order == d.component.order.order.id &&
        (review.suppliedBy == d.component.order.payment.payer || review.suppliedBy == d.component.order.payment.payee)),
    let agrees := fact wrongCodeSource
      "Zahlungsauftrag wurde in Übereinstimmung mit der von dem belegten Nutzer fehlerhaft angegebenen Kundenkennung ausgeführt"
      review.recordedMatchOfExecutionToWrongIdentifier
    if agrees.established false || (agrees.established && review.suppliedBy != claimant) then next 0
    else if !agrees.established then agrees
    else .all [agrees,
      fact wrongCodeSource "Zuordnung des von der Fehleingabe betroffenen Zahlungsanteils ist für genau diesen Anspruch rechtlich und rechnerisch belegt"
        review.thisPartLegallyResultsFromThisErrorOnSameAmountBasis,
      review.excludedPartMinorUnits.checked "Der infolge der Fehleingabe von der Erstattung ausgeschlossene Teilbetrag" [wrongCodeSource] next]]
  | .unknown => gap wrongCodeSource "Ob und in welchem Umfang eine falsche Kundenkennung die betreffenden Ansprüche ausschließt"
  | .disputed => fact wrongCodeSource "Ausschluss des konkreten Anspruchs wegen fehlerhafter Kundenkennung ist streitig" .disputed

def IdentifierDefense.withExcludedPart (i : IdentifierDefense) (d : Dossier) (next : Nat → Guard) : Guard :=
  i.withExcludedPartFor d d.component.order.payment.payer next

structure PayeeRole where
  relationship : PaymentServiceAgreements.Context
  deriving Repr

def PayeeRole.bound (a : PayeeRole) (d : Dossier) (source : String) : Guard :=
  d.component.recipientRelationship a.relationship source

structure PrincipalRemedy where
  claimant : String
  provider : String
  amountMinorUnits : Nat
  deriving Repr

structure PrincipalRepayment where
  subject : ComponentReference
  paidBy : String
  paidTo : String
  refunded : DatedEvent
  returnedMinorUnits : Datum Nat
  actualRefundOfPreciselyThisLoss : Evidence := .unknown
  sameAmountBasis : Evidence := .unknown
  refundedWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def PrincipalRepayment.fulfilled (a : PrincipalRepayment) (d : Dossier) (claim : PrincipalRemedy) (source : String) : Guard := .all [
  a.subject.matches d.component source,
  .check "Tatsächlich leistet der exakt verpflichtete Anbieter an den richtigen Zahlungsdienstnutzer"
    (a.paidBy == claim.provider && a.paidTo == claim.claimant),
  a.refunded.observed d.component.order.context.contract.asOf "Rückzahlung ist tatsächlich bewirkt und dem betroffenen Anspruch zugerechnet" source,
  chronology source [d.component.order.order.issued,a.refunded.event],
  fact source "Gerade dieser Anspruch wurde nach rechtlicher Prüfung durch die konkrete Zahlung erfüllt" a.actualRefundOfPreciselyThisLoss,
  fact source "Wirkliche Erstattung des tatsächlich geschuldeten Teil- oder Gesamtbetrags erfolgte unverzüglich" a.refundedWithoutCulpableDelay,
  let comparable := fact source "Rückgezahlter Betrag und geschuldete Erstattung sind in der gleichen rechtlich zutreffenden Zahlungseinheit bestimmt"
    a.sameAmountBasis
  if !comparable.established then comparable
  else .all [comparable,a.returnedMinorUnits.checked "Tatsächlicher Erstattungsbetrag" [source] fun received =>
    .check "Zu genau diesem Anspruch ist der vollständige geschuldete Betrag geleistet" (received == claim.amountMinorUnits)]]

def withPrincipal (d : Dossier) (source : String) (resume : PrincipalRemedy → Guard) : Guard :=
  d.originalAmountMinorUnits.checked "Vollständiger Zahlungsbetrag des betroffenen Auftrags" [source] fun amount =>
    .all [.check "Konkreter tatsächlich verlangter Zahlungsbetrag ist positiv" (amount > 0),
      resume ⟨d.component.order.payment.payer,d.component.order.context.scope.serviceProvider,amount⟩]

def withRemainingPrincipal (d : Dossier) (wrong : IdentifierDefense) (source : String)
    (resume : PrincipalRemedy → Guard) : Guard :=
  withPrincipal d source fun original => wrong.withExcludedPart d fun excluded =>
    if original.amountMinorUnits < excluded then
      fact wrongCodeSource "Der angeblich ausgeschlossene Teilbetrag übersteigt den ursprünglichen Betrag desselben Zahlungsauftrags" .disputed
    else .all [.check "Der von dieser Auftragseingabe erfasste Erstattungsausschluss lässt einen positiven verbleibenden Anspruch"
        (excluded < original.amountMinorUnits),
      resume {original with amountMinorUnits := original.amountMinorUnits - excluded}]

def pushAmountOwed (d : Dossier) (b : ExecutionProblem) (received : Datum (Option ReceiptProof))
    (wrong : IdentifierDefense) (resume : PrincipalRemedy → Guard) : Guard := .all [
  d.core pushRefundSource,d.payerTriggered pushRefundSource,b.notOrIncorrect d pushRefundSource,
  .deny (received.checked "Nachweis des ungekürzten Geldeingangs beim Empfängerdienstleister" [pushReceiptSource] fun
    | none => .bottom | some arrival => arrival.full d pushReceiptSource),
  withRemainingPrincipal d wrong pushRefundSource resume]

def pushServicingProviderOwes (d : Dossier) (b : ExecutionProblem) (received : Datum (Option ReceiptProof))
    (wrong : IdentifierDefense) (candidate : String) : Guard := .all [
  (match d.component.order.order.route with
  | .throughInitiation _ known => fact pushPispSource "Tatsächlich vom Zahler über einen Zahlungsauslösedienst eingeleitete Zahlung" known
  | .unknown => gap pushPispSource "Auslösung über einen konkret beteiligten Zahlungsauslösedienst"
  | .disputed => fact pushPispSource "Rechtliche Einordnung des konkret verwendeten Zahlungsauslösediensts ist streitig" .disputed
  | _ => .bottom),
  pushAmountOwed d b received wrong fun principal =>
    .check "Erstattung und gegebenenfalls Kontoberichtigung treffen den kontoführenden Dienstleister statt den Auslösedienst"
      (principal.provider == candidate)]

structure PayerAccountEntry where
  subject : ComponentReference
  account : Account
  charged : DatedEvent
  actualDebitForThisPayment : Evidence := .unknown
  deriving Repr

def PayerAccountEntry.bound (a : PayerAccountEntry) (d : Dossier) : Guard := .all [
  a.subject.matches d.component pushRestorationSource,
  a.account.belongs d.component.order.context.scope pushRestorationSource,
  .check "Belastung betrifft das Zahlungskonto dieses Zahlers" (a.account.namedHolders.contains d.component.order.payment.payer),
  a.charged.observed d.component.order.context.contract.asOf "Zahlungskonto ist mit diesem Auftrag tatsächlich belastet"
    pushRestorationSource,
  fact pushRestorationSource "Konkrete Belastungsbuchung betrifft den rechtlich zu erstattenden Betrag im geprüften Zahlungsdienstverhältnis"
    a.actualDebitForThisPayment]

def withAccountRestoration (d : Dossier) (owed : Guard) (account : Datum (Option PayerAccountEntry))
    (next : PayerAccountEntry → Guard) : Guard := .all [
  owed,account.checked "Konkret belastetes Zahlungskonto oder belegtes Fehlen einer Kontobelastung" [pushRestorationSource] fun
    | none => .bottom
    | some entry => .all [entry.bound d,next entry]]

structure AccountCorrection where
  subject : ComponentReference
  account : String
  recorded : DatedEvent
  fullCounterfactualPositionEstablished : Evidence := .unknown
  promptlyRecorded : Evidence := .unknown
  correctionAfterDebitAtSharedMark : Evidence := .unknown
  deriving Repr

def AccountCorrection.fulfilled (r : AccountCorrection) (a : PayerAccountEntry) (d : Dossier) : Guard := .all [
  a.bound d,r.subject.matches d.component pushRestorationSource,
  .check "Kontoberichtigung betrifft genau dasselbe mit der Zahlung belastete Konto" (r.account == a.account.id),
  r.recorded.observed d.component.order.context.contract.asOf "Kontostand und Zinsfolgen wurden konkret berichtigt" pushRestorationSource,
  chronology pushRestorationSource [a.charged.event,r.recorded.event],
  ordered a.charged.event r.recorded.event r.correctionAfterDebitAtSharedMark
    "Berichtigung folgt auf die individuell zugeordnete Belastung" pushRestorationSource,
  fact pushRestorationSource "Konto entspricht mit seinen weiteren tatsächlichen Buchungen und dem maßgeblichen Zinsbezug der Lage ohne den Ausführungsfehler"
    r.fullCounterfactualPositionEstablished,
  fact pushRestorationSource "Berichtigung des konkret belasteten Kontos erfolgt in der gesetzlichen Unverzüglichkeit" r.promptlyRecorded]

structure PayeePerformance where
  relationship : PayeeRole
  subject : ComponentReference
  establishedProof : DatedEvent
  allOwnExecutionDutiesProven : Evidence := .unknown
  residualBasisForThePayersRefundEstablished : Evidence := .unknown
  deriving Repr

def PayeePerformance.assessed (a : PayeePerformance) (d : Dossier) : Guard := .all [
  a.relationship.bound d pullRefundSource,a.subject.matches d.component pullRefundSource,
  a.establishedProof.observed d.component.order.context.contract.asOf "Empfängerdienstleister erbringt zugeordnete Beweise zu seiner Ausführung"
    pullRefundSource,
  fact pullRefundSource "Die für diese Zahlung konkret einschlägigen Pflichten des Empfängerdienstleisters sind vollständig nachgewiesen"
    a.allOwnExecutionDutiesProven,
  fact pullRefundSource "Trotz belegter Erfüllung auf Empfängerseite ist für denselben Vorgang ein konkreter Grund der Zahlererstattung festgestellt"
    a.residualBasisForThePayersRefundEstablished]

def pullOrderTransmissionOwed (d : Dossier) (b : ExecutionProblem) (addressee : PayeeRole) : Guard := .all [
  d.core pullForwardSource,d.payeeTriggered pullForwardSource,addressee.bound d pullForwardSource,
  b.notOrIncorrect d pullForwardSource]

def pullTransmissionFulfilled (d : Dossier) (b : ExecutionProblem) (addressee : PayeeRole) (forwarding : ForwardedOrder)
    (provedWithoutCulpableDelay : Evidence) (issuedBeforeForwardingAtSameMark : Evidence := .unknown) : Guard := .all [
  pullOrderTransmissionOwed d b addressee,forwarding.subject.matches d.component pullForwardSource,
  .check "Auftrag wurde vom konkreten Empfängerdienstleister an den verantwortlichen Zahlerdienstleister weitergeleitet"
    (forwarding.order == d.component.order.order.id && forwarding.sender == d.component.recipientProvider &&
      forwarding.recipient == d.component.order.context.scope.serviceProvider),
  forwarding.communicated.observed d.component.order.context.contract.asOf "Konkreter Zahlungsauftrag wurde tatsächlich oder erneut übermittelt" pullForwardSource,
  chronology pullForwardSource [d.component.order.order.issued,forwarding.communicated.event],
  ordered d.component.order.order.issued forwarding.communicated.event issuedBeforeForwardingAtSameMark
    "Weiterleitung bezieht sich auf einen tatsächlich schon erteilten Auftrag" pullForwardSource,
  fact pullForwardSource "Es handelt sich um den rechtlich relevanten identischen weitergeleiteten Zahlungsauftrag"
    forwarding.actualDeliveryOfThisPaymentOrder,
  fact pullForwardSource "Tatsächliche erneute oder erstmalige Übermittlung erfolgte ohne schuldhaftes Zögern" provedWithoutCulpableDelay]

def pullAmountOwed (d : Dossier) (b : ExecutionProblem) (performance : PayeePerformance)
    (wrong : IdentifierDefense) (resume : PrincipalRemedy → Guard) : Guard := .all [
  d.core pullRefundSource,d.payeeTriggered pullRefundSource,b.notOrIncorrect d pullRefundSource,
  performance.assessed d,withRemainingPrincipal d wrong pullRefundSource resume]

inductive FeeAgainst where
  | section675qParagraphOne | section675qParagraphTwo
  deriving BEq, Repr

structure UnlawfulFee where
  subject : ComponentReference
  feeId : String
  removed : DatedEvent
  normPosition : FeeAgainst
  deductedMinorUnits : Datum Nat
  comparisonBasisMatchesPayment : Evidence := .unknown
  legallyContravenesThisRuleForPreciselyThisFee : Evidence := .unknown
  recipientTermsOfDeduction : Datum PaymentTransferAmounts.RecipientRegime := .unknown
  deriving Repr

def UnlawfulFee.withAmount (a : UnlawfulFee) (d : Dossier) (source : String) (next : Nat → Guard) : Guard := .all [
  a.subject.matches d.component source,
  .check "Entgeltabzug ist konkret bezeichnet" !a.feeId.isEmpty,
  a.removed.observed d.component.order.context.contract.asOf "Betrag wurde gerade bei der zugeordneten Übermittlung abgezogen" source,
  chronology source [d.component.order.order.issued,a.removed.event],
  fact source "Abzug verstößt bei genau dieser Zahlung und betreffender Position gegen § 675q"
    a.legallyContravenesThisRuleForPreciselyThisFee,
  let comparable := fact source "Gesamtsumme und Teilabzug sind in derselben Zahlungseinheit bestimmt" a.comparisonBasisMatchesPayment
  if !comparable.established then comparable
  else .all [comparable,
    d.originalAmountMinorUnits.checked "Ursprünglicher korrespondierender Zahlungsbetrag" [source] fun total =>
      a.deductedMinorUnits.checked "Rechtlich maßgeblicher rechtswidrig abgezogener Teilbetrag" [source] fun missing =>
        .all [.check "Konkret einzufordernder Teilabzug ist positiv und liegt innerhalb der Zahlung" (missing > 0 && missing ≤ total),
          next missing]]]

def pushFeeToPayee (d : Dossier) (a : UnlawfulFee) (proof : Datum (Option ReceiptProof))
    (next : Nat → Guard) : Guard := .all [
  d.core pushFeeSource,d.payerTriggered pushFeeSource,
  .check "Entgeltabzug verletzt für diese Rechtsfolge konkret § 675q Absatz 1"
    (a.normPosition == .section675qParagraphOne),
  .deny (PaymentTransferAmounts.transferExcluded d.component),
  .deny (proof.checked "Absatz 1 kann durch konkreten ungekürzten Geldeingang ausgeschlossen sein" [pushReceiptSource] fun
    | none => .bottom | some p => p.full d pushReceiptSource),
  a.withAmount d pushFeeSource next]

def pullFeeToPayee (d : Dossier) (a : UnlawfulFee) (q : PayeeRole) (next : Nat → Guard) : Guard := .all [
  d.core pullFeeSource,d.payeeTriggered pullFeeSource,q.bound d pullFeeSource,
  (match a.normPosition with
  | .section675qParagraphOne => .deny (PaymentTransferAmounts.transferExcluded d.component)
  | .section675qParagraphTwo =>
    a.recipientTermsOfDeduction.checked "Vertragliche Anwendung des § 675q Abs. 2 für genau diesen Entgeltabzug" [pullFeeSource] fun applicable =>
      applicable.ordinaryApplies d.component q.relationship .priorDeduction a.removed pullFeeSource),
  a.withAmount d pullFeeSource next]

structure ForwardingProof where
  subject : ComponentReference
  plan : PayeePlan
  sent : ForwardedOrder
  directDebitTerms : Datum (Option DirectDebitSettlement)
  actuallyProvenByRecipientProvider : Evidence := .unknown
  deriving Repr

def ForwardingProof.timed (f : ForwardingProof) (d : Dossier) (within : Bool) (source : String) : Guard := .all [
  f.subject.matches d.component source,f.sent.subject.matches d.component source,
  .check "Weiterleitungsnachweis betrifft den richtigen Zahlungsauftrag, Sender und empfangenden Zahlerdienstleister"
    (f.sent.order == d.component.order.order.id && f.sent.sender == d.component.recipientProvider &&
      f.sent.recipient == d.component.order.context.scope.serviceProvider),
  f.sent.communicated.observed d.component.order.context.contract.asOf "Der tatsächlich übermittelte Zahlungsauftrag ist konkret nachgewiesen"
    source,
  chronology source [d.component.order.order.issued,f.plan.agreement.event,
    f.plan.pointOfOrderReceiptByRecipientProvider.event,f.sent.communicated.event],
  ordered f.plan.pointOfOrderReceiptByRecipientProvider.event f.sent.communicated.event f.sent.receivedBeforeForwardingAtSameMark
    "Tatsächliche Weiterleitung ist dem bereits erhaltenen Zahlungsauftrag zugeordnet" source,
  fact source "Übermittlung der konkreten Anweisung durch die verantwortliche Empfängerbank ist rechtlich durch den geprüften Beleg festgestellt"
    f.actuallyProvenByRecipientProvider,
  fact source "Die geprüfte tatsächliche Information ist die gesetzlich maßgebliche Weitergabe gerade dieses Auftrags"
    f.sent.actualDeliveryOfThisPaymentOrder,
  f.plan.withAgreedDeadline d.component fun general =>
    f.sent.communicated.localTime.checked "Rechtlich belegter Zeitpunkt der konkreten Weiterleitung" [source] fun t =>
      f.directDebitTerms.checked "Zusätzliche konkrete Verrechnungsfrist im Lastschriftfall" [source] fun
        | none => .check "Tatsächlicher Zeitpunkt wird mit der einschlägigen Weiterleitungsfrist verglichen" (within == t.noLaterThan general)
        | some payDay => payDay.withDeadline f.plan d.component fun deadline =>
          .all [chronology source [f.sent.communicated.event,payDay.notice.event,f.plan.pointOfOrderReceiptByRecipientProvider.event],
            ordered payDay.notice.event f.sent.communicated.event payDay.noticeAvailableBeforeTransmissionAtSameMark
              "Mitgeteilter Fälligkeitstag war bereits für diese tatsächliche Übermittlung bekannt" source,
            .check "Tatsächliche Übermittlung wird mit der vereinbarten und einschlägigen Verrechnungsfrist verglichen"
              (within == (t.noLaterThan general && t.noLaterThan deadline))]]

structure LateArrivalReview where
  actualArrival : ReceiptProof
  plan : PayerPlan
  timelyArrivalProved : Datum (Option ReceiptProof)
  deriving Repr

def LateArrivalReview.coherent (p : LateArrivalReview) (d : Dossier) : Guard :=
  match p.timelyArrivalProved.value?.join with
  | none => .top
  | some earlier =>
    if (earlier.full d timelyReceiptSource).established && (p.actualArrival.full d timelyReceiptSource).established then
      chronology timelyReceiptSource [p.actualArrival.funds.posted.event,earlier.funds.posted.event]
    else .top

def LateArrivalReview.pushRelief (p : LateArrivalReview) (d : Dossier) (source : String) : Guard :=
  let consistent := p.coherent d
  if !consistent.established then consistent
  else .all [d.core source,d.payerTriggered source,p.actualArrival.timed d p.plan false source,
    .deny (p.timelyArrivalProved.checked "Gegenbeweis des rechtzeitigen vollständigen Geldeingangs für dieselbe Haftungsfrage" [timelyReceiptSource] fun
      | none => .bottom | some timely => timely.timed d p.plan true timelyReceiptSource)]

def LateArrivalReview.payerCanRequireAssertion (p : LateArrivalReview) (d : Dossier) : Guard :=
  p.pushRelief d pushDemandSource

def LateArrivalReview.payerBankCanClaimCredit (p : LateArrivalReview) (d : Dossier) (payee : PayeeRole) : Guard :=
  .all [p.pushRelief d pushCreditSource,payee.bound d pushCreditSource]

def LateArrivalReview.servicingMustAssert (p : LateArrivalReview) (d : Dossier) : Guard :=
  .all [p.payerCanRequireAssertion d,
    match d.component.order.order.route with
    | .throughInitiation provider proven =>
      .all [.check "Kontoführender Dienstleister und Auslösedienst für diese Zahlung sind verschieden"
            (provider != d.component.order.context.scope.serviceProvider),
            fact latePispSource "Im maßgeblichen Fall wurde ein Zahlungsauslösedienstleister eingeschaltet" proven]
    | _ => .bottom]

def LateArrivalReview.timelyProofEndsLiability (p : LateArrivalReview) (d : Dossier) : Guard :=
  let consistent := p.coherent d
  if !consistent.established then consistent
  else .all [d.core timelyReceiptSource,d.payerTriggered timelyReceiptSource,
    p.timelyArrivalProved.checked "Eigener Nachweis des rechtzeitigen tatsächlichen Geldeingangs beim Empfängerdienstleister"
      [timelyReceiptSource] fun
      | none => .bottom
      | some proof => proof.timed d p.plan true timelyReceiptSource]

def pullCreditAfterLateForwarding (d : Dossier) (p : ForwardingProof) : Guard := .all [
  d.core pullCreditSource,d.payeeTriggered pullCreditSource,p.timed d false pullCreditSource]

def pullOnlyLateReceiptExcepts (d : Dossier) (arrived : Datum (Option ReceiptProof)) (plan : PayerPlan) : Guard :=
  arrived.checked "Nachweis des Zahlerdienstleisters zum lediglich verspäteten Empfang" [merelyLateSource] fun
    | none => .bottom
    | some proof => proof.merelyLate d plan

inductive IdentifierOnTimelyForwarding where
  | exclusionIncorporated (assessment : IdentifierDefense) (scopeLegallyEstablished : Evidence)
  | solelyRestitutionIncorporated (noIndependentExclusionForThisClaim : Evidence)
  | unknown | disputed
  deriving Repr

def pullRefundAfterTimelyForwarding (d : Dossier) (p : ForwardingProof) (b : ExecutionProblem)
    (arrived : Datum (Option ReceiptProof)) (plan : PayerPlan) (wrong : IdentifierOnTimelyForwarding)
    (next : PrincipalRemedy → Guard) : Guard := .all [
  d.core timelyForwardRefundSource,d.payeeTriggered timelyForwardRefundSource,
  p.timed d true timelyForwardRefundSource,
  .deny (pullOnlyLateReceiptExcepts d arrived plan),
  b.notOrIncorrect d timelyForwardRefundSource,
  match wrong with
  | .exclusionIncorporated review confirmed => .all [
    fact timelyForwardRefundSource "Der Verweis in Absatz 4 Satz 2 bezieht in diesem Fall auch den konkreten Kennungsausschluss ein" confirmed,
    withRemainingPrincipal d review timelyForwardRefundSource next]
  | .solelyRestitutionIncorporated confirmed => .all [
    fact timelyForwardRefundSource "Der Verweis in Absatz 4 Satz 2 betrifft im konkret beurteilten Fall nur die Erstattungsfolge" confirmed,
    withPrincipal d timelyForwardRefundSource next]
  | .unknown => gap timelyForwardRefundSource "Reichweite des Verweises auf Absatz 1 Satz 1 und 2 für den konkreten Kennungsausschluss"
  | .disputed => fact timelyForwardRefundSource "Reichweite des Verweises in Absatz 4 Satz 2 ist streitig" .disputed]

def pullRecipientCreditAfterMerelyLateReceipt (d : Dossier) (p : ForwardingProof) (arrived : ReceiptProof)
    (plan : PayerPlan) : Guard := .all [
  d.core merelyLateCreditSource,d.payeeTriggered merelyLateCreditSource,p.timed d true merelyLateCreditSource,
  arrived.merelyLate d plan]

structure CorrectedCredit where
  subject : ComponentReference
  recipientAccount : Account
  provider : String
  recorded : DatedEvent
  allocatedValueDate : Datum Date
  hypotheticalCorrectValueDate : Datum Date
  actuallyCreditedTheWholeRelevantAmount : Evidence := .unknown
  adequatelyDeterminedCorrectExecutionValuation : Evidence := .unknown
  deriving Repr

def CorrectedCredit.fulfilled (r : CorrectedCredit) (d : Dossier) (role : PayeeRole) (owed : Guard)
    (source : String) : Guard := .all [
  owed,role.bound d source,r.subject.matches d.component source,
  .check "Zinskorrektur stammt vom Empfängerdienstleister und betrifft das konkrete Zahlungskonto des Empfängers"
    (r.provider == d.component.recipientProvider && r.recipientAccount.namedHolders.contains d.component.order.payment.payee),
  r.recipientAccount.belongs role.relationship.scope source,
  r.recorded.observed d.component.order.context.contract.asOf "Zahlungsbetrag wurde tatsächlich auf dem Empfängerkonto gutgeschrieben"
    source,
  chronology source [d.component.order.order.issued,r.recorded.event],
  fact source "Konkrete Buchung ist vollständige Erfüllung der individuell zugeordneten Gutschriftsposition"
    r.actuallyCreditedTheWholeRelevantAmount,
  fact source "Das hypothetische Datum bei ordnungsgemäßer Ausführung wurde für genau diese zu korrigierende Buchung rechtlich bestimmt"
    r.adequatelyDeterminedCorrectExecutionValuation,
  r.hypotheticalCorrectValueDate.checked "Wertstellungsdatum bei ordnungsgemäßer Ausführung dieses Auftrags" [source] fun correct =>
    r.allocatedValueDate.checked "Tatsächliche Wertstellung der Korrekturgutschrift" [source] fun actual =>
      .check "Rückwirkende Wertstellung erreicht mindestens die Rechtsposition ordnungsgemäßer Ausführung"
        (compare actual correct != .gt)]

end GermanLegalLean.BGB.PaymentExecutionRemedies
