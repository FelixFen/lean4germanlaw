import GermanLegalLean.Statutes.BGB.PaymentInstrument
import GermanLegalLean.Statutes.BGB.PaymentFrameworkChange

namespace GermanLegalLean.BGB.SmallValuePaymentInstruments

open PaidBusinessManagement (fact gap chronology)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceScope (Reference ElectronicValue)
open PaymentServiceAgreements (Account DatedEvent ordered)
open PaymentFrameworkChange (Offer LeadTime)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev agreementSource := "bgb.675i.1.1.agree-provision-of-small-value-instrument"
abbrev singleSource := "bgb.675i.1.2.1.maximum-thirty-euro-per-single-payment"
abbrev spendingSource := "bgb.675i.1.2.2.maximum-hundred-fifty-euro-spending-cap"
abbrev storedSource := "bgb.675i.1.2.3.maximum-hundred-fifty-euro-stored-at-all-times"
abbrev domesticSource := "bgb.675i.1.3.two-hundred-euro-for-domestic-only-spending-or-storage"
abbrev changeFormSource := "bgb.675i.2.1.1.derogation-for-framework-amendment-form"
abbrev lossSource := "bgb.675i.2.1.2.exact-loss-rules-for-instrument-unblockable-or-further-use-unpreventable"
abbrev attributionSource := "bgb.675i.2.1.3.exact-rules-for-non-attributable-use-or-intrinsic-proof-limit"
abbrev refusalSource := "bgb.675i.2.1.4.no-refusal-notice-if-non-execution-apparent"
abbrev revocationSource := "bgb.675i.2.1.5.no-revocation-after-transmission-or-payee-consent"
abbrev deadlinesSource := "bgb.675i.2.1.6.different-execution-periods-by-agreement"
abbrev moneySource := "bgb.675i.3.1.e-money-no-sections-675u-or-675v-without-blocking"
abbrev storageSource := "bgb.675i.3.2.payment-account-or-small-instrument-worth-at-most-two-hundred"

structure Limits where
  amountPerSinglePaymentCents : Datum (Option Nat)
  spendingLimitCents : Datum (Option Nat)
  highestStoredAmountCents : Datum (Option Nat)
  onlySinglePaymentTransactions : Evidence := .unknown
  maximumStoredAtAllTimes : Evidence := .unknown
  availableOnlyForDomesticPayments : Evidence := .unknown
  deriving Repr

private def checkLimit (data : Datum (Option Nat)) (source label : String) (check : Nat → Guard) : Guard :=
  data.checked label [source] fun
    | none => fact source (label ++ " ist vertraglich oder technisch begrenzt") .no
    | some limit => check limit

def Limits.singlePaymentEligible (l : Limits) : Guard := .all [
  fact singleSource "Instrument kann ausschließlich einzelne Zahlungsvorgänge auslösen" l.onlySinglePaymentTransactions,
  checkLimit l.amountPerSinglePaymentCents singleSource "Obergrenze für jede mit dem Instrument auslösbare Einzelzahlung" fun cap =>
    .check "Einzelzahlungsbetrag ist auf höchstens 3.000 Cent begrenzt" (cap ≤ 3000)]

private def Limits.ordinaryOrDomesticCap (l : Limits) (cents : Nat) : Guard := .any [
  .check "Obergrenze liegt bei höchstens 15.000 Cent" (cents ≤ 15000),
  .all [
    .check "Obergrenze liegt bei höchstens 20.000 Cent" (cents ≤ 20000),
    fact domesticSource "Gerade dieses Instrument ist technisch und rechtlich allein für inländische Zahlungsvorgänge nutzbar"
      l.availableOnlyForDomesticPayments]]

def Limits.spendingEligible (l : Limits) : Guard :=
  checkLimit l.spendingLimitCents spendingSource "Ausgabenobergrenze des genau bezeichneten Instruments"
    (l.ordinaryOrDomesticCap)

def Limits.storageEligible (l : Limits) : Guard := .all [
  fact storedSource "Dieser Höchstbetrag kann zu keinem Zeitpunkt überschritten werden" l.maximumStoredAtAllTimes,
  checkLimit l.highestStoredAmountCents storedSource "Höchste speicherbare Geldsumme in Cent" (l.ordinaryOrDomesticCap)]

structure SmallInstrument where
  instrument : Instrument
  limits : Limits
  agreedToProvideThisSmallInstrument : Evidence := .unknown
  deriving Repr

def SmallInstrument.qualifies (i : SmallInstrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.instrument.agreedUnder c agreementSource,
  .any [i.limits.singlePaymentEligible,i.limits.spendingEligible,i.limits.storageEligible]]

def SmallInstrument.contractCanProvide (i : SmallInstrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.qualifies c,
  fact agreementSource "Dieser Zahlungsdienstevertrag sieht die Überlassung des konkret bestimmten Kleinbetragsinstruments vor"
    i.agreedToProvideThisSmallInstrument]

inductive Position where
  | frameworkOfferForm
  | userLossNotice | providerReportingMeans | providerPreventFurtherUse | providerEvidenceOfReport | payerProtectionAfterReport
  | bankUnauthorizedExpenses | bankRefundUnauthorized | payerOrdinaryLiability | payerOrdinaryExceptions | payerHeightenedLiability
  | burdenOfAuthorization | proofOfExecution
  | refusalNotice | revocation | executionPeriods
  | payerStrongAuthentication | strongAuthenticationRecourse | other
  deriving BEq, Repr

def Position.source (position : Position) : String :=
  match position with
  | .frameworkOfferForm => changeFormSource
  | .userLossNotice | .providerReportingMeans | .providerPreventFurtherUse | .providerEvidenceOfReport | .payerProtectionAfterReport =>
    lossSource
  | .bankUnauthorizedExpenses | .bankRefundUnauthorized | .payerOrdinaryLiability | .payerOrdinaryExceptions | .payerHeightenedLiability
  | .burdenOfAuthorization | .proofOfExecution => attributionSource
  | .refusalNotice => refusalSource
  | .revocation => revocationSource
  | .executionPeriods => deadlinesSource
  | .payerStrongAuthentication | .strongAuthenticationRecourse | .other => agreementSource

structure TechnicalAbility where
  instrument : InstrumentReference
  blockedIfRequested : Evidence := .unknown
  furtherUsePreventable : Evidence := .unknown
  useAttributableToAnyPaymentUser : Evidence := .unknown
  cannotProveAuthorizationDueToIntrinsicCharacteristic : Evidence := .unknown
  deriving Repr

def TechnicalAbility.lossDerogation (a : TechnicalAbility) (r : InstrumentReference) : Guard :=
  if a.instrument != r then gap lossSource "Sperrprüfung für genau dieses Kleinbetragsinstrument"
  else .any [
    .deny (fact lossSource "Konkretes Instrument kann tatsächlich gesperrt werden" a.blockedIfRequested),
    .deny (fact lossSource "Weitere Nutzung des konkreten Instruments kann verhindert werden" a.furtherUsePreventable)]

def TechnicalAbility.attributionDerogation (a : TechnicalAbility) (r : InstrumentReference) : Guard :=
  if a.instrument != r then gap attributionSource "Zuordnungs- und Nachweisprüfung für genau dieses Kleinbetragsinstrument"
  else .any [
    .deny (fact attributionSource "Nutzung kann einem Zahlungsdienstnutzer zugeordnet werden" a.useAttributableToAnyPaymentUser),
    fact attributionSource
      "Der Anbieter kann gerade wegen einer im konkreten Instrument selbst angelegten Eigenschaft eine Autorisierung nicht nachweisen"
      a.cannotProveAuthorizationDueToIntrinsicCharacteristic]

structure RefusalContext where
  instrument : InstrumentReference
  order : String
  denial : Occurrence
  exactlyThisPaymentOrderWasNotExecuted : Evidence := .unknown
  nonExecutionApparentFromContext : Evidence := .unknown
  deriving Repr

def RefusalContext.apparent (r : RefusalContext) (c : PaymentServiceAgreements.Context)
    (instrument : InstrumentReference) (order : String) : Guard := .all [
  .check "Auftragsablehnung ist derselben Bestellung und demselben Instrument zugeordnet"
    (r.instrument == instrument && !r.order.isEmpty && r.order == order && !r.denial.name.isEmpty),
  r.denial.observed c.contract.asOf "Ausführung des konkreten Auftrags ist abgelehnt" [refusalSource],
  fact refusalSource "Geprüfter Zahlungsvorgang wird tatsächlich nicht ausgeführt" r.exactlyThisPaymentOrderWasNotExecuted,
  fact refusalSource "Dass gerade der bezeichnete Auftrag nicht ausgeführt wird, geht aus dem Zusammenhang hervor"
    r.nonExecutionApparentFromContext]

structure RevocationAttempt where
  instrument : InstrumentReference
  order : String
  attempted : Occurrence
  payer : String
  transmission : Datum (Option Occurrence)
  payeeConsent : Datum (Option Occurrence)
  linkedEventsConcernThisOrder : Evidence := .unknown
  transmissionAtSharedMarkBefore : Evidence := .unknown
  consentAtSharedMarkBefore : Evidence := .unknown
  deriving Repr

def RevocationAttempt.cutoffPassed (a : RevocationAttempt) (c : PaymentServiceAgreements.Context)
    (instrument : InstrumentReference) (order : String) : Guard :=
  let candidate := fun (e : Datum (Option Occurrence)) (label : String) (orderAtSharedMark : Evidence) =>
    e.checked label [revocationSource] fun
      | none => fact revocationSource label .no
      | some recorded => .all [
        recorded.observed c.contract.asOf label [revocationSource],
        ordered recorded a.attempted orderAtSharedMark
          "Die konkret zugeordnete Übermittlung oder Empfängerzustimmung ging dem Widerruf voraus" revocationSource]
  .all [
    .check "Zu beurteilender Widerruf betrifft genau den Auftrag des Zahler-Nutzers mit diesem Instrument"
      (a.instrument == instrument && a.order == order && !order.isEmpty && a.payer == c.scope.user &&
        (c.role == .payer || c.role == .both)),
    a.attempted.observed c.contract.asOf "Konkreter Widerruf des Zahlungsauftrags ist erklärt" [revocationSource],
    fact revocationSource "Für den Widerruf vorgesehene Vorgänge sind dem genauen Auftrag und Empfänger zugeordnet"
      a.linkedEventsConcernThisOrder,
    (let events := [c.contract.concluded,a.attempted] ++ [a.transmission.value?.join,a.payeeConsent.value?.join].filterMap id
     chronology revocationSource events),
    .any [
      candidate a.transmission "Auftrag wurde tatsächlich übermittelt" a.transmissionAtSharedMarkBefore,
      candidate a.payeeConsent "Zahler hat dem Zahlungsempfänger tatsächlich für diesen Auftrag zugestimmt" a.consentAtSharedMarkBefore]]

structure AlternativeSchedule where
  instrument : InstrumentReference
  order : String
  differingDeadline : Datum Moment
  legallyDiffersForThisPaymentFromSection675s : Evidence := .unknown
  deriving Repr

def AlternativeSchedule.approved (a : AlternativeSchedule) (instrument : InstrumentReference) (order : String) : Guard := .all [
  .check "Abweichende Ausführungsfrist ist genau diesem Instrument und dem bezeichneten Zahlungsauftrag zugeordnet"
    (a.instrument == instrument && !order.isEmpty && a.order == order),
  a.differingDeadline.checked "Konkret festgelegte abweichende Ausführungsfrist" [deadlinesSource] fun moment =>
    fact deadlinesSource s!"Für diese Zahlung gilt abweichend der rechtlich vereinbarte Endzeitpunkt {moment.display}"
      a.legallyDiffersForThisPaymentFromSection675s]

inductive Basis where
  | amendment
  | loss (technical : TechnicalAbility)
  | noAttribution (technical : TechnicalAbility)
  | refusal (case : RefusalContext)
  | revocation (case : RevocationAttempt)
  | deadline (schedule : AlternativeSchedule)
  | unknown | disputed
  deriving Repr

def Basis.source (basis : Basis) (position : Position) : String :=
  match basis with
  | .amendment => changeFormSource
  | .loss _ => lossSource
  | .noAttribution _ => attributionSource
  | .refusal _ => refusalSource
  | .revocation _ => revocationSource
  | .deadline _ => deadlinesSource
  | .unknown | .disputed => position.source

structure Deviation where
  instrument : InstrumentReference
  caseId : String
  forPosition : Position
  agreed : Occurrence
  affected : Occurrence
  legallyAgreedBeforeTheSpecificOccasion : Evidence := .unknown
  agreementPrecedesAffectedEventAtSharedMark : Evidence := .unknown
  basis : Basis
  frameworkAppliesAtSharedMark : Evidence := .unknown
  instrumentAgreementAppliesAtSharedMark : Evidence := .unknown
  deriving Repr

private def Deviation.bound (d : Deviation) (i : SmallInstrument) (c : PaymentServiceAgreements.Context)
    (position : Position) : Guard :=
  let source := d.basis.source position
  .all [
  i.contractCanProvide c,
  .check "Vereinbarung betrifft genau dieses Kleinbetragsinstrument, den benannten Vorgang und die konkrete Normposition"
    (d.instrument == i.instrument.ref && d.forPosition == position && !d.caseId.isEmpty &&
      !d.agreed.name.isEmpty && !d.affected.name.isEmpty),
  d.agreed.observed c.contract.asOf "Gesetzlich begrenzte Abweichung ist zwischen diesen Parteien getroffen" [source],
  d.affected.observed c.contract.asOf "Anlass, für den die Abweichung beansprucht wird" [source],
  chronology source [c.contract.concluded,i.instrument.agreement,d.agreed,d.affected],
  ordered c.contract.concluded d.affected d.frameworkAppliesAtSharedMark
    "Zahlungsdienstevertrag gilt bereits am maßgeblichen Anlass" source,
  ordered i.instrument.agreement d.affected d.instrumentAgreementAppliesAtSharedMark
    "Abrede für genau dieses bereitgestellte Instrument gilt am maßgeblichen Anlass" source,
  ordered d.agreed d.affected d.agreementPrecedesAffectedEventAtSharedMark
    "Konkrete Abrede geht dem von ihr geregelten Ereignis voraus" source,
  fact source "Wirksame Vereinbarung gilt für das bezeichnete Instrument und reicht sachlich bis zur konkret untersuchten Position"
    d.legallyAgreedBeforeTheSpecificOccasion]

def Deviation.permitted (d : Deviation) (i : SmallInstrument) (c : PaymentServiceAgreements.Context)
    (position : Position) : Guard := .all [
  d.bound i c position,
  match d.basis with
  | .amendment => .check "Formabweichung ist auf § 675g Abs. 1 begrenzt" (position == .frameworkOfferForm)
  | .loss technical => .all [
    .check "Sperrausnahme betrifft nur die genau benannten Regeln zum Verlust, Meldemittel oder Haftung nach Meldung"
      ([.userLossNotice,.providerReportingMeans,.providerPreventFurtherUse,.providerEvidenceOfReport,
        .payerProtectionAfterReport].contains position),
    technical.lossDerogation d.instrument]
  | .noAttribution technical => .all [
    .check "Zuordnungsausnahme betrifft nur die genau bezeichneten Haftungs- und Beweisregeln"
      ([.bankUnauthorizedExpenses,.bankRefundUnauthorized,.payerOrdinaryLiability,.payerOrdinaryExceptions,
        .payerHeightenedLiability,.payerProtectionAfterReport,.burdenOfAuthorization,.proofOfExecution].contains position),
    technical.attributionDerogation d.instrument]
  | .refusal context => .all [
    .check "Derselbe Erlaubnisweg betrifft die Unterrichtung bei Ablehnung" (position == .refusalNotice),
    .check "Spezielle Prüfung betrifft dieselbe tatsächliche Ablehnung"
      (d.affected.name == context.denial.name && d.affected.atTime == context.denial.atTime),
    context.apparent c d.instrument d.caseId]
  | .revocation attempt => .all [
    .check "Derselbe Erlaubnisweg betrifft ausschließlich den Widerruf des Zahlungsauftrags" (position == .revocation),
    .check "Spezielle Prüfung betrifft denselben tatsächlichen Widerrufsvorgang"
      (d.affected.name == attempt.attempted.name && d.affected.atTime == attempt.attempted.atTime),
    attempt.cutoffPassed c d.instrument d.caseId]
  | .deadline schedule => .all [
    .check "Derselbe Erlaubnisweg betrifft ausschließlich Ausführungsfristen" (position == .executionPeriods),
    schedule.approved d.instrument d.caseId]
  | .unknown => gap position.source "Grund der konkret vereinbarten Abweichung"
  | .disputed => fact position.source "Grund der konkret vereinbarten Abweichung ist streitig" .disputed]

def Deviation.offerWithAlternativeForm (d : Deviation) (o : Offer) (i : SmallInstrument)
    (c : PaymentServiceAgreements.Context) (window : LeadTime) : Guard := .all [
  d.permitted i c .frameworkOfferForm,
  .check "Formabweichung betrifft exakt das tatsächlich gestellte Änderungsangebot"
    (d.caseId == o.id && d.affected.name == o.communicated.event.name && d.affected.atTime == o.communicated.event.atTime),
  o.identified c changeFormSource,
  o.applicable.inStatutoryForm c ⟨'g',1,1⟩ o.id o.communicated.event.atTime,
  o.minimumLeadMet window]

inductive ElectronicStorage where
  | paymentAccount (held : Account) (storesExactlyThatElectronicValue : Evidence) (canBlockThisAccount : Evidence)
  | onSmallInstrument (small : SmallInstrument) (valueInLegalEuroCents : Datum Nat)
      (storesExactlyThatElectronicValue : Evidence) (canBlockThisInstrument : Evidence)
  | unknown | disputed
  deriving Repr

structure ElectronicAssessment where
  scope : Reference
  value : ElectronicValue
  storage : ElectronicStorage
  payerProviderControlsThisExactStorage : Evidence := .unknown
  assignedToThisPayerAndValue : Evidence := .unknown
  deriving Repr

private def Limits.consistentStoredAmount (l : Limits) (stored : Nat) : Guard :=
  match l.highestStoredAmountCents.value?.join with
  | some cap =>
    if cap < stored then
      match l.maximumStoredAtAllTimes with
      | .yes | .disputed =>
        fact storageSource "Tatsächlich zugeordnetes E-Geld übersteigt die für dasselbe Instrument belegte absolute Speichergrenze" .disputed
      | _ => .top
    else .top
  | none => .top

def ElectronicAssessment.qualifies (e : ElectronicAssessment) (c : PaymentServiceAgreements.Context) : Guard := .all [
  c.bound moneySource,
  .check "Ausnahme wird für den Dienstleister des genau bezeichneten Zahlers und sein E-Geld untersucht"
    (e.scope == c.scope && (c.role == .payer || c.role == .both)),
  e.value.scope.identified,e.value.qualifies e.value.scope,
  fact moneySource "Rechtlich geprüftes E-Geld und technischer Speicher gehören zu genau diesem Zahler"
    e.assignedToThisPayerAndValue,
  fact moneySource "Gerade der Dienstleister des Zahlers kann über die Sperrbarkeit des konkreten Speichers befinden"
    e.payerProviderControlsThisExactStorage]

def ElectronicAssessment.excludesLiabilityRules (e : ElectronicAssessment) (c : PaymentServiceAgreements.Context)
    (position : Position) : Guard := .all [
  e.qualifies c,
  .check "§ 675i Abs. 3 betrifft allein den Sachbereich der §§ 675u und 675v"
    ([.bankUnauthorizedExpenses,.bankRefundUnauthorized,.payerOrdinaryLiability,.payerOrdinaryExceptions,
      .payerHeightenedLiability,.payerProtectionAfterReport,.payerStrongAuthentication,.strongAuthenticationRecourse].contains position),
  match e.storage with
  | .paymentAccount held legitimate blockable => .all [
      held.belongs c.scope storageSource,
      fact storageSource "Zahlungskonto speichert genau den belegten E-Geld-Wert" legitimate,
      .deny (fact moneySource "Dienstleister des Zahlers kann das konkrete E-Geld-Speicherkonto sperren" blockable)]
  | .onSmallInstrument small cents legitimate blockable => .all [
      small.qualifies c,
      cents.checked "Rechtlich festgestellter tatsächlich gespeicherter E-Geld-Wert genau dieses Instruments in Eurocent" [storageSource]
        fun amount =>
          let consistent := small.limits.consistentStoredAmount amount
          if !consistent.established then consistent
          else .check "Der gespeicherte und rechtlich zugeordnete Wert des Instruments überschreitet 20.000 Cent nicht" (amount ≤ 20000),
      fact storageSource "Gerade dieses Kleinbetragsinstrument speichert den zugeordneten E-Geld-Wert" legitimate,
      .deny (fact moneySource "Dienstleister des Zahlers kann das konkrete Kleinbetragsinstrument sperren" blockable)]
  | .unknown => gap storageSource "E-Geld-Zahlungskonto oder genau bezeichnetes E-Geld-Kleinbetragsinstrument"
  | .disputed => fact storageSource "Speicherort des geprüften E-Gelds oder dessen mögliche Sperrung ist streitig" .disputed]

end GermanLegalLean.BGB.SmallValuePaymentInstruments
