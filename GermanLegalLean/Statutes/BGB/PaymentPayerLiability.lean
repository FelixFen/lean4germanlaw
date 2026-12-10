import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefund
import GermanLegalLean.Statutes.BGB.PaymentInstrumentForTransaction
import GermanLegalLean.Statutes.BGB.PaymentInstrumentIssuerDuties
import GermanLegalLean.Statutes.BGB.PaymentUserInstrumentDuties

namespace GermanLegalLean.BGB.PaymentPayerLiability

open PaidBusinessManagement (fact gap chronology)
open PaymentUnauthorizedRefund (Rules)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentUserInstrumentDuties (Incident LossNotice)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev limitSource := "bgb.675v.1.1.payer-loss-liability-up-to-fifty-euros"
abbrev unavoidableSource := "bgb.675v.2.1.1.no-limited-liability-if-loss-or-misuse-was-undetectable-before-payment"
abbrev providerCauseSource := "bgb.675v.2.1.2.no-limited-liability-if-provider-side-caused-instrument-loss"
abbrev fullSource := "bgb.675v.3.1.full-liability-for-caused-damage-in-statutory-cases"
abbrev fraudSource := "bgb.675v.3.1.1.full-damage-for-payer-fraud"
abbrev culpableSource := "bgb.675v.3.1.2.intentional-or-grossly-negligent-causal-breach"
abbrev dutySource := "bgb.675v.3.1.2.a.breach-of-user-duty-under-section-675l-paragraph-one"
abbrev contractualSource := "bgb.675v.3.1.2.b.breach-of-valid-instrument-terms"
abbrev noRequiredSource := "bgb.675v.4.1.1.payer-protected-if-payer-provider-did-not-require-strong-authentication"
abbrev noAcceptanceSource := "bgb.675v.4.1.2.payer-protected-if-payee-side-did-not-accept-strong-authentication"
abbrev authFraudSource := "bgb.675v.4.2.fraud-removes-strong-authentication-protection"
abbrev recourseSource := "bgb.675v.4.3.recourse-against-party-not-accepting-strong-authentication"
abbrev postReportSource := "bgb.675v.5.1.no-payer-liability-for-instrument-use-after-valid-loss-report"
abbrev channelsSource := "bgb.675v.5.2.no-limited-liability-if-provider-did-not-ensure-reporting-means"
abbrev reportFraudSource := "bgb.675v.5.3.fraud-removes-reporting-protections"

structure Damage where
  scope : Reference
  payment : String
  sufferingProvider : String
  id : String
  incurred : DatedEvent
  euroCents : Datum Nat
  causallyResultsFromExactlyThisUnauthorizedPayment : Evidence := .unknown
  sameMarkPaymentAlreadyCausesThisDamage : Evidence := .unknown
  deriving Repr

def Damage.linked (d : Damage) (c : PaymentUnauthorizedRefund.Case) (source : String) : Guard := .all [
  c.unauthorized source,
  .check "Schaden ist beim Zahlerdienstleister für genau die bezeichnete Zahlung und Schadensposition zugeordnet"
    (d.scope == c.relationship.scope && d.payment == c.subject.transaction.id && !d.id.isEmpty &&
      d.sufferingProvider == c.relationship.scope.serviceProvider),
  d.incurred.observed c.relationship.contract.asOf "Konkrete Schadensposition ist tatsächlich eingetreten" source,
  chronology source [c.relationship.contract.concluded,c.executed.event,d.incurred.event],
  ordered c.executed.event d.incurred.event d.sameMarkPaymentAlreadyCausesThisDamage
    "Schaden gehört zeitlich zu genau diesem bereits verursachenden Zahlungsvorgang" source,
  fact source "Der konkret verlangte Schaden entstand gerade infolge dieser unautorisierten Zahlung"
    d.causallyResultsFromExactlyThisUnauthorizedPayment]

inductive IncidentType where
  | lost | stolen | otherwiseMissing | instrumentMisuse | unknown | disputed
  deriving Repr

def IncidentType.qualifies (i : IncidentType) : Guard :=
  match i with
  | .lost | .stolen | .otherwiseMissing | .instrumentMisuse => .top
  | .unknown => gap limitSource "Verlust, Diebstahl, sonstiges Abhandenkommen oder instrumentengebundener Missbrauch"
  | .disputed => fact limitSource "Rechtlich einschlägiger Instrumentenvorfall ist streitig" .disputed

structure InstrumentUse where
  scope : Reference
  payment : String
  instrument : Instrument
  incident : String
  kind : IncidentType
  incidentOccurred : Occurrence
  used : Occurrence
  unauthorizedPaymentResultsFromUseOfThisInstrument : Evidence := .unknown
  incidentPrecedesUseAtSameMark : Evidence := .unknown
  usePrecedesPaymentAtSameMark : Evidence := .unknown
  agreementInForceAtUseAtSameMark : Evidence := .unknown
  deriving Repr

def InstrumentUse.identified (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case) (source : String) : Guard := .all [
  .check "Tatsächliche Instrumentennutzung ist für diese konkrete unautorisierte Zahlung individuell zugeordnet"
    (i.scope == c.relationship.scope && i.payment == c.subject.transaction.id && !i.incident.isEmpty),
  PaymentInstrumentForTransaction.appliesByTime i.instrument c.relationship i.payment i.used i.agreementInForceAtUseAtSameMark source,
  chronology source [c.relationship.contract.concluded,i.instrument.agreement,i.used,c.executed.event],
  ordered i.used c.executed.event i.usePrecedesPaymentAtSameMark
    "Die zugeordnete Instrumentennutzung hat vor oder als belegter Teil des ausgeführten Vorgangs stattgefunden" source,
  fact source "Der unautorisierte Vorgang beruht gerade auf der konkreten Nutzung des bezeichneten Zahlungsinstruments"
    i.unauthorizedPaymentResultsFromUseOfThisInstrument]

def InstrumentUse.qualifies (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  i.identified c limitSource,i.kind.qualifies,
  i.incidentOccurred.observed c.relationship.contract.asOf "Verlust, Diebstahl, Abhandenkommen oder Missbrauch des konkret verwendeten Instruments" [limitSource],
  chronology limitSource [i.instrument.agreement,i.incidentOccurred,i.used,c.executed.event],
  ordered i.incidentOccurred i.used i.incidentPrecedesUseAtSameMark
    "Tatsächlicher Vorfall ist der den Schaden auslösenden Instrumentennutzung zugeordnet" limitSource]

structure Detectability where
  payment : String
  instrument : InstrumentReference
  incident : String
  impossibleToNoticeBeforeThisPayment : Evidence := .unknown
  deriving Repr

def Detectability.exception (a : Detectability) (i : InstrumentUse) : Guard :=
  if a.payment != i.payment || a.instrument != i.instrument.ref || a.incident != i.incident then
    gap unavoidableSource "Fehlende Bemerkbarkeit muss für genau diese Zahlung und diesen Vorfall festgestellt werden"
  else fact unavoidableSource "Dieser Zahler konnte das einschlägige Abhandenkommen oder die einschlägige Verwendung vor diesem Zahlungsvorgang nicht bemerken"
    a.impossibleToNoticeBeforeThisPayment

inductive ProviderPerson where
  | employee | agent | branch | outsourcingEntity | other | unknown | disputed
  deriving Repr

structure ProviderLossCause where
  payment : String
  instrument : InstrumentReference
  incident : String
  person : String
  affiliatedProvider : String
  classOfPerson : ProviderPerson
  legallyActsForThatPaymentProvider : Evidence := .unknown
  causedTheLossOfThisInstrument : Evidence := .unknown
  deriving Repr

def ProviderLossCause.exception (a : ProviderLossCause) (i : InstrumentUse) : Guard :=
  if a.payment != i.payment || a.instrument != i.instrument.ref || a.incident != i.incident then
    gap providerCauseSource "Verlustursache muss das konkrete Zahlungsinstrument und diesen Vorfall betreffen"
  else .all [
    .check "Handelnde Person oder Stelle und der zugehörige Zahlungsdienstleister sind bezeichnet"
      (!a.person.isEmpty && !a.affiliatedProvider.isEmpty),
    (match a.classOfPerson with
    | .employee | .agent | .branch | .outsourcingEntity => .top
    | .other => .bottom
    | .unknown => gap providerCauseSource "Konkrete Stellung des Verursachers beim Zahlungsdienstleister"
    | .disputed => fact providerCauseSource "Einordnung des Verursachers beim Zahlungsdienstleister ist streitig" .disputed),
    fact providerCauseSource "Der bezeichnete Verursacher hat seine behauptete gesetzlich erfasste Stellung bei einem Zahlungsdienstleister"
      a.legallyActsForThatPaymentProvider,
    fact providerCauseSource "Genau das Abhandenkommen dieses Zahlungsinstruments wurde durch den benannten Verursacher ausgelöst"
      a.causedTheLossOfThisInstrument]

structure FraudAssessment where
  scope : Reference
  payment : String
  payer : String
  damage : String
  conduct : Datum (Option DatedEvent)
  fraudulentIntentPertainsToThisPaymentAndDamage : Evidence := .unknown
  deriving Repr

def FraudAssessment.fraud (f : FraudAssessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage)
    (source : String) : Guard :=
  if f.scope != c.relationship.scope || f.payment != c.subject.transaction.id || f.payer != c.subject.transaction.payer ||
      f.damage != loss.id then
    gap source "Betrugsprüfung des Zahlers ist genau dieser Zahlung und Schadensposition zuzuordnen"
  else f.conduct.checked "Fallbezogenes Handeln des Zahlers in betrügerischer Absicht" [source] fun
    | none => .bottom
    | some happening => .all [
      happening.observed c.relationship.contract.asOf "Dem konkreten Zahler zuzurechnendes Verhalten ist belegt" source,
      chronology source [c.executed.event,loss.incurred.event,happening.event],
      fact source "Betrügerische Absicht des Zahlers ist für den konkret betroffenen Anspruch festgestellt"
        f.fraudulentIntentPertainsToThisPaymentAndDamage]

inductive Negligence where
  | intentional | grosslyNegligent | ordinary | noFault | unknown | disputed
  deriving Repr

inductive BrokenRule where
  | securityOfInstrument (receipt : PaymentUserInstrumentDuties.Receipt)
  | dutyToReport (incident : Incident) (rule : PaymentUserInstrumentDuties.NoticeDuty)
  | agreedInstrumentCondition (condition : PaymentUserInstrumentDuties.Condition)
      (alreadyEffectiveAtBreachAtSameMark : Evidence)
  | unknown | disputed
  deriving Repr

structure Breach where
  scope : Reference
  payment : String
  damage : String
  actor : String
  instrument : Instrument
  applicableRule : BrokenRule
  breach : Occurrence
  breachedThisExactDuty : Evidence := .unknown
  causedTheConcreteDamage : Evidence := .unknown
  fault : Negligence
  beforeDamageAtSameMark : Evidence := .unknown
  dutyAlreadyOwedAtSameMark : Evidence := .unknown
  deriving Repr

def Breach.ruleApplies (b : Breach) (c : PaymentUnauthorizedRefund.Case) : Guard :=
  match b.applicableRule with
  | .securityOfInstrument receipt => .all [
    receipt.protectObligation b.instrument c.relationship,
    chronology dutySource [b.instrument.agreement,receipt.receipt,b.breach],
    ordered receipt.receipt b.breach b.dutyAlreadyOwedAtSameMark
      "Schutzpflicht für die Sicherheitsmerkmale dieses Instruments bestand bereits beim Verstoß" dutySource]
  | .dutyToReport incident rule => .all [
    incident.noticeOwed b.instrument c.relationship rule,
    incident.knowledge.checked "Kenntnis, aus der gerade die verletzte Meldepflicht folgt" [dutySource] fun
      | none => .bottom
      | some known => .all [
        chronology dutySource [b.instrument.agreement,known,b.breach],
        ordered known b.breach b.dutyAlreadyOwedAtSameMark
          "Kenntnis vom rechtlich zugeordneten Vorfall bestand bereits beim behaupteten Meldeverstoß" dutySource]]
  | .agreedInstrumentCondition term sameMark => .all [
    term.effectiveToThisExtent b.instrument c.relationship,
    chronology contractualSource [b.instrument.agreement,term.agreed,b.breach],
    ordered term.agreed b.breach sameMark "Die konkrete Ausgabe- oder Nutzungsbedingung galt beim Verstoß bereits"
      contractualSource]
  | .unknown => gap culpableSource "Ob eine gesetzliche Pflicht oder wirksame Bedingung für das konkrete Instrument verletzt ist"
  | .disputed => fact culpableSource "Welche genau zugeordnete Pflicht für diesen Vorgang galt, ist streitig" .disputed

def Breach.supportsFullLiability (b : Breach) (c : PaymentUnauthorizedRefund.Case) (loss : Damage) : Guard := .all [
  .check "Verhalten betrifft den Zahler, genau diese Zahlung und denselben dadurch verursachten Schaden"
    (b.scope == c.relationship.scope && b.payment == c.subject.transaction.id && b.damage == loss.id &&
      b.actor == c.subject.transaction.payer),
  b.breach.observed c.relationship.contract.asOf "Konkreter pflichtwidriger Vorgang ist tatsächlich belegt" [culpableSource],
  chronology culpableSource [c.executed.event,loss.incurred.event,b.breach],
  ordered b.breach loss.incurred.event b.beforeDamageAtSameMark
    "Konkrete Verletzung hat zeitlich zur Entstehung dieses Schadens beigetragen" culpableSource,
  b.ruleApplies c,
  fact culpableSource "Genau die rechtlich relevante gesetzliche Pflicht oder vertragliche Bedingung ist verletzt" b.breachedThisExactDuty,
  fact culpableSource "Gerade diese Verletzung hat den konkreten Schaden verursacht" b.causedTheConcreteDamage,
  fact culpableSource "Verletzung beruht beim konkret betrachteten Zahler auf Vorsatz oder grober Fahrlässigkeit"
    (match b.fault with
     | .intentional | .grosslyNegligent => .yes
     | .ordinary | .noFault => .no
     | .unknown => .unknown | .disputed => .disputed)]

inductive Factor where
  | knowledge | possession | inherence
  deriving BEq, DecidableEq, Repr

structure Method where
  scope : Reference
  payment : String
  id : String
  factors : List Factor
  factorsJuristicallyAssignedToThisSpecificAuthentication : Evidence := .unknown
  elementsIndependent : Evidence := .unknown
  confidentialityProtected : Evidence := .unknown
  deriving Repr

def Method.strong (m : Method) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  .check "Konkret geprüftes Authentifizierungsverfahren gehört zur genau bezeichneten Zahlung"
    (m.scope == c.relationship.scope && m.payment == c.subject.transaction.id && !m.id.isEmpty),
  fact noAcceptanceSource "Die konkreten Elemente des Verfahrens sind den Kategorien des § 1 Abs. 24 ZAG rechtlich zugeordnet"
    m.factorsJuristicallyAssignedToThisSpecificAuthentication,
  .check "Mindestens zwei verschiedene Kategorien sind herangezogen" (m.factors.eraseDups.length ≥ 2),
  fact noAcceptanceSource "Die konkret herangezogenen Elemente sind unabhängig" m.elementsIndependent,
  fact noAcceptanceSource "Ausgestaltung schützt die Vertraulichkeit der Authentifizierungsdaten" m.confidentialityProtected]

inductive AcceptingRole where
  | payee | providerOfPayee (isExactlyTheProviderInThisTransaction : Evidence)
  deriving Repr

structure NoAcceptance where
  scope : Reference
  payment : String
  role : AcceptingRole
  whereFailed : String
  recorded : DatedEvent
  method : Method
  actuallyDidNotAcceptThisStrongAuthentication : Evidence := .unknown
  beforePaymentAtSameMark : Evidence := .unknown
  deriving Repr

def NoAcceptance.exception (a : NoAcceptance) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  .check "Nichtakzeptanz betrifft genau den konkret ausgeführten Zahlungsvorgang und dessen betroffenen Empfänger"
    (a.scope == c.relationship.scope && a.payment == c.subject.transaction.id && !a.whereFailed.isEmpty),
  (match a.role with
  | .payee => .check "Nichtakzeptierender ist der konkret zugeordnete Zahlungsempfänger" (a.whereFailed == c.subject.transaction.payee)
  | .providerOfPayee proven => fact noAcceptanceSource "Anbieter ist dem Empfänger genau dieses Zahlungsvorgangs als Zahlungsdienstleister zugeordnet" proven),
  a.recorded.observed c.relationship.contract.asOf "Nichtakzeptanz der starken Kundenauthentifizierung ist tatsächlich belegt" noAcceptanceSource,
  chronology noAcceptanceSource [a.recorded.event,c.executed.event],
  ordered a.recorded.event c.executed.event a.beforePaymentAtSameMark
    "Die einschlägige Nichtakzeptanz betraf bereits die Ausführung dieses Zahlungsvorgangs" noAcceptanceSource,
  a.method.strong c,
  fact noAcceptanceSource "Genau dieses starke Verfahren wurde für die konkrete Zahlung vom bezeichneten Adressaten nicht akzeptiert"
    a.actuallyDidNotAcceptThisStrongAuthentication]

structure DemandReview where
  scope : Reference
  payment : String
  provider : String
  noStrongProcedureWasRequiredForThisPayment : Evidence := .unknown
  deriving Repr

def DemandReview.exception (d : DemandReview) (c : PaymentUnauthorizedRefund.Case) : Guard :=
  if d.scope != c.relationship.scope || d.payment != c.subject.transaction.id ||
      d.provider != c.relationship.scope.serviceProvider then
    gap noRequiredSource "Nichtverlangen muss den tatsächlichen Zahlerdienstleister und genau diese Zahlung betreffen"
  else fact noRequiredSource "Zahlerdienstleister verlangte für diesen Zahlungsvorgang tatsächlich keine starke Kundenauthentifizierung"
    d.noStrongProcedureWasRequiredForThisPayment

structure ReportProtection where
  notice : LossNotice
  relatedIncident : Incident
  afterNoticeAtSameMark : Evidence := .unknown
  incidentPrecedesNoticeAtSameMark : Evidence := .unknown
  deriving Repr

def ReportProtection.covers (r : ReportProtection) (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  .check "Die konkrete Instrumentenanzeige betrifft den Zahlungsdienstnutzer und dasselbe für den Schaden verwendete Instrument"
    (r.notice.instrument == i.instrument.ref && r.relatedIncident.instrument == i.instrument.ref &&
      r.relatedIncident.id == i.incident),
  r.notice.received r.relatedIncident i.instrument c.relationship,
  i.identified c postReportSource,
  r.relatedIncident.event.checked "Tatsächlicher Verlust- oder Missbrauchsvorfall, auf den sich die Anzeige bezieht" [postReportSource] fun reported =>
    let consistent := chronology postReportSource [r.notice.reached,i.incidentOccurred,reported,i.used,c.executed.event]
    if !consistent.established then consistent
    else if i.incidentOccurred.established == .yes && reported.established == .yes &&
        i.incidentOccurred.atTime != reported.atTime then
      fact postReportSource "Die beiden Akten verorten denselben nachgewiesenen Vorfall zu unterschiedlichen Zeiten" .disputed
    else .all [
      reported.observed c.relationship.contract.asOf "Bezeichnetes Vorfallereignis, das tatsächlich gemeldet wurde" [postReportSource],
      i.incidentOccurred.observed c.relationship.contract.asOf "Der späteren konkreten Nutzung zugeordneter Vorfall" [postReportSource],
      ordered reported r.notice.reached r.incidentPrecedesNoticeAtSameMark
        "Tatsächlich gemeldeter Vorfall lag beim Erreichen des zuständigen Meldeempfängers schon vor" postReportSource,
      ordered r.notice.reached i.used r.afterNoticeAtSameMark
        "Die einschlägige Nutzung des Zahlungsinstruments liegt nach dem tatsächlichen Zugang der Anzeige" postReportSource]]

structure ProviderMeansReview where
  instrument : InstrumentReference
  issuance : PaymentInstrumentIssuerDuties.Issuance
  available : PaymentInstrumentIssuerDuties.Channels
  meansRule : PaymentInstrumentIssuerDuties.RuleReview
  deficientMeansCauseAppliesToPreciselyThisLoss : Evidence := .unknown
  deriving Repr

def ProviderMeansReview.covers (p : ProviderMeansReview) (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  .check "Pflicht zur Bereitstellung geeigneter Mittel betrifft das konkret verwendete Instrument und den für diese Nutzung einschlägigen Zeitpunkt"
    (p.instrument == i.instrument.ref && p.available.assessed.atTime ≤ i.used.atTime),
  p.available.owed p.issuance i.instrument c.relationship p.meansRule,
  chronology channelsSource [i.used,c.executed.event,p.available.assessed],
  fact channelsSource "Die konkret fehlende Erreichbarkeit betrifft den für diesen Schaden maßgeblichen Pflichtzeitraum"
    p.deficientMeansCauseAppliesToPreciselyThisLoss,
  .deny (.all [p.available.reportingOffered p.issuance i.instrument c.relationship p.meansRule,
    p.available.releaseRequestOffered p.issuance i.instrument c.relationship p.meansRule])]

structure Assessment where
  rules : Rules
  misuse : Datum (Option InstrumentUse)
  detectable : Datum (Option Detectability)
  providerLoss : Datum (Option ProviderLossCause)
  fraud : FraudAssessment
  breached : Datum (Option Breach)
  didNotRequire : DemandReview
  failureToAccept : Datum (Option NoAcceptance)
  report : Datum (Option ReportProtection)
  missingMeans : Datum (Option ProviderMeansReview)
  deriving Repr

def Assessment.underlyingLimited (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage)
    (next : InstrumentUse → Guard) : Guard := .all [
  loss.linked c limitSource,a.rules.applies c .payerOrdinaryLiability limitSource,
  a.misuse.checked "Konkret vorsorgerelevante Nutzung eines Zahlungsinstruments" [limitSource] fun
    | none => .bottom
    | some used => .all [used.qualifies c,next used]]

def Assessment.limitedException (a : Assessment) (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case) : Guard := .all [
  a.rules.applies c .payerOrdinaryExceptions unavoidableSource,
  .any [
    a.detectable.checked "Unbemerkbarkeit vor dem konkret betrachteten Zahlungsvorgang" [unavoidableSource] fun
      | none => .bottom | some detected => detected.exception i,
    a.providerLoss.checked "Verursachung des Verlusts durch eine gesetzlich bezeichnete Person oder Stelle" [providerCauseSource] fun
      | none => .bottom | some cause => cause.exception i]]

def Assessment.rawFull (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage) : Guard := .all [
  loss.linked c fullSource,a.rules.applies c .payerHeightenedLiability fullSource,
  .any [a.fraud.fraud c loss fraudSource,
    a.breached.checked "Spezifischer kausaler vorsätzlicher oder grob fahrlässiger Pflichtverstoß" [culpableSource] fun
      | none => .bottom | some act => act.supportsFullLiability c loss]]

def Assessment.authenticationException (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage) : Guard := .all [
  loss.linked c noRequiredSource,
  a.rules.applies c .payerStrongAuthentication noRequiredSource,
  .deny (a.fraud.fraud c loss authFraudSource),
  .any [a.didNotRequire.exception c,
    a.failureToAccept.checked "Nichtakzeptanz starker Kundenauthentifizierung durch Empfänger oder seinen Anbieter" [noAcceptanceSource] fun
      | none => .bottom | some failure => failure.exception c]]

def Assessment.protectionAfterReport (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage) : Guard := .all [
  loss.linked c postReportSource,
  a.rules.applies c .payerProtectionAfterReport postReportSource,
  .deny (a.fraud.fraud c loss reportFraudSource),
  a.report.checked "Tatsächlich in Bezug auf den konkreten Instrumentenmissbrauch erfolgte Anzeige" [postReportSource] fun
    | none => .bottom
    | some notice => a.misuse.checked "Nach oder vor Zugang der Anzeige erfolgte Instrumentennutzung" [postReportSource] fun
      | none => .bottom | some instrument => notice.covers instrument c]

def Assessment.protectionMissingMeans (a : Assessment) (i : InstrumentUse) (c : PaymentUnauthorizedRefund.Case)
    (loss : Damage) : Guard := .all [
  loss.linked c channelsSource,
  a.rules.applies c .payerProtectionAfterReport channelsSource,
  .deny (a.fraud.fraud c loss reportFraudSource),
  a.missingMeans.checked "Fehlen der rechtlich erforderlichen Mittel für das verwendete Zahlungsinstrument" [channelsSource] fun
    | none => .bottom | some reviewed => reviewed.covers i c]

def Assessment.withLimitedAmount (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage)
    (next : Nat → Guard) : Guard :=
  a.underlyingLimited c loss fun i => .all [
    .deny (a.rawFull c loss),.deny (a.limitedException i c),
    .deny (a.authenticationException c loss),.deny (a.protectionAfterReport c loss),.deny (a.protectionMissingMeans i c loss),
    loss.euroCents.checked "Nachgewiesener tatsächlicher Schaden in Eurocent" [limitSource] fun cents =>
      .all [.check "Positiver Schadensbetrag ist belegt" (cents > 0),next (min 5000 cents)]]

def Assessment.withFullAmount (a : Assessment) (c : PaymentUnauthorizedRefund.Case) (loss : Damage)
    (next : Nat → Guard) : Guard := .all [
  a.rawFull c loss,.deny (a.authenticationException c loss),.deny (a.protectionAfterReport c loss),
  loss.euroCents.checked "Nachgewiesener Gesamtschaden des genau bezeichneten Zahlungsvorgangs in Eurocent" [fullSource] fun cents =>
    .all [.check "Positiver Gesamtschaden ist belegt" (cents > 0),next cents]]

structure Recourse where
  scope : Reference
  payment : String
  claimant : String
  allegedDebtor : String
  damage : String
  amountCausedByNonAcceptanceEuroCents : Datum Nat
  failureCausedThisRemainingDamage : Evidence := .unknown
  sameAmountBasisAndDamagePosition : Evidence := .unknown
  deriving Repr

def Recourse.withAmount (r : Recourse) (c : PaymentUnauthorizedRefund.Case) (a : Assessment) (loss : Damage)
    (next : Nat → Guard) : Guard := .all [
  a.rules.applies c .strongAuthenticationRecourse recourseSource,loss.linked c recourseSource,
  .check "Regress betrifft genau den Zahlerdienstleister und dieselbe Schadensposition"
    (r.scope == c.relationship.scope && r.payment == c.subject.transaction.id &&
      r.claimant == c.relationship.scope.serviceProvider && r.damage == loss.id),
  a.failureToAccept.checked "Genau zugeordneter Zahlungsempfänger oder sein Dienstleister akzeptierte starke Kundenauthentifizierung nicht"
      [recourseSource] fun
    | none => .bottom
    | some failure => .all [failure.exception c,
      chronology recourseSource [failure.recorded.event,c.executed.event,loss.incurred.event],
      .check "In Anspruch genommen wird tatsächlich die nichtakzeptierende Person oder Stelle"
        (r.allegedDebtor == failure.whereFailed),
      fact recourseSource "Gerade diese Nichtakzeptanz hat beim Anspruchsteller den geltend gemachten noch verbleibenden Schaden verursacht"
        r.failureCausedThisRemainingDamage,
      let comparable := fact recourseSource "Ursache und geltend gemachter Anteil sind in derselben Schadensposition und Euroeinheit verglichen"
        r.sameAmountBasisAndDamagePosition
      if !comparable.established then comparable
      else .all [comparable,loss.euroCents.checked "Schadensgesamtsumme des bezeichneten Vorgangs" [recourseSource] fun total =>
        r.amountCausedByNonAcceptanceEuroCents.checked "Durch die Nichtakzeptanz kausal verursachter noch verbleibender Schaden" [recourseSource] fun due =>
          .all [.check "Der konkret geltend gemachte Anteil ist positiv und überschreitet diesen vorhandenen Schaden nicht"
            (due > 0 && due ≤ total),next due]]]]

end GermanLegalLean.BGB.PaymentPayerLiability
