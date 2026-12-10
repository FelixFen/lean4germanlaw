import GermanLegalLean.Statutes.BGB.PaymentUnauthorizedRefund
import GermanLegalLean.Statutes.BGB.PaymentInstrumentForTransaction

namespace GermanLegalLean.BGB.PaymentAuthorizationProof

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentInstrument (Instrument)
open SmallValuePaymentInstruments (SmallInstrument Deviation)
open Obligations (Datum)

abbrev burdenSource := "bgb.675w.1.provider-proves-authentication-and-reliable-execution-records"
abbrev authenticationSource := "bgb.675w.2.procedure-verifies-instrument-use-and-personalized-features"
abbrev limitedInferenceSource := "bgb.675w.3.instrument-recordings-alone-have-limited-proof-weight"
abbrev authorizationSource := "bgb.675w.3.1.record-alone-does-not-necessarily-prove-payer-authorization"
abbrev fraudSource := "bgb.675w.3.2.record-alone-does-not-necessarily-prove-fraud"
abbrev breachSource := "bgb.675w.3.3.record-alone-does-not-necessarily-prove-statutory-duty-breach"
abbrev useTermsSource := "bgb.675w.3.4.record-alone-does-not-necessarily-prove-culpable-instrument-terms-breach"
abbrev evidenceSource := "bgb.675w.4.provider-submits-supporting-evidence-for-fraud-intent-or-gross-negligence"

structure Dossier where
  payment : PaymentUnauthorizedRefund.Case
  disputedProvider : String
  claimant : String
  authorizationDisputedBetweenTheseParticipants : Evidence := .unknown
  deriving Repr

inductive BurdenRule where
  | statutory (appliesForThisDispute : Evidence)
  | smallInstrument (instrument : SmallInstrument) (departure : Deviation)
  | unknown | disputed
  deriving Repr

def BurdenRule.applies (r : BurdenRule) (a : Dossier) : Guard :=
  match r with
  | .statutory confirmed => fact burdenSource "Die gesetzliche Nachweislast gilt für diesen Beteiligtenstreit" confirmed
  | .smallInstrument instrument departure =>
    let c := a.payment
    if departure.caseId != c.subject.transaction.id || departure.affected.name != c.executed.event.name ||
        departure.affected.atTime != c.executed.event.atTime then
      gap burdenSource "Kleinbetragsabrede muss der konkret ausgeführten und streitigen Zahlung zugeordnet sein"
    else .deny (departure.permitted instrument c.relationship .burdenOfAuthorization)
  | .unknown => gap burdenSource "Anwendung der gesetzlichen Nachweislast in diesem konkreten Zahlungsdienstverhältnis"
  | .disputed => fact burdenSource "Anwendung der gesetzlichen Nachweislast ist streitig" .disputed

def Dossier.bound (a : Dossier) (source : String) : Guard := .all [
  a.payment.completed source,
  .check "Nachweisfrage betrifft genau den Zahlungsdienstnutzer und seinen verantwortlichen Zahlungsdienstleister"
    (a.disputedProvider == a.payment.relationship.scope.serviceProvider && a.claimant == a.payment.subject.transaction.payer)]

def Dossier.dispute (a : Dossier) : Guard := .all [
  a.bound burdenSource,
  fact burdenSource "Die Autorisierung des tatsächlich ausgeführten Zahlungsvorgangs wird zwischen genau diesen Beteiligten bestritten"
    a.authorizationDisputedBetweenTheseParticipants]

def Dossier.providerHasBurden (a : Dossier) (r : BurdenRule) : Guard := .all [a.dispute,r.applies a]

inductive TechnicalRole where
  | payerProvider | paymentInitiationProvider
  deriving BEq, Repr

structure ContextReference where
  scope : Reference
  transaction : String
  order : String
  deriving Repr

def ContextReference.bound (r : ContextReference) (a : Dossier) (source : String) : Guard :=
  if r.scope == a.payment.relationship.scope && r.transaction == a.payment.subject.transaction.id &&
      r.order == a.payment.subject.order.id then .top
  else gap source "Beleg gehört zu genau dieser Zahlung, Vertragsbeziehung und Auftragsakte"

def TechnicalRole.actor (role : TechnicalRole) (name : String) (a : Dossier) (source : String) : Guard :=
  match role with
  | .payerProvider => .check "Technischer Beleg stammt aus der eigenen Sphäre des konkret verantwortlichen Dienstleisters"
      (name == a.disputedProvider && !name.isEmpty)
  | .paymentInitiationProvider =>
    match a.payment.subject.order.route with
    | .throughInitiation provider qualified => .all [
      .check "Geprüfte technische Information stammt vom konkret beteiligten Zahlungsauslösedienstleister"
        (name == provider && !name.isEmpty && provider != a.disputedProvider),
      fact source "Geprüfter Anbieter ist der rechtlich zutreffende Auslösedienst dieses Vorgangs" qualified]
    | .unknown => gap source "Konkreter Auslösungsweg und verantwortliche Stelle für diese technische Aufzeichnung"
    | .disputed => fact source "Auslösungsweg dieses streitigen Zahlungsvorgangs ist streitig" .disputed
    | _ => .bottom

structure InstrumentCheck where
  subject : ContextReference
  producer : String
  role : TechnicalRole
  method : String
  instrument : Instrument
  recorded : DatedEvent
  useOfThisExactInstrumentChecked : Evidence := .unknown
  personalizedSecurityFeaturesVerifiedAsApplicable : Evidence := .unknown
  checkActuallyPertainsToThisExecution : Evidence := .unknown
  specificInstrumentAgreedAtSharedMark : Evidence := .unknown
  deriving Repr

def InstrumentCheck.authenticated (c : InstrumentCheck) (a : Dossier) : Guard := .all [
  c.subject.bound a authenticationSource,c.role.actor c.producer a authenticationSource,
  .check "Verfahren für die Prüfung konkreter Instrumentennutzung und personalisierter Sicherheitsmerkmale ist bezeichnet"
    !c.method.isEmpty,
  c.recorded.observed a.payment.relationship.contract.asOf "Prüfung der Nutzung des konkreten Zahlungsinstruments ist tatsächlich erfolgt"
    authenticationSource,
  PaymentInstrumentForTransaction.appliesByTime c.instrument a.payment.relationship a.payment.subject.transaction.id
    c.recorded.event c.specificInstrumentAgreedAtSharedMark authenticationSource,
  chronology authenticationSource [a.payment.relationship.contract.concluded,a.payment.subject.order.issued,a.payment.executed.event,c.recorded.event],
  fact authenticationSource "Verfahren prüft die Nutzung genau dieses Instruments für die konkret ausgeführte Zahlung"
    c.useOfThisExactInstrumentChecked,
  fact authenticationSource "Die verwendeten personalisierten Sicherheitsmerkmale wurden in der rechtlich erforderlichen Weise tatsächlich geprüft"
    c.personalizedSecurityFeaturesVerifiedAsApplicable,
  fact authenticationSource "Zeitliche und sachliche Verknüpfung der tatsächlichen Prüfung mit der konkreten Ausführung ist nachgewiesen"
    c.checkActuallyPertainsToThisExecution]

inductive AuthenticationProof where
  | checkedInstrument (checked : InstrumentCheck)
  | otherReviewed (subject : ContextReference) (provider : String) (method : String)
      (recorded : DatedEvent) (legallyQualifiesForThisTransaction : Evidence)
  | unknown | disputed
  deriving Repr

def AuthenticationProof.proves (r : AuthenticationProof) (a : Dossier) : Guard :=
  match r with
  | .checkedInstrument verified => verified.authenticated a
  | .otherReviewed subject provider method used qualified => .all [
    subject.bound a authenticationSource,TechnicalRole.payerProvider.actor provider a authenticationSource,
    .check "Die bei diesem anderen Zahlungsauslösungsweg eingesetzte Authentifizierungsmethode ist bezeichnet" !method.isEmpty,
    used.observed a.payment.relationship.contract.asOf "Konkret angewandtes alternatives Authentifizierungsverfahren ist belegt" authenticationSource,
    fact authenticationSource "Gesondert beurteiltes Verfahren ist für genau diese Zahlung rechtlich eine einschlägige Authentifizierung"
      qualified]
  | .unknown => gap authenticationSource "Tatsächlich für diese Ausführung durchgeführte gesetzlich relevante Authentifizierung"
  | .disputed => fact authenticationSource "Durchführung der konkret einschlägigen Authentifizierung ist streitig" .disputed

structure ExecutionRecords where
  subject : ContextReference
  producer : String
  role : TechnicalRole
  recording : DatedEvent
  booking : Datum (Option DatedEvent)
  properlyRecorded : Evidence := .unknown
  properlyBooked : Evidence := .unknown
  notAffectedByTechnicalDisruption : Evidence := .unknown
  recordingAndBookingLegallyAssignedToThisExecution : Evidence := .unknown
  deriving Repr

def ExecutionRecords.exactRecords (l : ExecutionRecords) (a : Dossier) (requiresBooking : Bool)
    (source : String) : Guard := .all [
  l.subject.bound a source,l.role.actor l.producer a source,
  l.recording.observed a.payment.relationship.contract.asOf "Ordnungsgemäße technische Aufzeichnung des Zahlungsvorgangs wurde vorgelegt" source,
  chronology source [a.payment.subject.order.issued,a.payment.executed.event,l.recording.event],
  fact source "Konkrete Aufzeichnungen geben die technische Ausführung ordnungsgemäß wieder" l.properlyRecorded,
  fact source "Die bezeichnete Ausführung wurde in dem geprüften Bereich durch keine rechtlich erhebliche technische Störung beeinträchtigt"
    l.notAffectedByTechnicalDisruption,
  fact source "Ausführung, Aufzeichnungen und gegebenenfalls Buchung betreffen genau denselben Vorgang und Verantwortungsbereich"
    l.recordingAndBookingLegallyAssignedToThisExecution,
  if !requiresBooking then .top else l.booking.checked "Tatsächlicher Beleg ordnungsgemäßer Verbuchung" [source] fun
    | none => .bottom
    | some booked => .all [
      booked.observed a.payment.relationship.contract.asOf "Der konkrete Zahlungsvorgang ist nachweislich verbucht" source,
      chronology source [a.payment.subject.order.issued,a.payment.executed.event,l.recording.event,booked.event],
      fact source "Ordnungsgemäße Verbuchung betrifft diesen tatsächlichen Zahlungsvorgang" l.properlyBooked]]

structure TechnicalProof where
  authentication : AuthenticationProof
  bank : ExecutionRecords
  initiationProof : Datum (Option ExecutionRecords)
  deriving Repr

def TechnicalProof.recordsFromInitiator (t : TechnicalProof) (a : Dossier) : Guard :=
  match a.payment.subject.order.route with
  | .throughInitiation name recognized => .all [
    fact burdenSource "Der konkrete Vorgang wurde über einen belegten Zahlungsauslösedienst abgewickelt" recognized,
    t.initiationProof.checked "Erforderliche Aufzeichnungen aus dem Verantwortungsbereich dieses Auslösedienstleisters" [burdenSource] fun
      | none => .bottom
      | some l => .all [
        .check "Aufzeichnung stammt vom tatsächlich beteiligten Auslösedienst und betrifft dessen eigenen Aufgabenteil"
          (l.role == .paymentInitiationProvider && l.producer == name),
        l.exactRecords a false burdenSource]]
  | .direct _ | .throughPayee _ => .top
  | .other => gap burdenSource "Für die technischen Nachweise ist ein sonstiger tatsächlicher Auslösungsweg zuzuordnen"
  | .unknown => gap burdenSource "Ob ein eigener Nachweis zum beteiligten Auslösedienst erforderlich ist"
  | .disputed => fact burdenSource "Zuordnung der technischen Nachweise nach Auslösungsweg ist streitig" .disputed

private def ExecutionRecords.allEvents (l : ExecutionRecords) : List PerformanceBreach.Occurrence :=
  l.recording.event :: (l.booking.value?.join).toList.map (·.event)

def TechnicalProof.events (t : TechnicalProof) (a : Dossier) : List PerformanceBreach.Occurrence :=
  let relevant (subject : ContextReference) (role : TechnicalRole) (provider : String) :=
    (subject.bound a burdenSource).established && (role.actor provider a burdenSource).established
  let authentication := match t.authentication with
    | .checkedInstrument checked =>
      if relevant checked.subject checked.role checked.producer then [checked.recorded.event] else []
    | .otherReviewed subject provider _ fromRecord _ =>
      if relevant subject .payerProvider provider then [fromRecord.event] else []
    | _ => []
  let bank := if t.bank.role == .payerProvider && relevant t.bank.subject t.bank.role t.bank.producer then t.bank.allEvents else []
  let initiation := match t.initiationProof.value?.join with
    | some found =>
      if found.role == .paymentInitiationProvider && relevant found.subject found.role found.producer then found.allEvents else []
    | none => []
  authentication ++ bank ++ initiation

def TechnicalProof.provesFacts (t : TechnicalProof) (a : Dossier) : Guard := .all [
  chronology burdenSource ([a.payment.executed.event,a.payment.subject.order.issued] ++ t.events a),t.authentication.proves a,
  .check "Aufzeichnungs- und Buchungsnachweis stammen von dem für diesen Beteiligtenstreit verantwortlichen Dienstleister"
    (t.bank.role == .payerProvider),
  t.bank.exactRecords a true burdenSource,t.recordsFromInitiator a]

def TechnicalProof.satisfiesMinimum (t : TechnicalProof) (a : Dossier) (rules : BurdenRule) : Guard := .all [
  a.providerHasBurden rules,t.provesFacts a]

inductive Topic where
  | authorization | fraud | statutoryDuty | intentionalTermsBreach | grossTermsBreach
  | willfulFault | grossFault
  deriving BEq, Repr

def Topic.source (t : Topic) : String :=
  match t with
  | .authorization => authorizationSource
  | .fraud => fraudSource
  | .statutoryDuty => breachSource
  | .intentionalTermsBreach | .grossTermsBreach => useTermsSource
  | .willfulFault | .grossFault => evidenceSource

def Topic.supportingEvidenceRequired (t : Topic) : Bool :=
  match t with | .authorization | .statutoryDuty => false | _ => true

structure InstrumentRecord where
  authenticated : InstrumentCheck
  actuallyTriggeredThroughThatInstrument : Evidence := .unknown
  storedUseRecordCoversThisExecution : Evidence := .unknown
  deriving Repr

def InstrumentRecord.recordAloneHasLimitedMeaning (r : InstrumentRecord) (a : Dossier) (t : Topic) : Guard := .all [
  a.bound limitedInferenceSource,r.authenticated.authenticated a,
  fact limitedInferenceSource "Tatsächliche Auslösung über genau das in der Aufzeichnung erfasste Zahlungsinstrument"
    r.actuallyTriggeredThroughThatInstrument,
  fact t.source "Beweisfrage bezieht sich auf die technische Aufzeichnung der konkreten Instrumentennutzung"
    r.storedUseRecordCoversThisExecution,
  (match t with
    | .willfulFault | .grossFault => .bottom
    | _ => .top)]

structure SupportingItem where
  subject : ContextReference
  issuer : String
  whoSubmitted : String
  id : String
  submitted : DatedEvent
  relevantTo : Topic
  specificallySupportsTheContestedSubstantiveMatter : Evidence := .unknown
  evidentiaryContentGoesBeyondTechnicalRecord : Evidence := .unknown
  caseAlreadyExistsAtSharedMark : Evidence := .unknown
  deriving Repr

def SupportingItem.submittedFor (item : SupportingItem) (a : Dossier) (topic : Topic)
    (technicalItems : List String) : Guard := .all [
  item.subject.bound a evidenceSource,
  .check "Unterstützender Beleg wurde vom nachweispflichtigen Anbieter für genau die Streitfrage vorgelegt"
    (item.whoSubmitted == a.disputedProvider && !item.issuer.isEmpty && item.relevantTo == topic &&
      !item.id.isEmpty && !technicalItems.contains item.id),
  item.submitted.observed a.payment.relationship.contract.asOf "Tatsächliche Vorlage eines zusätzlichen Beweismittels" evidenceSource,
  chronology evidenceSource [a.payment.executed.event,item.submitted.event],
  ordered a.payment.executed.event item.submitted.event item.caseAlreadyExistsAtSharedMark
    "Die Vorlage bezieht sich auf einen zum Zeitpunkt ihrer Vorlage bereits ausgeführten Vorgang" evidenceSource,
  fact evidenceSource "Dieser Beleg unterstützt den Nachweis für die konkret umstrittene materielle Tatsache"
    item.specificallySupportsTheContestedSubstantiveMatter,
  fact evidenceSource "Beweismittel enthält eine zusätzliche sachliche Information über das bloße technische Protokoll hinaus"
    item.evidentiaryContentGoesBeyondTechnicalRecord]

structure TopicReview where
  topic : Topic
  technicalIdentifiers : List String
  supporting : List SupportingItem
  completenessOfSupportingFileEstablished : Evidence := .unknown
  substantiveFindingAfterIndividualEvidenceAssessment : Evidence := .unknown
  topicIsActuallyRaisedAsSubstantiveProofQuestion : Evidence := .unknown
  deriving Repr

def TopicReview.supportingRequired (q : TopicReview) (a : Dossier) (rules : BurdenRule) : Guard := .all [
  a.bound evidenceSource,rules.applies a,
  fact evidenceSource "Die konkrete materielle Aussage muss für diese Zahlung rechtlich nachgewiesen werden"
    q.topicIsActuallyRaisedAsSubstantiveProofQuestion,
  .check "Zur streitigen Beweisfrage ist eine Aussage über Betrug, Vorsatz oder grobe Fahrlässigkeit zu belegen"
    q.topic.supportingEvidenceRequired]

def TopicReview.supportingSubmitted (q : TopicReview) (a : Dossier) (rules : BurdenRule) : Guard := .all [
  q.supportingRequired a rules,
  .any ((q.supporting.map fun item => item.submittedFor a q.topic q.technicalIdentifiers) ++ [
    .deny (fact evidenceSource "Akte enthält alle tatsächlich vom verpflichteten Anbieter für diese Frage vorgelegten weiteren Beweismittel"
      q.completenessOfSupportingFileEstablished)])]

/-- Die Beurteilung der einzelnen materiellen Aussage bleibt Sache der
    konkret festgestellten Beweislage. Das technische Minimum überträgt
    sich nicht als automatische Vermutung auf Autorisierung oder Verschulden. -/
def TopicReview.matterEstablished (q : TopicReview) (a : Dossier) (rules : BurdenRule)
    (t : TechnicalProof) : Guard :=
  let technical := t.events a
  let usedAsSupport := q.supporting.filter (fun item =>
    (item.subject.bound a evidenceSource).established && item.whoSubmitted == a.disputedProvider && item.relevantTo == q.topic)
  let consistent := chronology evidenceSource (a.payment.executed.event :: technical ++ usedAsSupport.map (·.submitted.event))
  if !consistent.established then consistent
  else .all [
    a.bound q.topic.source,rules.applies a,t.provesFacts a,
    fact q.topic.source "Die konkrete materielle Beweisfrage stellt sich für diesen Zahlungsvorgang"
      q.topicIsActuallyRaisedAsSubstantiveProofQuestion,
    (if q.topic.supportingEvidenceRequired then
      ({q with technicalIdentifiers := q.technicalIdentifiers ++ technical.map (·.name)} : TopicReview).supportingSubmitted a rules
     else .top),
    fact q.topic.source "Die konkret geprüfte materielle Tatsache ist nach individueller Würdigung der Beweismittel festgestellt"
      q.substantiveFindingAfterIndividualEvidenceAssessment]

end GermanLegalLean.BGB.PaymentAuthorizationProof
