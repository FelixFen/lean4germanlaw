import GermanLegalLean.Statutes.BGB.PaymentUserInstrumentDuties

namespace GermanLegalLean.BGB.PaymentInstrumentIssuerDuties

open PaidBusinessManagement (fact gap chronology)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentUserInstrumentDuties (Incident LossNotice)
open SmallValuePaymentInstruments (Deviation SmallInstrument Position)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev accessSource := "bgb.675m.1.1.1.personalised-security-features-accessible-only-to-authorized-user"
abbrev unsolicitedSource := "bgb.675m.1.1.2.no-unsolicited-sending-unless-replacement-of-existing-instrument"
abbrev channelSource := "bgb.675m.1.1.3.always-provide-means-for-reporting-and-requesting-unblocking"
abbrev freeSource := "bgb.675m.1.1.4.loss-notification-must-be-free"
abbrev preventionSource := "bgb.675m.1.1.5.prevent-all-use-as-soon-as-notice-made"
abbrev receiptProofSource := "bgb.675m.1.2.means-to-prove-notice-on-request-for-at-least-eighteen-months"
abbrev deliveryRiskSource := "bgb.675m.2.1.provider-bears-dispatch-risk-for-instruments-and-security-features"

structure Issuance where
  instrument : InstrumentReference
  issuer : String
  issued : Occurrence
  issuerIssuedThisSpecificInstrument : Evidence := .unknown
  afterFrameworkAtSharedMark : Evidence := .unknown
  deriving Repr

def Issuance.bound (a : Issuance) (i : Instrument) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  i.agreedUnder c source,
  .check "Geprüfter Anbieter ist genau der Ausgeber dieses Instruments im konkret bezeichneten Zahlungsdienstverhältnis"
    (a.instrument == i.ref && a.issuer == c.scope.serviceProvider && !a.issued.name.isEmpty),
  a.issued.observed c.contract.asOf "Anbieter hat das bezeichnete Instrument tatsächlich ausgegeben" [source],
  chronology source [c.contract.concluded,i.agreement,a.issued],
  ordered c.contract.concluded a.issued a.afterFrameworkAtSharedMark
    "Instrument ist in dem bereits maßgeblichen Zahlungsdienstverhältnis ausgegeben" source,
  fact source "Anbieter hat genau dieses Instrument für den konkret zugeordneten Nutzer ausgegeben"
    a.issuerIssuedThisSpecificInstrument]

structure SecurityAccess where
  instrument : InstrumentReference
  securityFeature : String
  safeguards : Evidence := .unknown
  onlyAvailableToAuthorizedPerson : Evidence := .unknown
  deriving Repr

def SecurityAccess.duty (s : SecurityAccess) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.bound i c accessSource,
  .check "Schutzpflicht umfasst die konkret bezeichneten personalisierten Merkmale dieses Instruments"
    (s.instrument == i.ref && !s.securityFeature.isEmpty)]

def SecurityAccess.satisfied (s : SecurityAccess) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  s.duty a i c,
  fact accessSource "Der Ausgeber sichert das konkrete personalisierte Sicherheitsmerkmal tatsächlich"
    s.safeguards,
  fact accessSource "Zugang zum bezeichneten Merkmal bleibt auf die zur Nutzung berechtigte Person beschränkt"
    s.onlyAvailableToAuthorizedPerson]

structure PriorIssue where
  replaced : InstrumentReference
  issued : Occurrence
  alreadyIssuedToThisSameUser : Evidence := .unknown
  legallyNeedsReplacement : Evidence := .unknown
  priorIssueAtSameMark : Evidence := .unknown
  deriving Repr

inductive DispatchItem where
  | instrument | securityFeatures | other | unknown | disputed
  deriving BEq, Repr

structure Dispatch where
  instrument : InstrumentReference
  sender : String
  expectedRecipient : String
  item : DispatchItem
  sent : Occurrence
  legallyAttributedToThisProviderAndUser : Evidence := .unknown
  atUsersRequest : Evidence := .unknown
  knownReplacement : Datum (Option PriorIssue)
  deriving Repr

def Dispatch.sentToUser (d : Dispatch) (i : Instrument) (c : PaymentServiceAgreements.Context) (source : String) : Guard := .all [
  c.bound source,
  i.identifiedFor d.instrument source,
  .check "Versand ist dem Anbieter, bestimmten Zahlungsinstrument und seinem Nutzer zugeordnet"
    (d.instrument == i.ref && d.instrument.scope == c.scope && d.sender == c.scope.serviceProvider &&
      d.expectedRecipient == c.scope.user && !d.sent.name.isEmpty),
  d.sent.observed c.contract.asOf "Bestimmter Gegenstand wird tatsächlich an den Nutzer versandt" [source],
  chronology source [c.contract.concluded,d.sent],
  fact source "Versand des konkreten Gegenstands erfolgt rechtlich zugeordnet an den bezeichneten Nutzer"
    d.legallyAttributedToThisProviderAndUser]

def Dispatch.replacementException (d : Dispatch) (c : PaymentServiceAgreements.Context) : Guard :=
  d.knownReplacement.checked "Erforderlicher Ersatz eines bereits ausgegebenen Instruments" [unsolicitedSource] fun
    | none => fact unsolicitedSource "Versand ersetzt ein vorher ausgegebenes Instrument" .no
    | some old => .all [
      old.replaced.valid,
      .check "Das alte Instrument ist dasselbe Nutzungsverhältnis, aber ein anderer identifizierter Ausgabegegenstand"
        (old.replaced.scope == d.instrument.scope && old.replaced.tool != d.instrument.tool),
      old.issued.observed c.contract.asOf "Das zu ersetzende Instrument wurde zuvor ausgegeben" [unsolicitedSource],
      chronology unsolicitedSource [c.contract.concluded,old.issued,d.sent],
      ordered old.issued d.sent old.priorIssueAtSameMark
        "Alte Ausgabe geht dem konkreten Ersatzversand voraus" unsolicitedSource,
      fact unsolicitedSource "Das alte Instrument wurde schon diesem konkreten Nutzer überlassen" old.alreadyIssuedToThisSameUser,
      fact unsolicitedSource "Für genau dieses alte Instrument ist ein Ersatz rechtlich nötig" old.legallyNeedsReplacement]

def Dispatch.unsolicitedProhibited (d : Dispatch) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  d.sentToUser i c unsolicitedSource,
  .check "Versand betrifft ein Zahlungsinstrument als solches" (d.item == .instrument),
  .deny (fact unsolicitedSource "Nutzer hatte um Zusendung dieses bestimmten Instruments gebeten" d.atUsersRequest),
  .deny (d.replacementException c)]

def Dispatch.allocatedRisk (d : Dispatch) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  d.sentToUser i c deliveryRiskSource,
  fact deliveryRiskSource "Versandrisiko bezieht sich auf Zahlungsinstrument oder seine personalisierten Sicherheitsmerkmale"
    (match d.item with
    | .instrument | .securityFeatures => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed)]

inductive RuleReview where
  | reviewedNoEffectiveDeparture (confirmed : Evidence)
  | smallInstrument (instrument : SmallInstrument) (departure : Deviation)
  | unknown | disputed
  deriving Repr

def RuleReview.applies (r : RuleReview) (i : Instrument) (c : PaymentServiceAgreements.Context)
    (id : String) (event : Occurrence) (position : Position) (source : String) : Guard :=
  match r with
  | .reviewedNoEffectiveDeparture checked =>
    fact source "Gesetzliche Pflicht ist für den bezeichneten Vorgang als anwendbar festgestellt" checked
  | .smallInstrument terms departure =>
    if terms.instrument.ref != i.ref || departure.caseId != id || departure.affected.name != event.name ||
        departure.affected.atTime != event.atTime then
      gap source "Abbedingungsprüfung für genau dieses Instrument, diesen Vorgang und seine gesetzliche Pflicht"
    else .deny (departure.permitted terms c position)
  | .unknown => gap source "Mögliche wirksame Abbedingung für genau diese einzelne Pflicht"
  | .disputed => fact source "Anwendung der einzelnen gesetzlichen Pflicht ist streitig" .disputed

structure Channels where
  instrument : InstrumentReference
  assessed : Occurrence
  meansForReportingAvailableAllTheTime : Evidence := .unknown
  meansForRequestingReleaseAvailableAllTheTime : Evidence := .unknown
  legallySuitableForThisUsersAccess : Evidence := .unknown
  deriving Repr

def Channels.owed (ch : Channels) (a : Issuance) (i : Instrument) (c : PaymentServiceAgreements.Context)
    (rule : RuleReview) : Guard := .all [
  a.bound i c channelSource,
  .check "Betroffene Meldemöglichkeit gehört zu genau diesem Instrument" (ch.instrument == i.ref && !ch.assessed.name.isEmpty),
  ch.assessed.observed c.contract.asOf "Tatsächlicher Prüfzeitpunkt für die jederzeitigen Kanäle" [channelSource],
  rule.applies i c ch.assessed.name ch.assessed .providerReportingMeans channelSource]

def Channels.reportingOffered (ch : Channels) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  ch.owed a i c rule,
  fact channelSource "Der Nutzer kann die konkrete Art der Meldung jederzeit über dafür geeignete Mittel vornehmen"
    ch.meansForReportingAvailableAllTheTime,
  fact channelSource "Mittel sind für diesen Nutzer tatsächlich geeignet" ch.legallySuitableForThisUsersAccess]

def Channels.releaseRequestOffered (ch : Channels) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  ch.owed a i c rule,
  fact channelSource "Der Nutzer kann jederzeit über ein geeignetes Mittel die Aufhebung der Sperre verlangen"
    ch.meansForRequestingReleaseAvailableAllTheTime,
  fact channelSource "Mittel sind für diesen Nutzer tatsächlich geeignet" ch.legallySuitableForThisUsersAccess]

structure CostOfReporting where
  instrument : InstrumentReference
  assessed : Occurrence
  reportingCostCents : Datum Nat
  noOtherCostsToThisUser : Evidence := .unknown
  meansLegallyForLossOrMisuseNotice : Evidence := .unknown
  deriving Repr

def CostOfReporting.freeNoticeOwed (e : CostOfReporting) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.bound i c freeSource,
  .check "Entgeltprüfung betrifft die Meldemöglichkeit für genau dieses Instrument"
    (e.instrument == i.ref && !e.assessed.name.isEmpty),
  e.assessed.observed c.contract.asOf "Konkreter zugänglicher Meldekanal oder Entgeltmaßnahme ist tatsächlich festgestellt" [freeSource],
  fact freeSource "Der Weg ermöglicht oder betrifft rechtlich gerade eine Verlust- oder Missbrauchsanzeige"
    e.meansLegallyForLossOrMisuseNotice]

def CostOfReporting.complies (e : CostOfReporting) (a : Issuance) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  e.freeNoticeOwed a i c,
  e.reportingCostCents.checked "Tatsächlich erhobene oder wirksam vorgesehene Kosten dieser Anzeigemöglichkeit" [freeSource] fun cost =>
    .check "Konkrete gesetzliche Verlust- oder Missbrauchsanzeige ist kostenfrei" (cost == 0),
  fact freeSource "Auch weitere auf hierfür notwendige Schritte entfallende Kosten wurden dem Nutzer nicht auferlegt" e.noOtherCostsToThisUser]

structure UsagePrevention where
  instrument : InstrumentReference
  incident : String
  protectedSince : Occurrence
  allUsesPreventedInRequiredPeriod : Evidence := .unknown
  beginsBeforeOrAsNoticeReachesAtSharedMark : Evidence := .unknown
  deriving Repr

def UsagePrevention.owed (p : UsagePrevention) (n : LossNotice) (a : Incident) (s : Issuance)
    (i : Instrument) (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  s.bound i c preventionSource,
  n.received a i c,
  .check "Pflicht zur Unterbindung der Nutzung betrifft genau das gemeldete Instrument und diesen Vorfall"
    (p.instrument == i.ref && p.incident == a.id),
  rule.applies i c a.id n.reached .providerPreventFurtherUse preventionSource]

def UsagePrevention.fulfilled (p : UsagePrevention) (n : LossNotice) (a : Incident) (s : Issuance)
    (i : Instrument) (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  p.owed n a s i c rule,
  p.protectedSince.observed c.contract.asOf "Bezeichnete Schutzmaßnahme ist tatsächlich wirksam geworden" [preventionSource],
  chronology preventionSource [c.contract.concluded,s.issued,n.reached,p.protectedSince],
  ordered p.protectedSince n.reached p.beginsBeforeOrAsNoticeReachesAtSharedMark
    "Nutzung ist spätestens mit Zugang der konkreten Meldung unterbunden" preventionSource,
  fact preventionSource "Jede weitere einschlägige Nutzung wurde im konkret rechtlich betroffenen Zeitraum unterbunden"
    p.allUsesPreventedInRequiredPeriod]

structure ProofRequest where
  instrument : InstrumentReference
  incident : String
  requestedBy : String
  addressedTo : String
  reportTime : DatedEvent
  reached : DatedEvent
  followsReportAtSharedMark : Evidence := .unknown
  asksMeansOfProofForThisExactNotice : Evidence := .unknown
  deriving Repr

def ProofRequest.withinMinimumEighteenMonths (p : ProofRequest) : Guard :=
  p.reportTime.localTime.checked "Kalenderzeit der tatsächlich eingegangenen Anzeige" [receiptProofSource] fun report =>
    p.reached.localTime.checked "Kalenderzeit der zugehörigen Anfrage" [receiptProofSource] fun request =>
      match Deadlines.periodEnd report.day .event (.months 18) with
      | .error _ => gap receiptProofSource "Die nach der Anzeige mindestens 18 Monate laufende Kalenderfrist"
      | .ok period => .all [
        .fact s!"Achtzehn-Monats-Zeitraum endet mit Ablauf des {Deadlines.dateText period.lastDay}" .yes (receiptProofSource :: period.sources),
        .check "Anfrage liegt im bis zum Ablauf des letzten maßgeblichen Kalendertages geschützten Mindestzeitraum"
          (request.noLaterThan ⟨period.lastDay,⟨86399,by decide⟩⟩)]

def ProofRequest.owed (p : ProofRequest) (n : LossNotice) (a : Incident) (s : Issuance)
    (i : Instrument) (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  s.bound i c receiptProofSource,n.received a i c,
  .check "Anfrage wird vom selben Nutzer für dieselbe Anzeige an den zugeordneten Zahlungsdienstleister gestellt"
    (p.instrument == i.ref && p.incident == a.id && p.requestedBy == c.scope.user && p.addressedTo == s.issuer &&
      p.reportTime.event.name == n.reached.name),
  p.reportTime.observed c.contract.asOf "Tatsächlicher Zeitpunkt der bezeichneten Anzeige" receiptProofSource,
  p.reached.observed c.contract.asOf "Konkrete Anfrage gelangt zum Dienstleister" receiptProofSource,
  chronology receiptProofSource [c.contract.concluded,n.reached,p.reportTime.event,p.reached.event],
  ordered n.reached p.reached.event p.followsReportAtSharedMark
    "Anfrage betrifft eine tatsächlich schon eingegangene Anzeige" receiptProofSource,
  fact receiptProofSource "Nutzer fordert Nachweismittel für genau die betreffende Anzeige" p.asksMeansOfProofForThisExactNotice,
  p.withinMinimumEighteenMonths,
  rule.applies i c a.id p.reached.event .providerEvidenceOfReport receiptProofSource]

structure ProofProvision where
  instrument : InstrumentReference
  incident : String
  provided : Occurrence
  user : String
  exactProofMakesNoticeDemonstrable : Evidence := .unknown
  afterRequestAtSharedMark : Evidence := .unknown
  deriving Repr

def ProofProvision.delivered (e : ProofProvision) (p : ProofRequest) (n : LossNotice) (a : Incident)
    (s : Issuance) (i : Instrument) (c : PaymentServiceAgreements.Context) (rule : RuleReview) : Guard := .all [
  p.owed n a s i c rule,
  .check "Mittel zum Beweis werden genau dem Anfragenden für dieselbe Anzeige bereitgestellt"
    (e.instrument == p.instrument && e.incident == p.incident && e.user == p.requestedBy),
  e.provided.observed c.contract.asOf "Mittel zur Führung des Anzeigebeweises sind tatsächlich verfügbar gemacht" [receiptProofSource],
  chronology receiptProofSource [c.contract.concluded,n.reached,p.reached.event,e.provided],
  ordered p.reached.event e.provided e.afterRequestAtSharedMark
    "Beweismittel folgen der genau zugeordneten Anfrage" receiptProofSource,
  fact receiptProofSource "Bereitgestellte Mittel erlauben, die tatsächlich erfolgte Anzeige zu beweisen"
    e.exactProofMakesNoticeDemonstrable]

end GermanLegalLean.BGB.PaymentInstrumentIssuerDuties
