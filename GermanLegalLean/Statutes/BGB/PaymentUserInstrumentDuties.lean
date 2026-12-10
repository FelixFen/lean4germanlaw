import GermanLegalLean.Statutes.BGB.SmallValuePaymentInstruments

namespace GermanLegalLean.BGB.PaymentUserInstrumentDuties

open PaidBusinessManagement (fact gap chronology)
open PaymentInstrument (Instrument InstrumentReference)
open PaymentServiceAgreements (Fee AncillaryAssessment ordered)
open SmallValuePaymentInstruments (Deviation SmallInstrument)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev protectSource := "bgb.675l.1.1.take-reasonable-precautions-upon-receipt"
abbrev notifySource := "bgb.675l.1.2.prompt-loss-or-misuse-notice-after-knowledge"
abbrev replacementSource := "bgb.675l.1.3.replacement-fee-at-most-exclusive-direct-costs"
abbrev conditionsSource := "bgb.675l.2.1.conditions-only-if-objective-proportionate-and-non-disadvantaging"

structure Receipt where
  instrument : InstrumentReference
  receivedBy : String
  receipt : Occurrence
  instrumentWasProvidedToThisUser : Evidence := .unknown
  agreementBeforeReceiptAtSharedMark : Evidence := .unknown
  relationshipBeforeReceiptAtSharedMark : Evidence := .unknown
  deriving Repr

def Receipt.protectObligation (r : Receipt) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.agreedByTime c r.receipt r.agreementBeforeReceiptAtSharedMark protectSource,
  ordered c.contract.concluded r.receipt r.relationshipBeforeReceiptAtSharedMark
    "Zahlungsdienstverhältnis gilt bei tatsächlichem Erhalt des Instruments" protectSource,
  .check "Genau dieser Zahlungsdienstnutzer erhält das bezeichnete Instrument"
    (r.instrument == i.ref && r.receivedBy == c.scope.user),
  fact protectSource "Das konkret zugeordnete Instrument ist dem Nutzer tatsächlich überlassen"
    r.instrumentWasProvidedToThisUser]

structure Precautions where
  instrument : InstrumentReference
  forDelivery : String
  measuresTaken : Occurrence
  allReasonableMeasuresForTheseSecurityFeatures : Evidence := .unknown
  directlyAfterReceipt : Evidence := .unknown
  afterReceiptAtSharedMark : Evidence := .unknown
  deriving Repr

def Precautions.satisfied (p : Precautions) (r : Receipt) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  r.protectObligation i c,
  .check "Erfasste Schutzmaßnahmen beziehen sich auf die erhaltenen Sicherheitsmerkmale dieses Instruments"
    (p.instrument == r.instrument && p.forDelivery == r.receipt.name),
  p.measuresTaken.observed c.contract.asOf "Die konkreten Schutzmaßnahmen werden tatsächlich verwirklicht" [protectSource],
  chronology protectSource [c.contract.concluded,i.agreement,r.receipt,p.measuresTaken],
  ordered r.receipt p.measuresTaken p.afterReceiptAtSharedMark
    "Tatsächlich ergriffene Maßnahmen werden dem Erhalt des Instruments zeitlich zugeordnet" protectSource,
  fact protectSource "Der Nutzer ergreift alle zumutbaren Schutzmaßnahmen für die personalisierten Sicherheitsmerkmale"
    p.allReasonableMeasuresForTheseSecurityFeatures,
  fact protectSource "Alle gebotenen Maßnahmen werden unmittelbar nach Erhalt ergriffen" p.directlyAfterReceipt]

inductive Problem where
  | lost | stolen | abusiveUse | otherUnauthorizedUse | other | unknown | disputed
  deriving BEq, Repr

def Problem.covered (p : Problem) (source : String) : Guard :=
  let qualifies := match p with
    | .lost | .stolen | .abusiveUse | .otherUnauthorizedUse => Evidence.yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  fact source "Verlust, Diebstahl, missbräuchliche oder sonstige nicht autorisierte Verwendung des konkreten Instruments" qualifies

structure Incident where
  instrument : InstrumentReference
  id : String
  category : Problem
  event : Datum Occurrence
  knowledge : Datum (Option Occurrence)
  exactlyThisIncidentAndUserKnowledge : Evidence := .unknown
  learnedAfterIncidentAtSharedMark : Evidence := .unknown
  instrumentAgreedAtIncidentAtSharedMark : Evidence := .unknown
  relationshipEffectiveAtIncidentAtSharedMark : Evidence := .unknown
  deriving Repr

def Incident.identified (a : Incident) (i : Instrument) (c : PaymentServiceAgreements.Context)
    (source : String) : Guard := .all [
  i.agreedUnder c source,
  .check "Tatsächlicher Vorfall ist gerade diesem Instrument und betroffenen Nutzer zugeordnet"
    (a.instrument == i.ref && !a.id.isEmpty),
  a.category.covered source]

def Incident.knownToUser (a : Incident) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.identified i c notifySource,
  a.event.checked "Beleg für den tatsächlichen Verlust, Diebstahl oder die konkrete fremde Verwendung" [notifySource] fun event =>
    a.knowledge.checked "Kenntnis genau dieses Nutzers von dem bezeichneten Vorfall" [notifySource] fun
      | none => fact notifySource "Nutzer hat vom konkreten Vorfall Kenntnis erlangt" .no
      | some known => .all [
        event.observed c.contract.asOf "Konkreter Vorfall ist tatsächlich eingetreten" [notifySource],
        known.observed c.contract.asOf "Nutzer hat vom konkreten Vorfall tatsächlich Kenntnis erlangt" [notifySource],
        chronology notifySource [c.contract.concluded,i.agreement,event,known],
        ordered c.contract.concluded event a.relationshipEffectiveAtIncidentAtSharedMark
          "Zahlungsdienstverhältnis besteht beim konkreten meldepflichtigen Vorfall" notifySource,
        ordered i.agreement event a.instrumentAgreedAtIncidentAtSharedMark
          "Instrument war beim konkret belegten Vorfall im Zahlungsdienstverhältnis zugeordnet" notifySource,
        ordered event known a.learnedAfterIncidentAtSharedMark
          "Kenntnis ist dem bereits eingetretenen Vorfall zeitlich zugeordnet" notifySource,
        fact notifySource "Kenntnis betrifft gerade diesen konkreten Vorfall bei genau diesem Nutzer"
          a.exactlyThisIncidentAndUserKnowledge]]

inductive NoticeDuty where
  | reviewedNoEffectiveDerogation (confirmed : Evidence)
  | smallInstrument (terms : SmallInstrument) (departure : Deviation)
  | unknown | disputed
  deriving Repr

def NoticeDuty.applies (p : NoticeDuty) (a : Incident) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard :=
  match p with
  | .reviewedNoEffectiveDerogation checked =>
    fact notifySource "Keine für diesen Vorfall wirksam vereinbarte Ausnahme greift ein" checked
  | .smallInstrument terms departure =>
    if terms.instrument.ref != i.ref || departure.caseId != a.id then
      gap notifySource "Kleinbetrags-Ausnahmeregel für genau diesen Vorfall und dieses Instrument"
    else a.knowledge.checked "Kenntniszeitpunkt des von dieser Ausnahme erfassten Vorfalls" [notifySource] fun
      | none => fact notifySource "Anzeigepflicht ist noch nicht durch Kenntniserlangung entstanden" .no
      | some learned => .all [
        .check "Abweichungsprüfung ist genau der die Anzeigepflicht auslösenden Kenntniserlangung zugeordnet"
          (departure.affected.name == learned.name),
        chronology notifySource [learned,departure.affected],
        .deny (departure.permitted terms c .userLossNotice)]
  | .unknown => gap notifySource "Wirksamkeit einer Kleinbetragsausnahme für genau diese Anzeigepflicht"
  | .disputed => fact notifySource "Kleinbetragsausnahme für diese konkrete Anzeigepflicht ist streitig" .disputed

def Incident.noticeOwed (a : Incident) (i : Instrument) (c : PaymentServiceAgreements.Context) (duty : NoticeDuty) : Guard :=
  .all [a.knownToUser i c,duty.applies a i c]

inductive Recipient where
  | provider
  | designated (nomination : Occurrence) (boundToThisProviderAndNotice : Evidence)
      (nominationBeforeReceiptAtSharedMark : Evidence)
  | unknown | disputed
  deriving Repr

structure LossNotice where
  instrument : InstrumentReference
  incident : String
  sender : String
  deliveredTo : String
  reached : Occurrence
  selectedRecipient : Recipient
  legallyAttributedNoticeOfThisIncident : Evidence := .unknown
  afterKnowledgeAtSharedMark : Evidence := .unknown
  lawfullyPromptAfterKnowledge : Evidence := .unknown
  agreementAlreadyEffectiveAtSharedMark : Evidence := .unknown
  relationshipAlreadyInForceAtSharedMark : Evidence := .unknown
  deriving Repr

def LossNotice.received (n : LossNotice) (a : Incident) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.identified i c notifySource,
  .check "Tatsächlich eingegangene Meldung ist dem konkreten Nutzer, Instrument und Vorfall zugeordnet"
    (n.instrument == a.instrument && n.incident == a.id && n.sender == c.scope.user &&
      !n.reached.name.isEmpty && !n.deliveredTo.isEmpty),
  n.reached.observed c.contract.asOf "Die konkrete Meldung ist zugegangen" [notifySource],
  chronology notifySource [c.contract.concluded,i.agreement,n.reached],
  ordered c.contract.concluded n.reached n.relationshipAlreadyInForceAtSharedMark
    "Zahlungsdienstverhältnis gilt bereits beim belegten Zugang der Meldung" notifySource,
  ordered i.agreement n.reached n.agreementAlreadyEffectiveAtSharedMark
    "Anzeige gehört zum Zeitpunkt des Zugangs zur konkret vereinbarten Instrumentennutzung" notifySource,
  fact notifySource "Rechtlich zugeordnete Meldung betrifft gerade den behaupteten typischen Verlust- oder Missbrauchsvorfall"
    n.legallyAttributedNoticeOfThisIncident,
  match n.selectedRecipient with
  | .provider => .check "Meldung erreicht den zuständigen Zahlungsdienstleister" (n.deliveredTo == c.scope.serviceProvider)
  | .designated nomination who earlier => .all [
    .check "Die bezeichnete benannte Stelle ist vom Zahlungsdienstleister unterscheidbar"
      (n.deliveredTo != c.scope.serviceProvider && !nomination.name.isEmpty),
    nomination.observed c.contract.asOf "Benennung der konkreten Annahmestelle" [notifySource],
    ordered nomination n.reached earlier "Zuständige Annahmestelle wurde schon vor Meldung vom Anbieter benannt" notifySource,
    fact notifySource "Im konkreten Fall wirksam benannte Stelle ist genau die tatsächlich erreichte Stelle" who]
  | .unknown => gap notifySource "Zugang beim Anbieter oder der für genau solche Meldungen benannten Stelle"
  | .disputed => fact notifySource "Empfangende Stelle der konkreten Meldung ist streitig" .disputed]

def LossNotice.punctuallyReported (n : LossNotice) (a : Incident) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (duty : NoticeDuty) : Guard := .all [
  a.noticeOwed i c duty,n.received a i c,
  a.knowledge.checked "Zeitpunkt der Kenntnis" [notifySource] fun
    | none => fact notifySource "Nutzer hat Kenntnis erlangt" .no
    | some learned => .all [
      chronology notifySource [c.contract.concluded,i.agreement,learned,n.reached],
      ordered learned n.reached n.afterKnowledgeAtSharedMark "Meldung folgt auf die Kenntnis vom konkreten Vorfall" notifySource,
      fact notifySource "Meldung folgt der festgestellten Kenntnis unverzüglich" n.lawfullyPromptAfterKnowledge]]

structure Replacement where
  oldInstrument : InstrumentReference
  newInstrument : InstrumentReference
  incident : String
  replaced : Occurrence
  actualLegallyAssignedReplacement : Evidence := .unknown
  madeAfterIncidentAtSharedMark : Evidence := .unknown
  exclusiveAndImmediateCostsCents : Datum Nat
  deriving Repr

def Replacement.performed (r : Replacement) (a : Incident) (i : Instrument)
    (c : PaymentServiceAgreements.Context) : Guard := .all [
  a.identified i c replacementSource,
  r.newInstrument.valid,
  .check "Diese Ersetzung betrifft das zugeordnete Instrument und setzt es durch ein anderes im bezeichneten Vertragsverhältnis aus"
    (r.oldInstrument == i.ref && r.newInstrument.scope == r.oldInstrument.scope &&
      r.newInstrument.tool != r.oldInstrument.tool && r.incident == a.id && !r.replaced.name.isEmpty),
  r.replaced.observed c.contract.asOf "Zugeordnetes Instrument wurde tatsächlich ersetzt" [replacementSource],
  chronology replacementSource [c.contract.concluded,i.agreement,r.replaced],
  a.event.checked "Tatsächlicher Vorfall, dessentwegen im konkreten Fall Ersatz erfolgt" [replacementSource] fun event =>
    .all [
      event.observed c.contract.asOf "Bezeichneter Vorfall ist nachgewiesen" [replacementSource],
      chronology replacementSource [c.contract.concluded,i.agreement,event,r.replaced],
      ordered event r.replaced r.madeAfterIncidentAtSharedMark
        "Ersatz wird wegen des bereits eingetretenen Vorfalls vorgenommen" replacementSource],
  fact replacementSource "Konkreter Vorgang ersetzt genau das verlorene, gestohlene oder missbräuchlich beziehungsweise unbefugt verwendete Instrument"
    r.actualLegallyAssignedReplacement]

def Replacement.feeNotAboveCosts (r : Replacement) (a : Incident) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (fee : Fee) : Guard := .all [
  r.performed a i c,
  .check "Entgeltvereinbarung betrifft genau den gesetzlich als Nebenaufwand erfassten Vorgang"
    (fee.scope == c.scope && fee.item == r.incident),
  r.exclusiveAndImmediateCostsCents.checked "Ausschließlich und unmittelbar durch den Ersatz angefallene Kosten" [replacementSource] fun cap =>
    let consistent := match fee.actualCostsCents with
      | .found total =>
        if total < cap then
          fact replacementSource "Belegter unmittelbarer Kostenanteil dieses Ersatzes ist höher als sein gleichzeitig belegter Gesamtaufwand" .disputed
        else .top
      | .disputed => fact replacementSource "Gesamtaufwand dieses konkreten Ersatzes ist widersprüchlich belegt" .disputed
      | .unknown => .top
    if !consistent.established then consistent
    else
      fee.amountCents.checked "Vereinbarte Höhe des Ersatzentgelts" [replacementSource] fun charge =>
        .check s!"Ersatzentgelt von {charge} Cent übersteigt unmittelbare Ersatzkosten von {cap} Cent nicht" (charge ≤ cap)]

def Replacement.feeOwed (r : Replacement) (a : Incident) (i : Instrument)
    (c : PaymentServiceAgreements.Context) (requestedFee : Fee) : Guard × Option Nat :=
  let statutorilyAllowed := r.feeNotAboveCosts a i c requestedFee
  let assessed : AncillaryAssessment := ⟨c.scope,r.incident,.replacementOfInstrument,r.replaced,
    if statutorilyAllowed.established then .yes else .unknown,r.exclusiveAndImmediateCostsCents⟩
  let applicableFee : Fee := {requestedFee with basis := .ancillary (.specificallyAssessed assessed)}
  let result := applicableFee.amountOwed c
  let guard := .all [statutorilyAllowed,result.1]
  (guard,if guard.established then result.2 else none)

structure Condition where
  instrument : InstrumentReference
  clause : String
  assessedPart : String
  agreed : Occurrence
  imposesThisIssueOrUsageTermOnThisUser : Evidence := .unknown
  objectivelyJustified : Evidence := .unknown
  proportionate : Evidence := .unknown
  notDisadvantaging : Evidence := .unknown
  deriving Repr

def Condition.underReview (a : Condition) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard := .all [
  i.agreedUnder c conditionsSource,
  .check "Geprüfter Teil der Ausgabe- oder Nutzungsbedingung betrifft genau dieses Zahlungsinstrument"
    (a.instrument == i.ref && !a.clause.isEmpty && !a.assessedPart.isEmpty && !a.agreed.name.isEmpty),
  a.agreed.observed c.contract.asOf "Geprüfte Bedingung wurde tatsächlich vereinbart" [conditionsSource],
  chronology conditionsSource [c.contract.concluded,i.agreement,a.agreed],
  fact conditionsSource "Vereinbarung verpflichtet den konkret zugeordneten Nutzer gegenüber dem Anbieter"
    a.imposesThisIssueOrUsageTermOnThisUser]

def Condition.standards (a : Condition) : Guard := .all [
  fact conditionsSource "Die genau bezeichnete Teilregel ist sachlich gerechtfertigt" a.objectivelyJustified,
  fact conditionsSource "Die genau bezeichnete Teilregel ist verhältnismäßig" a.proportionate,
  fact conditionsSource "Die genau bezeichnete Teilregel benachteiligt den Zahlungsdienstnutzer nicht" a.notDisadvantaging]

def Condition.effectiveToThisExtent (a : Condition) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard :=
  .all [a.underReview i c,a.standards]

def Condition.ineffectiveToThisExtent (a : Condition) (i : Instrument) (c : PaymentServiceAgreements.Context) : Guard :=
  .all [a.underReview i c,.deny a.standards]

end GermanLegalLean.BGB.PaymentUserInstrumentDuties
