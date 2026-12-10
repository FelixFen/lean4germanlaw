import GermanLegalLean.Statutes.BGB.PaymentOrderAccess

namespace GermanLegalLean.BGB.PaymentCustomerIdentifiers

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent ordered)
open PaymentServiceScope (Reference)
open PaymentOrderAccess (OrderCase)
open Obligations (Datum)

abbrev permissionSource := "bgb.675r.1.1.execution-may-use-identified-user-code-alone"
abbrev effectSource := "bgb.675r.1.2.proper-execution-relative-to-recipient-designated-by-code"
abbrev definitionSource := "bgb.675r.2.1.communicated-code-that-uniquely-identifies-participant-or-account"
abbrev noticeSource := "bgb.675r.3.1.notify-payer-promptly-of-apparent-unassignable-code"
abbrev returnSource := "bgb.675r.3.1.return-payment-amount-if-appropriate"

inductive IdentificationTarget where
  | participant | paymentAccount | unknown | disputed
  deriving BEq, Repr

inductive CommunicationRelationship where
  | payerProvider
  | initiationProvider
  | separatelyAffectedProvider (order payment : String) (legallyProvidedIdentifierForThisTransaction : Evidence)
  | unknown | disputed
  deriving Repr

structure IdentifierScheme where
  relationship : PaymentServiceAgreements.Context
  id : String
  target : IdentificationTarget
  notified : DatedEvent
  communicatedByProviderToExactUser : Evidence := .unknown
  formedFromLettersNumbersOrSymbols : Evidence := .unknown
  requiredForUnambiguousIdentificationOfTarget : Evidence := .unknown
  whichRelationship : CommunicationRelationship := .payerProvider
  deriving Repr

def IdentifierScheme.matchesRelationship (s : IdentifierScheme) (q : OrderCase) : Guard :=
  match s.whichRelationship with
  | .payerProvider => .check "Mitgeteilte Kundenkennung stammt aus dem tatsächlich beteiligten Zahlungsdienstverhältnis des Zahlers"
      (s.relationship.scope == q.context.scope)
  | .initiationProvider =>
    match q.order.route with
    | .throughInitiation provider correct => .all [
      .check "Kennungsverfahren gehört zum tatsächlich beauftragten Auslösedienst dieses Zahlers"
        (s.relationship.scope.serviceProvider == provider && s.relationship.scope.user == q.payment.payer),
      fact definitionSource "Der geprüfte Anbieter ist der konkret erforderliche Auslösedienst" correct]
    | .unknown => gap definitionSource "Auslösungsweg der Zahlung und beteiligtes Verhältnis des Kennungsanbieters"
    | .disputed => fact definitionSource "Auslösungsweg der Zahlung ist streitig" .disputed
    | _ => .bottom
  | .separatelyAffectedProvider order payment established =>
    if order != q.order.id || payment != q.payment.id then
      gap definitionSource "Andere beitragende Kennungsakte ist dem rechtlich selben Auftrag zuzuordnen"
    else fact definitionSource "Anbieter dieses Kennungsverfahrens ist für den konkreten Nutzer und Auftrag tatsächlich beteiligt" established
  | .unknown => gap definitionSource "Rechtliche Beteiligung des mitteilenden Anbieters an diesem Zahlungsvorgang"
  | .disputed => fact definitionSource "Beteiligtes Verhältnis des Kennungsanbieters ist streitig" .disputed

def IdentifierScheme.qualifies (s : IdentifierScheme) (q : OrderCase) : Guard := .all [
  s.relationship.common definitionSource,
  s.relationship.temporal.current q.payment.id s.relationship.evaluated definitionSource,
  s.matchesRelationship q,
  .check "Schema und eröffnetes Zahlungsdienstverhältnis betreffen den beteiligten Nutzer desselben Vorgangs"
    (!s.id.isEmpty && (s.relationship.scope.user == q.payment.payer || s.relationship.scope.user == q.payment.payee) &&
      s.relationship.evaluated.tick? == q.context.evaluated.tick?),
  s.notified.observed q.context.contract.asOf "Zahlungsdienstleister hat genau diesem Nutzer die Kennungsanforderung tatsächlich mitgeteilt"
    definitionSource,
  fact definitionSource "Die Mitteilung stammt vom Anbieter des geprüften Zahlungsdienstverhältnisses"
    s.communicatedByProviderToExactUser,
  fact definitionSource "Mitgeteilte Kennung besteht aus einer Folge von Buchstaben, Zahlen oder Symbolen"
    s.formedFromLettersNumbersOrSymbols,
  fact definitionSource "Die mitgeteilte Kennung ist für die zweifelsfreie Zuordnung des bezeichneten anderen Nutzers oder Kontos erforderlich"
    s.requiredForUnambiguousIdentificationOfTarget,
  (match s.target with
    | .participant | .paymentAccount => .top
    | .unknown => gap definitionSource "Ob das vorgegebene Verfahren einen anderen Nutzer oder sein Zahlungskonto identifiziert"
    | .disputed => fact definitionSource "Identifikationsgegenstand der konkreten mitgeteilten Kennung ist streitig" .disputed)]

structure IdentifierEntry where
  scope : Reference
  order : String
  payment : String
  scheme : String
  user : String
  supplied : DatedEvent
  input : String
  legallyTheIdentifierFieldInThisOrder : Evidence := .unknown
  communicationBeforeEntryAtSameMark : Evidence := .unknown
  deriving Repr

def IdentifierEntry.bound (a : IdentifierEntry) (s : IdentifierScheme) (q : OrderCase) : Guard := .all [
  q.bound definitionSource,s.qualifies q,
  .check "Kennung, Zahlungsauftrag, Zahlung und mitteilungsberechtigter Nutzer sind exakt zugeordnet"
    (a.scope == s.relationship.scope && a.scheme == s.id && a.order == q.order.id && a.payment == q.payment.id &&
      a.user == a.scope.user && !a.input.isEmpty),
  a.supplied.observed q.context.contract.asOf "Zahlungsdienstnutzer hat die genaue Zeichenfolge tatsächlich angegeben" definitionSource,
  chronology definitionSource [q.order.issued,s.relationship.contract.concluded,s.notified.event,a.supplied.event],
  ordered s.notified.event a.supplied.event a.communicationBeforeEntryAtSameMark
    "Bei Angabe der Kennung war die einschlägige Anforderung schon mitgeteilt" definitionSource,
  fact definitionSource "Die Zeichenfolge ist die konkret verwendete Kundenkennungsangabe zu genau diesem Auftrag"
    a.legallyTheIdentifierFieldInThisOrder]

inductive Target where
  | participant (recipient : String)
  | paymentAccount (account recipient : String)
  deriving BEq, Repr

def Target.kind : Target → IdentificationTarget
  | .participant _ => .participant
  | .paymentAccount .. => .paymentAccount

def Target.recipient : Target → String
  | .participant who | .paymentAccount _ who => who

def Target.identified : Target → Bool
  | .participant who => !who.isEmpty
  | .paymentAccount account who => !account.isEmpty && !who.isEmpty

structure CodeMatch where
  order : String
  payment : String
  scheme : String
  code : String
  mappedBy : String
  judiciallyOrOperationallyAssessed : Evidence := .unknown
  outcome : Target
  applicableAt : DatedEvent
  deriving Repr

def CodeMatch.applies (m : CodeMatch) (a : IdentifierEntry) (s : IdentifierScheme) (q : OrderCase)
    (provider : String) (reference : DatedEvent) : Guard :=
  if m.order != a.order || m.payment != a.payment || m.scheme != a.scheme || m.code != a.input || m.mappedBy != provider then
    gap effectSource "Zweifelsfreie Zuordnung für genau den eingegebenen Code dieses Auftrags und den betreffenden Dienstleister"
  else .all [
    m.applicableAt.observed q.context.contract.asOf "Tatsächlich festgestellte Zuordnung gilt zum konkret geprüften Zeitpunkt" effectSource,
    chronology effectSource [q.order.issued,a.supplied.event,m.applicableAt.event,reference.event],
    (if m.applicableAt.event.atTime != reference.event.atTime then
      gap effectSource "Eine Zeitzuordnung für eine andere Phase trägt die geprüfte Gültigkeit der Kundenkennung noch nicht"
    else .top),
    .check "Bekannter Code ermittelt den nach Verfahren vorgesehenen konkret bezeichneten Empfänger oder das Zahlungskonto"
      (m.outcome.identified && m.outcome.kind == s.target),
    fact effectSource "Gespeicherte belegte Zuordnung dieser Kundenkennung gilt für den konkret ausgeführten Zahlungsvorgang"
      m.judiciallyOrOperationallyAssessed]

structure ActingProvider where
  scope : Reference
  order : String
  actor : String
  legallyParticipatesInThisPayment : Evidence := .unknown
  deriving Repr

def ActingProvider.bound (p : ActingProvider) (q : OrderCase) : Guard := .all [
  .check "Beteiligter Zahlungsdienstleister ist für die konkret bezeichnete Ausführung bestimmt"
    (p.scope == q.context.scope && p.order == q.order.id && !p.actor.isEmpty),
  fact permissionSource "Genau dieser Zahlungsdienstleister ist rechtlich an diesem Zahlungsvorgang beteiligt"
    p.legallyParticipatesInThisPayment]

def ActingProvider.mayUseCode (p : ActingProvider) (a : IdentifierEntry) (s : IdentifierScheme) (q : OrderCase) : Guard := .all [
  a.bound s q,p.bound q]

structure Execution where
  provider : ActingProvider
  actual : DatedEvent
  processedCode : String
  reachedRecipient : Target
  precedesExecutionAtSameMark : Evidence := .unknown
  usedThisOrderThroughReceivedIdentifier : Evidence := .unknown
  issuedBeforeExecutionAtSameMark : Evidence := .unknown
  deriving Repr

def Execution.properRegardingRecipient (e : Execution) (a : IdentifierEntry) (s : IdentifierScheme)
    (q : OrderCase) (m : Datum CodeMatch) (recipientInQuestion : String) : Guard := .all [
  e.provider.mayUseCode a s q,q.payment.qualifies,
  e.actual.observed q.context.contract.asOf "Ausführung des konkret erteilten Auftrags ist tatsächlich bewirkt" effectSource,
  chronology effectSource [q.context.contract.concluded,q.order.issued,s.notified.event,a.supplied.event,e.actual.event],
  ordered a.supplied.event e.actual.event e.precedesExecutionAtSameMark
    "Erfasste Kennungsangabe war vor der konkreten Zahlungsausführung erfolgt" effectSource,
  ordered q.order.issued e.actual.event e.issuedBeforeExecutionAtSameMark
    "Zahlungsausführung bezieht sich auf einen zu diesem Zeitpunkt bereits erteilten Auftrag" effectSource,
  fact effectSource "Das Geschäft wurde tatsächlich unter der für diesen Auftrag erfassten Kundenkennung ausgeführt"
    e.usedThisOrderThroughReceivedIdentifier,
  .check "Ausführung verwendet genau die vom Nutzer angegebene Zeichenfolge" (e.processedCode == a.input),
  m.checked "Zuordnung dieser konkreten Kundenkennung für den betreffenden Vorgang" [effectSource] fun matchResult => .all [
    matchResult.applies a s q e.provider.actor e.actual,
    .check "Die Ausführung folgt der Codezuordnung und das gesetzliche Ergebnis wird für den so bezeichneten Zahlungsempfänger geprüft"
      (e.reachedRecipient == matchResult.outcome && recipientInQuestion == matchResult.outcome.recipient)]]

inductive AssignmentAssessment where
  | assignable (record : CodeMatch)
  | apparentlyUnassignable (target : IdentificationTarget) (atProvider : String) (code : String)
      (recognized : DatedEvent) (unassignableToThisKindOfTarget : Evidence) (inputBeforeRecognitionAtSameMark : Evidence)
  | unknown | disputed
  deriving Repr

def AssignmentAssessment.withRecognizedFailure (r : AssignmentAssessment) (a : IdentifierEntry)
    (s : IdentifierScheme) (q : OrderCase) (next : DatedEvent → Guard) : Guard :=
  let payerProvider := q.context.scope.serviceProvider
  .all [
    a.bound s q,
    .check "Unzuordenbarkeitsprüfung betrifft eine Kennung des gesetzlich maßgeblichen Zahlers" (a.user == q.payment.payer),
    match r with
    | .assignable known =>
      let located := known.applies a s q payerProvider a.supplied
      if located.established then
        fact noticeSource "Genau die vom Zahler angegebene Kennung lässt sich diesem Empfänger oder Konto zuordnen" .no
      else if located.established false then gap noticeSource "Konkrete Zuordenbarkeit der vom Zahler angegebenen Kennung" else located
    | .apparentlyUnassignable target provider code point absent sameMark =>
      if provider != payerProvider || code != a.input || target != s.target then
        gap noticeSource "Erkennbarkeitsbefund muss die tatsächlich angegebene Kennung und den für ihre Zuordnung maßgeblichen Dienstleister betreffen"
      else .all [
        point.observed q.context.contract.asOf "Unzuordenbarkeit der konkret eingegebenen Kennung ist beim Zahlerdienstleister erkennbar" noticeSource,
        chronology noticeSource [q.order.issued,a.supplied.event,point.event],
        ordered a.supplied.event point.event sameMark
          "Die konkret geprüfte Eingabe lag bei erkennbarer Unzuordenbarkeit bereits vor" noticeSource,
        fact noticeSource "Es ist für diesen Anbieter erkennbar, dass die Kundenkennung keinem entsprechenden Empfänger oder Konto zugeordnet werden kann" absent,
        next point]
    | .unknown => gap noticeSource "Erkennbare Unzuordenbarkeit der Kundenkennung beim konkret beteiligten Zahlerdienstleister"
    | .disputed => fact noticeSource "Zuordenbarkeit der vom Zahler angegebenen Kennung ist streitig" .disputed]

def AssignmentAssessment.noticeOwed (r : AssignmentAssessment) (a : IdentifierEntry)
    (s : IdentifierScheme) (q : OrderCase) : Guard :=
  r.withRecognizedFailure a s q (fun _ => .top)

structure InvalidCodeNotice where
  order : String
  scheme : String
  input : String
  sender : String
  addressee : String
  reached : DatedEvent
  specifiesExactProblem : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  notifiedAfterRecognitionAtSameMark : Evidence := .unknown
  deriving Repr

def InvalidCodeNotice.fulfilled (n : InvalidCodeNotice) (r : AssignmentAssessment) (a : IdentifierEntry)
    (s : IdentifierScheme) (q : OrderCase) : Guard :=
  r.withRecognizedFailure a s q fun recognized => .all [
    .check "Unterrichtung zum richtigen Auftrag und Fehler geht vom Zahlungsdienstleister an den betroffenen Zahler"
      (n.order == a.order && n.scheme == a.scheme && n.input == a.input &&
        n.sender == q.context.scope.serviceProvider && n.addressee == q.payment.payer),
    n.reached.observed q.context.contract.asOf "Die konkrete Fehlerunterrichtung ging dem Zahler tatsächlich zu" noticeSource,
    chronology noticeSource [a.supplied.event,recognized.event,n.reached.event],
    ordered recognized.event n.reached.event n.notifiedAfterRecognitionAtSameMark
      "Unterrichtung folgt auf die fallbezogene Erkennbarkeit des Fehlers" noticeSource,
    fact noticeSource "Die Mitteilung behandelt die erkannte Unzuordenbarkeit der konkreten Kennung" n.specifiesExactProblem,
    fact noticeSource "Die gesetzlich erforderliche Unverzüglichkeit wurde rechtlich für diese Mitteilung festgestellt" n.legallyPrompt]

structure PaidFunds where
  scope : Reference
  order : String
  payment : String
  provider : String
  paidBy : String
  received : DatedEvent
  amountTransferredMinorUnits : Datum Nat
  fundsLegallyAvailableToReturnForExactlyThisOrder : Evidence := .unknown
  deriving Repr

def returnedAmountOwed (f : Datum (Option PaidFunds)) (r : AssignmentAssessment) (a : IdentifierEntry)
    (s : IdentifierScheme) (q : OrderCase) (next : Nat → Guard) : Guard :=
  r.withRecognizedFailure a s q fun recognized =>
    f.checked "Für genau diesen auf nicht zuordenbarer Kennung beruhenden Auftrag entrichteter Betrag" [returnSource] fun
      | none => fact returnSource "Der Zahlungsdienstleister hat für diesen Auftrag noch keinen Zahlungsbetrag zur Rückgabe erhalten" .no
      | some given =>
        if given.scope != q.context.scope || given.order != q.order.id || given.payment != q.payment.id ||
            given.provider != q.context.scope.serviceProvider || given.paidBy != q.payment.payer then
          gap returnSource "Entrichtete Mittel müssen beim konkret zuständigen Dienstleister aus genau diesem Auftrag nachgewiesen sein"
        else .all [
          given.received.observed q.context.contract.asOf "Für den konkreten Auftrag tatsächlich eingegangener Zahlungsbetrag" returnSource,
          chronology returnSource [q.order.issued,a.supplied.event,recognized.event,given.received.event],
          fact returnSource "Der konkret eingegangene Betrag ist nach rechtlicher Prüfung in diesem Umfang herauszugeben"
            given.fundsLegallyAvailableToReturnForExactlyThisOrder,
          given.amountTransferredMinorUnits.checked "Genau für diesen Auftrag gezahlter und herauszugebender Betrag" [returnSource] fun total =>
            .all [.check "Ein positiver Zahlungsbetrag wird geprüft" (0 < total),next total]]

/-- Der europarechtliche Empfängerabgleich wird als eigene konkret zugeordnete
    Prüfakte ausgewiesen. Seine Voraussetzungen werden hier nicht erschlossen. -/
structure ExternalRecipientVerification where
  scope : Reference
  order : String
  payment : String
  applies : Evidence := .unknown
  compliance : Evidence := .unknown
  deriving Repr

def ExternalRecipientVerification.complied (a : ExternalRecipientVerification) (q : OrderCase) : Guard :=
  if a.scope != q.context.scope || a.order != q.order.id || a.payment != q.payment.id then
    gap effectSource "Gesonderter europarechtlicher Empfängerabgleich für den konkret geprüften Auftrag"
  else .all [
    fact effectSource "Gesonderte Anwendung des europarechtlichen Empfängerabgleichs ist fallbezogen festgestellt" a.applies,
    fact effectSource "Erfüllung der Verpflichtungen dieses eigenständigen Empfängerabgleichs ist gesondert festgestellt" a.compliance]

end GermanLegalLean.BGB.PaymentCustomerIdentifiers
