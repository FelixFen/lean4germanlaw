import GermanLegalLean.Statutes.BGB.PaymentExecutionProof
import GermanLegalLean.Statutes.BGB.PaymentAuthorizedRefundHandling

namespace GermanLegalLean.BGB.PaymentErrorNotifications

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceAgreements (DatedEvent Account ordered)
open PaymentTransferAmounts (ComponentReference)
open PaymentOrderAccess (Receipt Calendar lastMoment)
open AvoidanceGrounds (Moment)
open Deadlines (Date)
open Obligations (Datum)

abbrev promptSource := "bgb.676b.1.1.user-notifies-provider-promptly-after-discovering-payment-error"
abbrev ordinarySource := "bgb.676b.2.1.claims-and-objections-barred-after-standard-thirteen-months"
abbrev informationSource := "bgb.676b.2.2.thirteen-months-start-on-charge-or-later-qualifying-information"
abbrev ordinaryExceptionSource := "bgb.676b.3.1.other-claim-survives-nonculpable-prevention"
abbrev bankSource := "bgb.676b.4.1.time-bar-and-notice-to-account-servicer-after-initiation"
abbrev bankInformationSource := "bgb.676b.4.2.only-account-servicer-information-starts-clock-after-initiation"
abbrev preservationSource := "bgb.676b.5.1.1.notice-to-account-servicer-also-preserves-other-claims-against-initiator"
abbrev initiationExceptionSource := "bgb.676b.5.1.2.other-claims-survive-nonculpable-prevention-for-both-providers"

inductive Error where
  | unauthorized (legallyFoundForThisPayment : Evidence)
  | incorrectlyExecuted (legallyFoundForThisPayment : Evidence)
  | neither (bothPositivelyExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def Error.qualifies (e : Error) (source : String) : Guard :=
  match e with
  | .unauthorized known => fact source "Zahlung ist konkret als nicht autorisiert festgestellt" known
  | .incorrectlyExecuted known => fact source "Diese Ausführung ist für die Anzeigeregel rechtlich als fehlerhaft festgestellt" known
  | .neither known =>
    if known == .yes then .deny (fact source "Weder nicht autorisiert noch fehlerhaft ausgeführt" known)
    else if known == .disputed then fact source "Fehlende Autorisierung oder fehlerhafte Durchführung streitig" known
    else gap source "Eigenständige Zuordnung eines konkreten Ausführungs- oder Autorisierungsfehlers erforderlich"
  | .unknown => gap source "Relevanter bestätigter Zahlungsausführungs- oder Autorisierungsfehler"
  | .disputed => fact source "Einschlägiger Fehler des konkreten Zahlungsvorgangs ist streitig" .disputed

inductive Recipients where
  | ordinary (role : PaymentExecutionProof.ServiceRelationship)
  | throughInitiator (provider : String) (account : Account) (heldThisAccount : Evidence)
  deriving Repr

inductive DebitBasis where
  | actualOrder
  | unauthorizedDebitWithoutUserOrder (actuallyCharged : DatedEvent)
      (lackOfUserOrderForThisDebit : Evidence) (uniquelyAssignedToThisBankMovement : Evidence)
  | unknown | disputed
  deriving Repr

structure Case where
  payment : PaymentTransferContext.Context
  claimant : String
  ownService : PaymentServiceAgreements.Context
  recipients : Recipients
  error : Error
  debitBasis : DebitBasis := .actualOrder
  deriving Repr

def Case.recipient (c : Case) : String := c.ownService.scope.serviceProvider

def Case.basisEvents (c : Case) : List PerformanceBreach.Occurrence :=
  match c.debitBasis with
  | .actualOrder => [c.payment.order.order.issued]
  | .unauthorizedDebitWithoutUserOrder actual _ _ => [actual.event]
  | _ => []

private def Case.afterBasis (c : Case) (event : DatedEvent) (atSharedMark : Evidence) (label source : String) : Guard :=
  match c.basisEvents with
  | [anchor] => ordered anchor event.event atSharedMark label source
  | _ => gap source "Zeitlicher Anker der konkret betroffenen Zahlungsanweisung oder unautorisierten Kontobelastung"

private def Case.operation (c : Case) (source : String) : Guard :=
  match c.debitBasis with
  | .actualOrder => c.payment.bound source
  | .unauthorizedDebitWithoutUserOrder actual absent thisMovement => .all [
    .check "Bankbuchung und Zahlungskomponente sind für genau den Zahler unabhängig von einem wirksamen Auftrag identifiziert"
      (!c.payment.order.payment.id.isEmpty && !c.payment.geographic.component.isEmpty &&
        c.payment.order.payment.payer == c.claimant && c.payment.geographic.payment == c.payment.order.payment.id),
    actual.observed c.ownService.contract.asOf "Konkret bezeichnete unautorisierte Belastung wurde tatsächlich verbucht" source,
    (match c.error with
      | .unauthorized proved => fact source "Belastung ohne Auftrag des Nutzers ist als unautorisiert festgestellt" proved
      | _ => gap source "Gesondert belegte fehlende Autorisierung der Belastung ohne Auftrag"),
    (if c.payment.order.order.issued.established == .yes && absent == .yes then
      fact source "Widerspruch zwischen belegtem Nutzerauftrag und dessen belegtem Fehlen bei genau dieser Belastung" .disputed
    else fact source "Zu dieser konkret verbuchten Belastung ist kein vom Nutzer erteilter Zahlungsauftrag festgestellt" absent),
    fact source "Tatsächliche Kontobelastung ist dieser Zahlungs-ID und dem bezeichneten Dienstverhältnis eindeutig zugeordnet"
      thisMovement]
  | .unknown => gap source "Tatsächlicher Zahlungsauftrag oder unautorisierte Belastung ohne Nutzerauftrag"
  | .disputed => fact source "Tatsächlicher Grundvorgang dieser Zahlungsakte ist streitig" .disputed

def Case.bound (c : Case) (source : String) : Guard := .all [
  c.operation source,
  .check "Zahlungsdienstnutzer mit konkretem Informations- und Anzeigeverhältnis ist bezeichnet"
    (c.claimant == c.ownService.scope.user),
  c.error.qualifies source,
  match c.recipients with
  | .ordinary role =>
    match c.payment.order.order.route with
    | .throughInitiation _ _ => fact source "Neben dem gesetzlichen Kontoführerweg bei PISP ist hier keine gewöhnliche Sonderzuordnung festgestellt" .no
    | _ => role.bound c.payment c.ownService source
  | .throughInitiator provider account confirmed => .all [
    PaymentExecutionProof.ServiceRelationship.payerProvider.bound c.payment c.ownService source,
    account.belongs c.ownService.scope source,
    fact source "Der bezeichnete Anbieter führt im konkret betroffenen Zahlungsvorgang das Zahlungskonto" confirmed,
    match c.payment.order.order.route with
    | .throughInitiation name known => .all [
      .check "Derselbe konkrete Auslösedienst ist verschieden vom Kontoführer" (name == provider && name != c.recipient),
      fact source "Der konkret beurteilte Zahlungsvorgang wurde über diesen Auslösedienst ausgelöst" known]
    | .unknown => gap source "Tatsächliche Drittauslösung der konkret betroffenen Zahlung"
    | .disputed => fact source "Auslösedienst für diese Zahlung streitig" .disputed
    | _ => .bottom]]

def Case.clockSource (c : Case) : String :=
  match c.recipients with | .ordinary _ => informationSource | .throughInitiator .. => bankInformationSource

def Case.barSource (c : Case) : String :=
  match c.recipients with | .ordinary _ => ordinarySource | .throughInitiator .. => bankSource

structure Discovery where
  subject : ComponentReference
  byUser : String
  discovered : DatedEvent
  detectedThisLegallyRelevantError : Evidence := .unknown
  afterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def Discovery.dutyArises (d : Discovery) (c : Case) : Guard := .all [
  c.bound promptSource,d.subject.matches c.payment promptSource,
  .check "Meldepflicht betrifft genau den Nutzer, der den konkreten Fehler tatsächlich feststellte" (d.byUser == c.claimant),
  d.discovered.observed c.ownService.contract.asOf "Der Nutzer stellt genau diese fehlende Autorisierung oder Fehlausführung tatsächlich fest" promptSource,
  chronology promptSource ([c.ownService.contract.concluded,d.discovered.event] ++ c.basisEvents),
  c.afterBasis d.discovered d.afterOrderAtSharedMark
    "Auftrag oder konkret erfasste unautorisierte Kontobelastung ist der festgestellten Störung zeitlich zugeordnet" promptSource,
  fact promptSource "Feststellung betrifft gerade den konkreten rechtlich relevanten Ausführungs- oder Autorisierungsfehler"
    d.detectedThisLegallyRelevantError]

structure UserNotice where
  subject : ComponentReference
  notifiesForUser : String
  partyActuallyReached : String
  received : DatedEvent
  specificallyDisclosesThisErrorForThisPayment : Evidence := .unknown
  legallyReceivedByThatParty : Evidence := .unknown
  receivedAfterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def UserNotice.entersFile (n : UserNotice) (c : Case) (source : String) : Guard :=
  if n.subject.payment.isEmpty || n.partyActuallyReached.isEmpty || n.notifiesForUser.isEmpty then
    gap source "Empfänger, Nutzer oder konkrete Zahlung der Meldung noch nicht identifiziert"
  else if n.subject.payment != c.payment.order.payment.id || n.notifiesForUser != c.claimant || n.partyActuallyReached != c.recipient then
    fact source "Nachweislich andere Zahlung, anderer Nutzer oder anderer Empfänger der Anzeige" .no
  else .all [
    n.subject.matches c.payment source,
    n.received.observed c.ownService.contract.asOf "Meldung erreicht den für die Fristenfrage bezeichneten Anbieter" source,
    chronology source ([c.ownService.contract.concluded,n.received.event] ++ c.basisEvents),
    c.afterBasis n.received n.receivedAfterOrderAtSharedMark
      "Der Zahlungsdienstleister erhält eine auf die konkrete Zahlung oder unautorisierte Belastung bezogene Fehleranzeige" source,
    fact source "Inhalt der Anzeige bezeichnet genau den konkreten Zahlungsvorgang und behaupteten Fehler"
      n.specificallyDisclosesThisErrorForThisPayment,
    fact source "Die Anzeige ging gerade dem bezeichneten Empfänger rechtlich zu" n.legallyReceivedByThatParty]

def UserNotice.promptlyFulfilled (n : UserNotice) (d : Discovery) (c : Case)
    (receivedAfterDiscoveryAtSharedMark delayLegallyPrompt : Evidence) : Guard := .all [
  d.dutyArises c,n.entersFile c promptSource,
  chronology promptSource [d.discovered.event,n.received.event],
  ordered d.discovered.event n.received.event receivedAfterDiscoveryAtSharedMark
    "Anzeige folgt gerade dieser Fehlerfeststellung" promptSource,
  fact promptSource "Die ermittelte Dauer nach der Fehlerfeststellung entspricht im konkreten Fall der Pflicht zur unverzüglichen Meldung" delayLegallyPrompt]

inductive DebitType where
  | onPaymentAccount (onAccount : Account)
  | chargedWithoutPaymentAccount (usesNoSuchAccount : Evidence)
  deriving Repr

structure Debit where
  subject : ComponentReference
  debtor : String
  charged : DatedEvent
  kind : DebitType
  exactlyThisPaymentWasCharged : Evidence := .unknown
  chargedAfterOrderAtSharedMark : Evidence := .unknown
  deriving Repr

def Debit.bound (d : Debit) (c : Case) : Guard :=
  let source := c.clockSource
  .all [c.bound source,d.subject.matches c.payment source,
    .check "Belastung betrifft den Zahlungsdienstnutzer dieser Fristenprüfung" (d.debtor == c.claimant),
    d.charged.observed c.ownService.contract.asOf "Konkret zugeordnete Belastung ist tatsächlich erfolgt" source,
    chronology source ([c.ownService.contract.concluded,d.charged.event] ++ c.basisEvents),
    (match c.debitBasis with
    | .unauthorizedDebitWithoutUserOrder actual _ _ =>
      .check "Belastungsbeleg ist diese ohne Nutzerauftrag konkret erfasste tatsächliche Buchung"
        (actual.event.name == d.charged.event.name && actual.event.atTime == d.charged.event.atTime)
    | _ => c.afterBasis d.charged d.chargedAfterOrderAtSharedMark
      "Belastung gehört zeitlich zur Ausführung der konkreten Zahlungsanweisung" source),
    fact source "Der bezeichnete Nutzer ist gerade mit diesem konkreten Zahlungsvorgang belastet"
      d.exactlyThisPaymentWasCharged,
    match d.kind with
    | .onPaymentAccount account => .all [account.belongs c.ownService.scope source,
      match c.recipients with
      | .throughInitiator _ owed _ => .check "Belastetes Konto ist dasselbe durch den gesetzlichen Anzeigeadressaten geführte Konto" (owed.id == account.id)
      | _ => .top]
    | .chargedWithoutPaymentAccount known => .all [
      (match c.recipients with | .ordinary _ => .top | .throughInitiator .. => .bottom),
      fact source "Konkrete gesetzliche Belastung dieses Nutzers erfolgte ohne eigenes Zahlungskonto" known]]

inductive InformationRoute where
  | article248Section7 (legallyQualifyingContents : Evidence)
  | article248Section10 (effectiveFrequencyOrFormClause : Evidence) (qualifyingContentsAndAvailability : Evidence)
  | article248Section10Recipient (effectiveFrequencyOrFormClause : Evidence) (qualifyingContentsAndAvailability : Evidence)
      (underlyingExecution : DatedEvent) (executionLegallyAssignedToThisPayment : Evidence)
  | article248Section14 (legallyQualifyingContents : Evidence)
  | onlyArticle248Section11 (alsoStartsUnderSection676b : Evidence)
  | other (affirmativelyNotQualifying : Evidence)
  | unknown | disputed
  deriving Repr

structure ProviderInformation where
  subject : ComponentReference
  provider : String
  addressedUser : String
  reached : DatedEvent
  route : InformationRoute
  receiptWhenRequired : Datum (Option Receipt)
  afterPrerequisiteAtSharedMark : Evidence := .unknown
  actualAccessInAppropriateForm : Evidence := .unknown
  deriving Repr

private def ProviderInformation.afterReceipt (i : ProviderInformation) (c : Case) (reference : Datum (Option Receipt)) : Guard :=
  let source := c.clockSource
  reference.checked "Der konkrete Zahlungsauftrag ist dem rechtlich zuständigen Dienstleister zugegangen" [source] fun
    | none => .bottom
    | some receipt => .all [receipt.observed c.payment.order,
      chronology source [c.payment.order.order.issued,receipt.actual.event,i.reached.event],
      ordered receipt.actual.event i.reached.event i.afterPrerequisiteAtSharedMark
        "Die betreffende Information folgt dem tatsächlich zugeordneten Auftragszugang" source]

private def ProviderInformation.afterFrameworkEvent (i : ProviderInformation) (c : Case) (d : Debit) : Guard :=
  match d.kind with
  | .onPaymentAccount _ => ordered d.charged.event i.reached.event i.afterPrerequisiteAtSharedMark
      "Rahmeninformation für eine Zahlung vom Konto erfolgt nach der tatsächlichen Belastung" c.clockSource
  | .chargedWithoutPaymentAccount _ => i.afterReceipt c i.receiptWhenRequired

private def framework (service : PaymentServiceAgreements.Context) (source : String) : Guard :=
  match service.agreement with
  | .framework terms => fact source "Dienstverhältnis ist der konkret einschlägige Zahlungsdiensterahmenvertrag" terms.recurringTransactions
  | .single .. | .other => .bottom
  | .unknown => gap source "Rahmenvertrag für die auftragsbezogene Information"
  | .disputed => fact source "Rahmeneinordnung ist streitig" .disputed

def ProviderInformation.qualifies (i : ProviderInformation) (d : Debit) (c : Case) : Guard :=
  let source := c.clockSource
  let addressedToPayer := .check "Diese EGBGB-Informationsroute betrifft den Zahler und dessen Dienstleister"
    (c.claimant == c.payment.order.payment.payer && c.recipient == c.payment.order.context.scope.serviceProvider)
  if i.provider != c.recipient || i.addressedUser != c.claimant then
    .check "Information stammt nicht vom konkret zur Unterrichtung verpflichteten Anbieter oder betrifft einen anderen Nutzer" false
  else .all [
    i.subject.matches c.payment source,
    i.reached.observed c.ownService.contract.asOf "Rechtlich maßgebliche tatsächliche Unterrichtung durch genau den richtigen Anbieter" source,
    chronology source ([c.ownService.contract.concluded,d.charged.event,i.reached.event] ++ c.basisEvents),
    fact source "Der Nutzer wurde tatsächlich in der gesetzlich oder zulässig vereinbarten Form unterrichtet" i.actualAccessInAppropriateForm,
    match i.route with
    | .article248Section7 contents => .all [addressedToPayer,framework c.ownService source,i.afterFrameworkEvent c d,
      fact source "Inhalte des Art. 248 § 7 EGBGB sind für genau diesen Zahlungsvorgang rechtlich vollständig" contents]
    | .article248Section10 alternated contents => .all [addressedToPayer,framework c.ownService source,i.afterFrameworkEvent c d,
      fact source "Anderer Rhythmus, Form oder Verfahren für diese Information ist nach Art. 248 § 10 wirksam vereinbart" alternated,
      fact source "Die tatsächlich erfolgte Mitteilung erreicht den Nutzer mit den dafür rechtlich maßgeblichen Zahlungsdaten" contents]
    | .article248Section10Recipient alternated contents execution assigned => .all [framework c.ownService source,
      .check "Veränderte Rahmenunterrichtung betrifft den Zahlungsempfänger und seinen beim Vorgang beteiligten Anbieter"
        (c.claimant == c.payment.order.payment.payee && c.recipient == c.payment.recipientProvider),
      execution.observed c.ownService.contract.asOf "Ausführung genau dieses Zahlungsvorgangs aus Empfängersicht ist nachgewiesen" source,
      chronology source ([d.charged.event,execution.event,i.reached.event] ++ c.basisEvents),
      ordered execution.event i.reached.event i.afterPrerequisiteAtSharedMark
        "Unterrichtung nach Art. 248 § 10 zu § 8 erfolgt nach der konkret nachgewiesenen Ausführung" source,
      fact source "Zahlungsausführung und die Informationsposition beziehen sich auf denselben konkreten Empfängervorgang" assigned,
      fact source "Andere Form, Verfahren oder Rhythmus sind für die Empfängerinformationen nach Art. 248 § 10 wirksam vereinbart" alternated,
      fact source "Mitteilung an den Empfänger erfüllt die vereinbarten und gesetzlich verbleibenden Inhalte" contents]
    | .article248Section14 contents => .all [
      addressedToPayer,
      (match c.ownService.agreement with
      | .single p verified => .all [.check "Die isolierte Zahlungsdienstevereinbarung erfasst exakt diesen Vorgang" (p == c.payment.order.payment.id),
        fact source "Die konkret bezeichnete Vereinbarung ist die Einzelzahlung" verified]
      | .framework _ | .other => .bottom
      | .unknown => gap source "Einzelzahlungsvertrag für die Information nach Art. 248 § 14"
      | .disputed => fact source "Rechtsnatur des einmaligen Zahlungsdienstes streitig" .disputed),
      i.afterReceipt c i.receiptWhenRequired,
      fact source "Die gesetzlich einschlägigen Inhalte des Art. 248 § 14 EGBGB betreffen genau diesen Zugang und Vorgang" contents]
    | .onlyArticle248Section11 interpreted =>
      fact source "Die im Gesetzesverweis nicht ausdrücklich genannte Kleinbetragsunterrichtung führt nach der gesondert belegten Einordnung dennoch zum Fristbeginn" interpreted
    | .other checked =>
      if checked == .yes then .deny (fact source "Diese Information löst die gesetzliche Frist ausdrücklich nicht aus" checked)
      else if checked == .disputed then fact source "Qualifikation des konkreten Informationsinhalts streitig" checked
      else gap source "Bedeutung dieser Information für die gesetzliche Fristauslösung"
    | .unknown => gap source "Einschlägiger Rechtsweg der tatsächlich erfolgten Zahlungsinformation"
    | .disputed => fact source "Rechtlich einschlägige Unterrichtung ist streitig" .disputed]

inductive InformationReview where
  | firstValid (information : ProviderInformation) (noEarlierQualifyingInformation : Evidence)
  | noneThroughAssessment (reviewCompleteForThisProviderAndPayment : Evidence)
  | unknown | disputed
  deriving Repr

def InformationReview.withStart (r : InformationReview) (d : Debit) (c : Case) (answer : Option Date → Guard) : Guard :=
  let source := c.clockSource
  .all [d.bound c,
    match r with
    | .firstValid i first =>
      let valid := i.qualifies d c
      if valid.established false then gap source "Der vorgelegte Informationsvorgang ist nicht fristauslösend. Eine andere einschlägige Unterrichtung bleibt zu prüfen."
      else if !valid.established then valid
      else if first == .no then gap source "Die zuerst wirksame frühere Unterrichtung ist für die Fristberechnung noch eigenständig festzustellen"
      else .all [valid,
        fact source "Die belegte Unterrichtung ist die erste wirksame Unterrichtung des zuständigen Anbieters für diesen Vorgang" first,
        d.charged.localTime.checked "Kalenderdatum der tatsächlichen Belastung" [source] fun charged =>
          i.reached.localTime.checked "Kalenderdatum der ersten maßgeblichen Unterrichtung" [source] fun informed =>
            answer (some (if compare charged.day informed.day == .lt then informed.day else charged.day))]
    | .noneThroughAssessment known => .all [fact source "Vollständig bewertete Informationen dieses Anbieters enthalten bis zur Prüfung keine einschlägige vollständige Unterrichtung" known,
      answer none]
    | .unknown => gap source "Erste nach Art. 248 §§ 7, 10 oder § 14 relevante Unterrichtung durch den zutreffenden Anbieter"
    | .disputed => fact source "Fristauslösende Unterrichtung oder ihre Zeit ist streitig" .disputed]

inductive DayAdjustment where
  | weekdayExtension (legalPlace : String) (data : Deadlines.Holidays)
  | noPostponement (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

inductive Clock where
  | statutory (information : InformationReview) (adjustment : DayAdjustment)
  | differentPeriod (clause : PaymentTermsMandatory.Clause) (legallyDeterminedLastDay : Datum Date)
      (thisEndFollowsFromOperativeClauseForThisClaim : Evidence)
  | unknown | disputed
  deriving Repr

private def Clock.withRaw (p : Clock) (d : Debit) (c : Case) (answer : Option Date → Guard) : Guard :=
  let source := c.clockSource
  match p with
  | .statutory disclosure _ => disclosure.withStart d c fun
    | none => answer none
    | some firstDay =>
      match Deadlines.periodEnd firstDay .event (.months 13) with
      | .ok ending => answer (some ending.lastDay)
      | .error _ => gap source "Ende der 13-Kalendermonatsfrist im unterstützten örtlichen Kalender"
  | .differentPeriod clause day interpreted => .all [
    d.bound c,
    .check "Vertragliche Friständerung zielt auf den genau anwendbaren Absatz und diese Zahlungsposition"
      (clause.target.paragraph == some (match c.recipients with | .ordinary _ => 2 | .throughInitiator .. => 4)),
    clause.professionalCanChangePeriod (c.payment.territoryFor c.ownService),
    chronology source ([c.ownService.contract.concluded,d.charged.event,clause.agreed] ++ c.basisEvents),
    fact source "Konkret wirksame Abrede ersetzt die gesetzlichen Fristvorgaben für diese Position und trägt den rechtlich berechneten letzten Tag" interpreted,
    day.checked "Nach der konkreten Änderungsabrede rechtsverbindlicher letzter Tag" [source] fun endDay => answer (some endDay)]
  | .unknown => gap source "Für genau diesen Nutzer, Zahlungsvorgang und Anspruch geltende Fristvorgabe"
  | .disputed => fact source "Anwendbare Anzeigefrist oder Fristabrede streitig" .disputed

private def Clock.withAdjusted (p : Clock) (source : String) (day : Date) (answer : Date → Guard) : Guard :=
  match p with
  | .statutory _ adjustment =>
    match adjustment with
    | .weekdayExtension place data =>
      match (Deadlines.firstWorkday data place day 7).final with
      | .ok lastDay => answer lastDay
      | .error _ => gap source "Maßgeblicher Ort und gesetzliche Verschiebung des Anzeigefristendes nach § 193"
    | .noPostponement known => .all [fact source "Keine gesetzliche Verschiebung des letzten Kalendertags für die konkrete Erklärung" known,answer day]
    | .unknown => gap source "Mögliche Verschiebung nach § 193 für diese Anzeige"
    | .disputed => fact source "Maßgebliche Verschiebung des Anzeigeendes streitig" .disputed
  | _ => answer day

def Clock.withFinalDay (p : Clock) (d : Debit) (c : Case) (result : Option Date → Guard) : Guard :=
  p.withRaw d c fun
    | none => result none
    | some ordinary => p.withAdjusted c.clockSource ordinary (result ∘ some)

private def Clock.relatedEvents (p : Clock) (c : Case) : List PerformanceBreach.Occurrence :=
  match p with
  | .statutory (.firstValid i _) _ =>
    if i.provider == c.recipient && i.addressedUser == c.claimant && (i.subject.matches c.payment c.clockSource).established then
      [i.reached.event]
    else []
  | .differentPeriod clause _ _ =>
    if clause.scope == c.ownService.scope && clause.payment == c.payment.order.payment.id then [clause.agreed] else []
  | _ => []

private def Clock.noticeAt (p : Clock) (source : String) (ordinary : Option Date) (notice : Moment) : Guard :=
  match ordinary with
  | none => fact source "Eine feststehende noch nicht begonnene Erhaltungsfrist ist für diese Meldung nicht abgelaufen" .yes
  | some day =>
    if notice.noLaterThan (lastMoment day) then .top
    else p.withAdjusted source day fun latest =>
      .check "Die Meldung ging spätestens am maßgeblichen letzten Kalendertag tatsächlich beim richtigen Anbieter zu"
        (notice.noLaterThan (lastMoment latest))

structure NoticeFile where
  received : List UserNotice
  completeThrough : Datum Moment
  theseAreAllNoticesThroughThatMark : Evidence := .unknown
  deriving Repr

private def NoticeFile.events (f : NoticeFile) (c : Case) : List PerformanceBreach.Occurrence :=
  (f.received.filter fun n => (n.subject.matches c.payment c.clockSource).established && n.notifiesForUser == c.claimant &&
    n.partyActuallyReached == c.recipient && n.legallyReceivedByThatParty == .yes &&
    n.received.event.atTime ≤ c.ownService.contract.asOf).map (·.received.event)

def NoticeFile.timely (f : NoticeFile) (d : Debit) (c : Case) (p : Clock) : Guard :=
  let source := c.barSource
  let coherent := chronology source ([c.ownService.contract.concluded,d.charged.event] ++ c.basisEvents ++
    p.relatedEvents c ++ f.events c)
  if !coherent.established then coherent else
    let anyBefore := fun clock => .any (f.received.map fun m =>
      let bound := m.entersFile c source
      if !bound.established then bound else
        .all [bound,m.received.localTime.checked "Zeitpunkt des konkreten Anzeigezugangs" [source] (p.noticeAt source clock)])
    let earlier := match p with
      | .statutory _ _ => .all [d.bound c,
        d.charged.localTime.checked "Tag der Belastung und frühester gesetzlicher Beginn" [source] fun charged =>
          match Deadlines.periodEnd charged.day .event (.months 13) with
          | .ok ending => anyBefore (some ending.lastDay)
          | .error _ => gap source "Frühestes gesetzliches Fristende der konkret betroffenen Zahlung"]
      | _ => .bottom
    if earlier.established then earlier else p.withRaw d c anyBefore

private def NoticeFile.completeBy (f : NoticeFile) (c : Case) (day : Date) : Guard := .all [
  fact c.barSource "Tatsächlich alle Meldungen des geschuldeten Empfängers bis zum bezeichneten Kalenderzeitpunkt erfasst"
    f.theseAreAllNoticesThroughThatMark,
  f.completeThrough.checked "Vollständigkeitszeitpunkt der Anzeigenakte des gesetzlich richtigen Empfängers" [c.barSource] fun through =>
    .check "Akte reicht bis zum rechtlich maßgeblichen Ende und wird zum feststehenden Zeitpunkt ausgewertet"
      ((lastMoment day).noLaterThan through && through.noLaterThan c.ownService.evaluated)]

def NoticeFile.timeBarArises (f : NoticeFile) (d : Debit) (c : Case) (p : Clock) : Guard :=
  let correctNotice := f.timely d c p
  if correctNotice.established then .deny correctNotice else
    p.withRaw d c fun
      | none => .bottom
      | some ordinary =>
        if c.ownService.evaluated.noLaterThan (lastMoment ordinary) then
          .check "Beim Bewertungszeitpunkt ist nicht einmal der frühestmögliche letzte Tag abgelaufen" false
        else p.withAdjusted c.barSource ordinary fun day => .all [
          .check "Der rechtlich maßgebliche letzte Tag ist beim Bewertungszeitpunkt tatsächlich abgelaufen"
            (!(c.ownService.evaluated.noLaterThan (lastMoment day))),
          f.completeBy c day,.deny correctNotice]

inductive ClaimPosition where
  | primary (law : PaidBusinessManagement.RuleSection) (withinSection675zSentenceOne : Evidence)
  | otherLiabilityClaim (law : PaidBusinessManagement.RuleSection) (differentFromSection675zSentenceOne : Evidence)
  | liabilityDefence (law : PaidBusinessManagement.RuleSection) (actualDefenceUnderThisProvision : Evidence)
  | otherClaim (independentBasis : String) (differentFromSection675zSentenceOne : Evidence)
  | separateDefence (legalBasis : String) (differentFromSection675zSentenceOne : Evidence)
  deriving Repr

def liabilitySubchapter : PaidBusinessManagement.RuleSection → Bool
  | .payment675 suffix => 'u' ≤ suffix && suffix ≤ 'z'
  | .payment676 none => true
  | .payment676 (some suffix) => 'a' ≤ suffix && suffix ≤ 'c'
  | _ => false

structure ClaimedPosition where
  id : String
  subject : ComponentReference
  claimant : String
  opponent : String
  position : ClaimPosition
  specificallyRegardingThisErrorsEffects : Evidence := .unknown
  deriving Repr

def ClaimedPosition.bound (j : ClaimedPosition) (c : Case) (source : String) : Guard := .all [
  c.bound source,j.subject.matches c.payment source,
  .check "Beantragte Rechtsfolge ist als konkrete Forderung oder Einwendung des betroffenen Nutzers gegen einen bezeichneten Gegner identifiziert"
    (!j.id.isEmpty && j.claimant == c.claimant && !j.opponent.isEmpty),
  fact source "Rechtsposition steht im konkreten rechtlichen Zusammenhang mit diesem nicht autorisierten oder fehlerhaft ausgeführten Zahlungsvorgang"
    j.specificallyRegardingThisErrorsEffects]

def ClaimedPosition.primaryBar (j : ClaimedPosition) (c : Case) (d : Debit) (f : NoticeFile) (p : Clock) : Guard := .all [
  j.bound c c.barSource,
  .check "Der gesetzliche Primärausschluss richtet sich auf Ansprüche und Einwendungen gegenüber dem jeweils zuständigen eigenen Dienstleister"
    (j.opponent == c.recipient),
  (match j.position with
  | .primary statute known => .all [
    .check "Bezeichnete Hauptforderung ist eine der in § 675z Satz 1 genannten Rechtspositionen"
      (match statute with | .payment675 'u' | .payment675 'y' => true | _ => false),
    fact c.barSource "Genau diese Forderung oder Einwendung fällt in den abschließenden Bereich der bezeichneten Hauptansprüche" known]
  | .liabilityDefence statute known => .all [
    .check "Diese Einwendung wird nach einer konkreten Vorschrift des Unterkapitels Haftung erhoben"
      (liabilitySubchapter statute),
    fact c.barSource "Die konkret bezeichnete Einwendung ist für diesen Vorgang eine solche des Haftungsunterkapitels" known]
  | _ => .bottom),
  f.timeBarArises d c p]

private def ClaimedPosition.external (j : ClaimedPosition) (c : Case) (allowDefence : Bool) (source : String) : Guard := .all [
  j.bound c source,
  (match j.position with
  | .otherLiabilityClaim statute verified => .all [
    .check "Weitere gesetzliche Anspruchsgrundlage steht im Haftungsunterkapitel" (liabilitySubchapter statute),
    fact source "Weitergehender Anspruch liegt rechtlich außerhalb von § 675z Satz 1" verified]
  | .liabilityDefence statute verified => .all [
    .check "Bezeichnete Einwendung des Haftungsunterkapitels fällt unter die besondere erweiterte Reichweite"
      (allowDefence && liabilitySubchapter statute),
    fact source "Einwendung gehört in dieser Prüfung zu den von der zusätzlichen Erhaltung erfassten Positionen außerhalb des § 675z Satz 1" verified]
  | .otherClaim id verified => .all [.check "Eigenständige rechtliche Anspruchsgrundlage ist bezeichnet" !id.isEmpty,
    fact source "Weitergehender Anspruch liegt rechtlich außerhalb von § 675z Satz 1" verified]
  | .separateDefence id verified => .all [.check "Bezeichnete andere Einwendung fällt unter die zu prüfende besondere Reichweite"
      (allowDefence && !id.isEmpty),fact source "Diese weitere Einwendung liegt im bezeichneten Bereich außerhalb von § 675z Satz 1" verified]
  | .primary _ _ => .bottom),
  match c.recipients with
  | .ordinary _ => .check "Gegner des weiteren Anspruchs ist der eigene Zahlungsdienstleister" (j.opponent == c.recipient)
  | .throughInitiator initiator _ _ =>
    .check "Gegner des weiteren Anspruchs ist genau der zuständige Kontoführer oder der tatsächlich beteiligte Auslösedienst"
      (j.opponent == c.recipient || j.opponent == initiator)]

def ClaimedPosition.independentInitiationPreserved (j : ClaimedPosition) (c : Case) (d : Debit) (f : NoticeFile) (p : Clock) : Guard := .all [
  j.external c true preservationSource,
  (match c.recipients with
  | .throughInitiator initiator _ _ => .check "Schutzwirkung der Bankanzeige erstreckt sich auf den konkret beteiligten Auslösedienst"
      (j.opponent == initiator)
  | _ => .bottom),
  f.timely d c p]

structure Prevention where
  claim : String
  subject : ComponentReference
  affectedUser : String
  obstacle : String
  legallyRelevantDeadline : Datum Date
  preventedMeetingExactlyThisDeadline : Evidence := .unknown
  withoutFaultOfThisUser : Evidence := .unknown
  deriving Repr

def Prevention.bound (a : Prevention) (j : ClaimedPosition) (c : Case) (source : String) (ending : Date) : Guard :=
  if a.claim != j.id || a.affectedUser != j.claimant || a.obstacle.isEmpty then
    gap source "Kausales Hindernis muss für genau diesen Nutzer und Anspruch geprüft werden"
  else .all [a.subject.matches c.payment source,
    a.legallyRelevantDeadline.checked "Rechtlich zugeordnetes Fristende des beim Hindernis geprüften Anspruchs" [source] fun known =>
      if known != ending then gap source "Hindernis wurde an einer anderen Fristgrenze geprüft"
      else .all [
        fact source "Das konkret belegte Hindernis hat die Einhaltung gerade dieser Frist verhindert" a.preventedMeetingExactlyThisDeadline,
        fact source "Der konkrete Zahlungsdienstnutzer war ohne eigenes Verschulden verhindert" a.withoutFaultOfThisUser]]

inductive PreventionReview where
  | matched (record : Prevention)
  | noneForThisClaimAndDeadline (affirmativelyReviewed : Evidence)
  | unknown | disputed
  deriving Repr

def PreventionReview.establishes (a : PreventionReview) (j : ClaimedPosition) (c : Case) (source : String) (ending : Date) : Guard :=
  match a with
  | .matched record => record.bound j c source ending
  | .noneForThisClaimAndDeadline known =>
    if known == .yes then .deny (fact source "Für diese Frist und Anspruchsposition ist schuldlose Verhinderung positiv ausgeschlossen" known)
    else if known == .disputed then fact source "Schuldlose Verhinderung streitig" known
    else gap source "Schuldlose Verhinderung ist für diese Frist und Forderung noch nicht vollständig geklärt"
  | .unknown => gap source "Kausalität und Verschulden einer möglichen Verhinderung in genau diesem Fall"
  | .disputed => fact source "Schuldlose Verhinderung ist für diese Anspruchsposition streitig" .disputed

def ClaimedPosition.independentSurvivesPrevention (j : ClaimedPosition) (c : Case) (d : Debit) (f : NoticeFile)
    (p : Clock) (a : Prevention) : Guard :=
  let source := match c.recipients with | .ordinary _ => ordinaryExceptionSource | .throughInitiator .. => initiationExceptionSource
  .all [j.external c false source,f.timeBarArises d c p,
    p.withFinalDay d c fun | none => .bottom | some date => a.bound j c source date]

def ClaimedPosition.independentTimeBar (j : ClaimedPosition) (c : Case) (d : Debit) (f : NoticeFile)
    (p : Clock) (a : PreventionReview) : Guard :=
  let source := match c.recipients with | .ordinary _ => ordinaryExceptionSource | .throughInitiator .. => initiationExceptionSource
  .all [j.external c (match c.recipients with | .ordinary _ => false | .throughInitiator .. => true) source,
    f.timeBarArises d c p,
    (match j.position with
    | .separateDefence _ _ | .liabilityDefence _ _ => .top
    | _ => p.withFinalDay d c fun | none => .bottom | some date => .deny (a.establishes j c source date))]

end GermanLegalLean.BGB.PaymentErrorNotifications
