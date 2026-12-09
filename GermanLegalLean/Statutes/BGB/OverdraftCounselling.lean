import GermanLegalLean.Statutes.BGB.ConsumerOverdraft
import GermanLegalLean.Statutes.BGB.ConsumerLoanForbearance
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.OverdraftCounselling

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerOverdraft (AccountRef Application)

abbrev usageSource := "bgb.504a.1.1.offer-after-six-months-above-seventy-five-percent"
abbrev quarterSource := "bgb.504a.1.2.quarterly-statement-measurement-time"
abbrev offerFormSource := "bgb.504a.1.3.text-form-and-usual-channel"
abbrev offerRecordSource := "bgb.504a.1.4.document-the-offer"
abbrev counselSource := "bgb.504a.2.1.counselling-on-acceptance"
abbrev debtServicesSource := "bgb.504a.2.1.point-to-statutory-debt-counselling"
abbrev personalSource := "bgb.504a.2.2.personal-conversation"
abbrev remoteSource := "bgb.504a.2.3.remote-communication-allowed"
abbrev counselRecordSource := "bgb.504a.2.4.record-place-and-time"
abbrev repeatSource := "bgb.504a.3.1.repeat-upon-renewed-conditions"
abbrev optOutSource := "bgb.504a.3.2.express-opt-out"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure UseWindow where
  reference : AccountRef
  began : Moment
  measuredThrough : Moment
  startMode : Deadlines.StartBasis
  uninterruptedActualUse : Evidence := .unknown
  measurementIsLegallyCommensurate : Evidence := .unknown
  averageCoversRelevantSixMonths : Evidence := .unknown
  fullSixMonthsAtLastDay : Evidence := .unknown
  averageNumerator : Nat
  averageDenominator : Nat
  deriving Repr

def UseWindow.sixMonthsLastDay (w : UseWindow) : Option Deadlines.Date :=
  match Deadlines.periodEnd w.began.day w.startMode (.months 6) with
  | .ok value => some value.lastDay
  | .error _ => none

def UseWindow.duration (w : UseWindow) : Guard :=
  match w.sixMonthsLastDay with
  | none => fact usageSource "Rechtlich eingeordneter Fristanfang für die sechs Kalendermonate fehlt" .unknown
  | some last =>
    match compare w.measuredThrough.day last with
    | .gt => .check "Sechs Kalendermonate der konkreten Nutzung sind bis zum Prüfzeitpunkt verstrichen" true
    | .lt => .check "Sechs Kalendermonate sind bis zum konkreten Prüfzeitpunkt noch nicht verstrichen" false
    | .eq => fact usageSource "Bei Prüfung am rechnerisch letzten Tag sind sechs Monate rechtlich vollendet"
        w.fullSixMonthsAtLastDay

def UseWindow.aboveThreshold (w : UseWindow) (limit : Nat) : Bool :=
  75 * limit * w.averageDenominator < 100 * w.averageNumerator

def UseWindow.threshold (w : UseWindow) (a : ConsumerOverdraft.Arrangement) (atTime : Moment) : Guard :=
  if w.reference != a.reference || !ConsumerOverdraft.sameMoment w.measuredThrough atTime then
    fact usageSource "Nutzungsakte ist nicht dem konkreten Konto und Messzeitpunkt zugeordnet" .unknown
  else .all [
    fact usageSource "Inanspruchnahme während des bezeichneten Zeitraums war ununterbrochen" w.uninterruptedActualUse,
    (match a.granted.when? with
     | some granted => .check "Beurteilter Nutzungsbeginn folgt aus derselben zuvor eingeräumten Überziehung"
        (granted.noLaterThan w.began)
     | none => fact usageSource "Maßgeblicher Beginn der eingeräumten Überziehung ist offen" .unknown),
    .check "Inanspruchnahmezeitraum ist chronologisch geordnet" (w.began.noLaterThan w.measuredThrough),
    w.duration,
    fact usageSource "Durchschnitt und der für diesen Zeitraum maßgebliche vereinbarte Höchstbetrag sind rechtlich zugeordnet"
      w.measurementIsLegallyCommensurate,
    fact usageSource "Der bezeugte Durchschnitt ist für den maßgeblichen Sechsmonatszeitraum berechnet"
      w.averageCoversRelevantSixMonths,
    (if w.measurementIsLegallyCommensurate == .yes && w.averageCoversRelevantSixMonths == .yes then .all [
      .check "Durchschnitt und Kreditrahmen sind in derselben Einheit bestimmt"
        (0 < w.averageDenominator && 0 < a.limit),
      .check "Belegter Durchschnitt übersteigt 75 Prozent des Höchstbetrags" (w.aboveThreshold a.limit)]
     else .top)]

structure QuarterlyStatement where
  reference : AccountRef
  statement : String
  closed : Observation
  effectivelyThisQuarterlyClosing : Evidence := .unknown
  deriving Repr

inductive AssessmentTiming where
  | withoutQuarterlyClosing (confirmed : Evidence)
  | atQuarterlyClosing (record : QuarterlyStatement)
  | unresolved | disputed
  deriving Repr

def AssessmentTiming.availableAt (t : AssessmentTiming) (a : Application) (atTime : Moment) : Guard :=
  match t with
  | .withoutQuarterlyClosing confirmed => fact quarterSource
      "Für dieses Konto erfolgt der Rechnungsabschluss nachweislich nicht vierteljährlich" confirmed
  | .atQuarterlyClosing q =>
    if q.reference != a.reference then fact quarterSource "Rechnungsabschluss gehört zu einem anderen Konto oder Darlehen" .unknown
    else .all [
      .check "Rechnungsabschluss ist konkret bezeichnet" !q.statement.isEmpty,
      q.closed.seen a.asOf "Jeweiliger Rechnungsabschluss liegt tatsächlich vor" [quarterSource],
      if q.effectivelyThisQuarterlyClosing != .yes then
        fact quarterSource "Der maßgebliche vierteljährliche Rechnungsabschluss bleibt für den Prüfzeitpunkt offen"
          (if q.effectivelyThisQuarterlyClosing == .disputed then .disputed else .unknown)
      else match q.closed.when? with
        | some closedAt => .check "Nutzungsmerkmale sind genau zum maßgeblichen Rechnungsabschluss bewertet"
            (ConsumerOverdraft.sameMoment closedAt atTime)
        | none => fact quarterSource "Zeitpunkt des maßgeblichen Rechnungsabschlusses bleibt offen" .unknown]
  | .unresolved => fact quarterSource "Vierteljährliche Rechnungsabschlüsse sind für dieses Konto nicht beurteilt" .unknown
  | .disputed => fact quarterSource "Vierteljährliche Rechnungsabschlüsse sind widersprüchlich belegt" .disputed

structure CorrespondingTrigger where
  reference : AccountRef
  measured : Moment
  analogousTriggerEstablished : Evidence := .unknown
  deriving Repr

inductive UsageBasis where
  | granted (usage : UseWindow)
  | section505 (trigger : CorrespondingTrigger)
  | unresolved | disputed
  deriving Repr

structure TriggerRecord where
  reference : AccountRef
  id : String
  checkedAt : Moment
  timing : AssessmentTiming
  basis : UsageBasis
  deriving Repr

def TriggerRecord.scope (r : TriggerRecord) (a : Application) : Guard := .all [
  a.scope r.reference r.checkedAt .counselling usageSource,
  .check "Genauer Beratungsauslöser hat eine eigene Aktenkennung" !r.id.isEmpty,
  r.timing.availableAt a r.checkedAt,
  match a, r.basis with
  | .granted terms, .granted used => used.threshold terms r.checkedAt
  | .section505 _, .section505 proof =>
    if proof.reference != r.reference || !ConsumerOverdraft.sameMoment proof.measured r.checkedAt then
      fact usageSource "Entsprechender Auslöser ist für anderes Konto, andere Parteien oder andere Zeit belegt" .unknown
    else fact usageSource "Die regelmäßig geduldete Überziehung erfüllt den entsprechend beurteilten Angebotstatbestand"
      proof.analogousTriggerEstablished
  | _, .unresolved => fact usageSource "Maßgeblicher Nachweis der Überziehungsnutzung bleibt offen" .unknown
  | _, .disputed => fact usageSource "Maßgeblicher Nachweis der Überziehungsnutzung ist widersprüchlich" .disputed
  | _, _ => fact usageSource "Nutzungsbeleg betrifft eine andere rechtliche Art der Überziehung" .unknown]

structure AdviceOffer where
  reference : AccountRef
  trigger : String
  offer : String
  issuer : String
  recipient : String
  received : Observation
  form : Form.DeclarationFacts
  customaryContactChannel : Evidence := .unknown
  actualCounsellingOffer : Evidence := .unknown
  afterTriggerAtSharedTime : Evidence := .unknown
  documented : Evidence := .unknown
  deriving Repr

def AdviceOffer.occurred (o : AdviceOffer) (t : TriggerRecord) (a : Application) : Guard :=
  if o.reference != t.reference || o.trigger != t.id then
    fact offerFormSource "Beratungsangebot ist dem konkreten Konto und Auslöser nicht zugeordnet" .unknown
  else .all [
    .check "Konkretes Angebot stammt vom zuständigen Darlehensgeber für genau diesen Darlehensnehmer"
      (!o.offer.isEmpty && o.issuer == t.reference.loan.lender && o.recipient == t.reference.loan.borrower),
    o.received.seen a.asOf "Beratungsangebot wurde dem Darlehensnehmer tatsächlich unterbreitet" [offerFormSource],
    fact offerFormSource "Inhalt der konkreten Erklärung ist ein Angebot der Beratung über diese Überziehung"
      o.actualCounsellingOffer,
    match o.received.when? with
    | some received => ConsumerOverdraft.precedes t.checkedAt received offerFormSource
        "Beratungsangebot folgt auf den beurteilten Angebotstatbestand" o.afterTriggerAtSharedTime
    | none => fact offerFormSource "Zeit des Beratungsangebots bleibt offen" .unknown]

def AdviceOffer.formSatisfied (o : AdviceOffer) (t : TriggerRecord) (a : Application) : Guard := .all [
  t.scope a, o.occurred t a,
  Form.textForm {declarations := .single o.form},
  fact offerFormSource "Genutzt wird der für den Kontakt mit genau diesem Darlehensnehmer übliche Kommunikationsweg"
    o.customaryContactChannel]

def AdviceOffer.recordSatisfied (o : AdviceOffer) (t : TriggerRecord) (a : Application) : Guard := .all [
  t.scope a, o.occurred t a,
  fact offerRecordSource "Das konkret unterbreitete Beratungsangebot ist dokumentiert" o.documented]

structure Response where
  reference : AccountRef
  offer : String
  borrower : String
  addressedTo : String
  returned : Observation
  accepts : Evidence := .unknown
  responseAfterOfferAtSharedTime : Evidence := .unknown
  deriving Repr

def Response.acceptance (r : Response) (o : AdviceOffer) (asOf : Moment) (source : String) : Guard :=
  if r.reference != o.reference || r.offer != o.offer || r.borrower != o.recipient || r.addressedTo != o.issuer then
    fact source "Reaktion ist nicht dem konkreten Angebot oder seinen Beteiligten zugeordnet" .unknown
  else .all [
    r.returned.seen asOf "Reaktion des Darlehensnehmers ist tatsächlich zugegangen" [source],
    (match o.received.when?, r.returned.when? with
    | some offered, some replied => ConsumerOverdraft.precedes offered replied source
        "Reaktion erfolgt nach dem bezeugten Angebot" r.responseAfterOfferAtSharedTime
    | _, _ => fact source "Reihenfolge der Angebotsunterbreitung und Reaktion ist offen" .unknown),
    fact source "Darlehensnehmer hat gerade dieses Beratungsangebot angenommen" r.accepts]

inductive ConversationMethod where
  | present | personalRemote (actualInteractiveConversation : Evidence)
  | asynchronous | unknown | disputed
  deriving Repr

def ConversationMethod.personal : ConversationMethod → Guard
  | .present => fact personalSource "Beratung ist ein persönliches Gespräch im Beisein der Beteiligten" .yes
  | .personalRemote verified => fact remoteSource "Das Fernkommunikationsmittel ermöglicht ein tatsächlich persönliches Gespräch" verified
  | .asynchronous => fact personalSource "Die konkrete Kommunikation ist lediglich asynchron ohne persönliches Gespräch" .no
  | .unknown => fact personalSource "Form des persönlichen Beratungsgesprächs bleibt offen" .unknown
  | .disputed => fact personalSource "Form des persönlichen Beratungsgesprächs ist widersprüchlich" .disputed

inductive CounsellingPointer where
  | statutoryServices (adequatelyPointedOut : Evidence)
  | namedProvider (status : ConsumerLoanForbearance.CounsellingProvider) (adequatelyIdentified : Evidence)
  | absent | unknown | disputed
  deriving Repr

def CounsellingPointer.guard : CounsellingPointer → Guard
  | .statutoryServices confirmed => fact debtServicesSource
      "Darlehensnehmer wird auf Schuldnerberatungsdienste nach SchuBerDG hingewiesen" confirmed
  | .namedProvider status confirmed => .all [
     status.guard, fact debtServicesSource "Der Verbraucher wurde auf diese gesetzliche Beratungsstelle hingewiesen" confirmed]
  | .absent => fact debtServicesSource "Hinweis auf Schuldnerberatungsdienste nach SchuBerDG fehlt ausdrücklich" .no
  | .unknown => fact debtServicesSource "Hinweis auf Schuldnerberatungsdienste nach SchuBerDG ist offen" .unknown
  | .disputed => fact debtServicesSource "Hinweis auf Schuldnerberatungsdienste nach SchuBerDG ist streitig" .disputed

structure Conversation where
  reference : AccountRef
  relatedOffer : String
  id : String
  borrower : String
  lender : String
  held : Observation
  method : ConversationMethod
  alternativesExplained : Evidence := .unknown
  consequencesExplained : Evidence := .unknown
  services : CounsellingPointer := .unknown
  occurredAfterAcceptanceAtSharedTime : Evidence := .unknown
  placeRecorded : Evidence := .unknown
  timeRecorded : Evidence := .unknown
  deriving Repr

def Conversation.scope (c : Conversation) (o : AdviceOffer) (r : Response) (a : Application) : Guard :=
  if c.reference != o.reference || c.relatedOffer != o.offer then
    fact counselSource "Gespräch betrifft ein anderes Angebot oder Konto" .unknown
  else .all [
    .check "Gespräch, Darlehensgeber und Darlehensnehmer sind bezeichnet"
      (!c.id.isEmpty && c.borrower == o.recipient && c.lender == o.issuer),
    r.acceptance o a.asOf counselSource,
    c.held.seen a.asOf "Genau dieses Beratungsgespräch wurde tatsächlich geführt" [counselSource],
    match r.returned.when?, c.held.when? with
    | some accepted, some held => ConsumerOverdraft.precedes accepted held counselSource
      "Beratungsgespräch folgt auf die Annahme des konkreten Angebots" c.occurredAfterAcceptanceAtSharedTime
    | _, _ => fact counselSource "Zeitliche Verbindung zwischen Annahme und Beratung ist offen" .unknown]

def Conversation.contentSatisfied (c : Conversation) : Guard := .all [
  fact counselSource "Beratung behandelt mögliche kostengünstige Alternativen zur Überziehung" c.alternativesExplained,
  fact counselSource "Beratung behandelt mögliche Konsequenzen der weiteren Kontoüberziehung" c.consequencesExplained,
  c.services.guard]

def Conversation.recorded (c : Conversation) : Guard := .all [
  fact counselRecordSource "Der rechtlich relevante Ort des Beratungsgesprächs wurde dokumentiert" c.placeRecorded,
  fact counselRecordSource "Die Zeit des tatsächlich geführten Beratungsgesprächs wurde dokumentiert" c.timeRecorded]

structure EarlierOffer where
  reference : AccountRef
  offer : AdviceOffer
  lawfullyOfferedUnderThisRule : Evidence := .unknown
  noAcceptanceUntilRenewedTrigger : Evidence := .unknown
  deriving Repr

def EarlierOffer.earlier (e : EarlierOffer) (t : TriggerRecord) : Guard :=
  if e.reference != t.reference || e.offer.reference != t.reference then
    fact repeatSource "Früheres Angebot gehört zu anderer Überziehung oder anderen Parteien" .unknown
  else .all [
    .check "Früheres Angebot betrifft einen eigenen früheren Beratungsauslöser"
      (!e.offer.offer.isEmpty && !e.offer.trigger.isEmpty && e.offer.trigger != t.id &&
        e.offer.issuer == t.reference.loan.lender && e.offer.recipient == t.reference.loan.borrower),
    e.offer.received.seen t.checkedAt "Früheres Beratungsangebot wurde tatsächlich unterbreitet" [repeatSource],
    (match e.offer.received.when? with
     | some received => ConsumerOverdraft.precedes received t.checkedAt repeatSource
         "Frühere Beratung wurde vor diesem erneuten Anlass angeboten"
     | none => fact repeatSource "Zeitlicher Bezug des früheren Angebots ist offen" .unknown),
    fact repeatSource "Der bezeugte frühere Vorgang war für dieses Konto ein gesetzliches Beratungsangebot"
      e.lawfullyOfferedUnderThisRule]

structure AlternativeProduct where
  reference : AccountRef
  earlierOffer : String
  assessedAt : Moment
  aSuitableCheaperProductWasAgreed : Evidence := .unknown
  deriving Repr

def AlternativeProduct.check (p : AlternativeProduct) (o : EarlierOffer) (t : TriggerRecord) : Guard :=
  if p.reference != t.reference || p.earlierOffer != o.offer.offer ||
      !ConsumerOverdraft.sameMoment p.assessedAt t.checkedAt then
    fact repeatSource "Abschlussbeleg betrifft ein anderes Beratungsangebot, eine andere Überziehung oder Zeit" .unknown
  else fact repeatSource "Bis zum neuen Anlass wurde ein geeignetes kostengünstigeres Finanzprodukt tatsächlich vereinbart"
    p.aSuitableCheaperProductWasAgreed

structure OptOut where
  reference : AccountRef
  borrower : String
  coveredThrough : Moment
  statement : Observation
  expresslyWantsNoFurtherSuchOffers : Evidence := .unknown
  appliesToLaterOfferAtThisTime : Evidence := .unknown
  deriving Repr

def OptOut.check (o : OptOut) (t : TriggerRecord) : Guard :=
  if o.reference != t.reference || o.borrower != t.reference.loan.borrower ||
      !t.checkedAt.noLaterThan o.coveredThrough then
    fact optOutSource "Erklärung ist diesem Konto und konkreten Wiederholungszeitpunkt nicht zugeordnet" .unknown
  else .all [
    o.statement.seen t.checkedAt "Die ausdrückliche Erklärung liegt beim erneuten Anlass vor" [optOutSource],
    fact optOutSource "Darlehensnehmer möchte keine weiteren entsprechenden Angebote" o.expresslyWantsNoFurtherSuchOffers,
    fact optOutSource "Die Erklärung ist für dieses spätere Angebot rechtlich einschlägig"
      o.appliesToLaterOfferAtThisTime]

structure CounsellingFacts where
  application : Application
  trigger : TriggerRecord
  offer : Assessment AdviceOffer := .unknown
  response : Assessment Response := .unknown
  conversation : Assessment Conversation := .unknown
  earlier : Assessment EarlierOffer := .unknown
  product : Assessment AlternativeProduct := .unknown
  optOut : Assessment OptOut := .unknown
  renewedConditions : Evidence := .unknown
  deriving Repr

def CounsellingFacts.offerConditions (f : CounsellingFacts) : Guard := f.trigger.scope f.application

def CounsellingFacts.initialOfferDuty (f : CounsellingFacts) : Guard := .all [
  f.offerConditions,
  .deny (f.earlier.guard usageSource "Ein früheres einschlägiges Beratungsangebot dieses Kontos"
    (·.earlier f.trigger))]

def CounsellingFacts.offerFormSatisfied (f : CounsellingFacts) : Guard :=
  f.offer.guard offerFormSource "Konkretes Beratungsangebot in Textform und auf üblichem Weg"
    (·.formSatisfied f.trigger f.application)

def CounsellingFacts.offerDocumented (f : CounsellingFacts) : Guard :=
  f.offer.guard offerRecordSource "Dokumentation des konkreten Beratungsangebots" (·.recordSatisfied f.trigger f.application)

def CounsellingFacts.counsellingDuty (f : CounsellingFacts) : Guard :=
  f.offer.guard counselSource "Tatsächlich unterbreitetes konkretes Beratungsangebot" (fun o => .all [
    f.offerConditions, o.occurred f.trigger f.application,
    f.response.guard counselSource "Tatsächliche Annahme des Angebots" (·.acceptance o f.application.asOf counselSource)])

def CounsellingFacts.conversationOccurred (f : CounsellingFacts) (extract : Conversation → Guard) : Guard :=
  f.offer.guard counselSource "Tatsächliches Angebot" (fun o =>
    f.response.guard counselSource "Annahme des konkreten Angebots" (fun r =>
      f.conversation.guard counselSource "Tatsächlich geführtes Beratungsgespräch" (fun c =>
        .all [f.offerConditions, o.occurred f.trigger f.application, c.scope o r f.application, extract c])))

def CounsellingFacts.counsellingProvided (f : CounsellingFacts) : Guard :=
  f.conversationOccurred (fun c => .all [c.method.personal, c.contentSatisfied])

def CounsellingFacts.dismissedByOptOut (f : CounsellingFacts) : Guard :=
  match f.application with
  | .section505 _ => .bottom
  | .granted _ => f.optOut.guard optOutSource "Ausdrückliche, für den neuen Anlass fortgeltende Erklärung" (·.check f.trigger)

def CounsellingFacts.repeatDuty (f : CounsellingFacts) : Guard := .all [
  f.offerConditions,
  fact repeatSource "Angebotsvoraussetzungen liegen nach dem früheren Anlass tatsächlich erneut vor" f.renewedConditions,
  f.earlier.guard repeatSource "Früheres zugeordnetes Beratungsangebot" (fun o => .all [
    o.earlier f.trigger,
    .any [fact repeatSource "Bis zum erneuten Anlass hat der Darlehensnehmer das frühere Angebot nachweislich nicht angenommen"
      o.noAcceptanceUntilRenewedTrigger,
      .deny (f.product.guard repeatSource "Abschluss eines einschlägigen geeigneten kostengünstigeren Finanzprodukts"
        (·.check o f.trigger))]]),
  .deny f.dismissedByOptOut]

private def finding (f : CounsellingFacts) (id text : String) (sources : List String) (guard : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"overdraft-counselling-" ++ id, sources, f.application.reference.subject, text, guard,
    if guard.established then atTime else none⟩

def CounsellingFacts.rules (f : CounsellingFacts) : List (Branch String) :=
  let when := f.trigger.checkedAt.tick?
  [finding f "offer-trigger" "Die konkreten Nutzungs- und Zeitvoraussetzungen für ein Beratungsangebot sind festgestellt."
     [usageSource] f.offerConditions when,
   finding f "initial-offer-duty" "Für die erstmalig bezeugte einschlägige Lage ist ein Beratungsangebot zu unterbreiten."
     [usageSource] f.initialOfferDuty when,
   finding f "quarterly-statement-anchor" "Die Nutzung ist bei vierteljährlicher Abrechnung im tatsächlichen Rechnungsabschluss geprüft."
     [quarterSource] (.all [f.offerConditions,
        match f.trigger.timing with
        | .atQuarterlyClosing statement =>
          (AssessmentTiming.atQuarterlyClosing statement).availableAt f.application f.trigger.checkedAt
        | .withoutQuarterlyClosing _ => .bottom
        | .unresolved => fact quarterSource "Abrechnungsmodus bleibt offen" .unknown
        | .disputed => fact quarterSource "Abrechnungsmodus ist widersprüchlich" .disputed]) when,
   finding f "text-form-and-customary-channel" "Das konkrete Angebot erfüllt die Textform und ging auf dem üblichen Kommunikationsweg zu."
     [offerFormSource] f.offerFormSatisfied,
   finding f "offer-documentation" "Der Darlehensgeber hat das konkrete unterbreitete Beratungsangebot dokumentiert."
     [offerRecordSource] f.offerDocumented,
   finding f "counselling-duty-following-acceptance" "Nach Annahme des Angebots muss der Darlehensgeber zu Alternativen und Folgen einer weiteren Überziehung beraten und auf die Schuldnerberatungsdienste hinweisen."
     [counselSource, debtServicesSource] f.counsellingDuty,
   finding f "counselling-content" "Das tatsächlich geführte persönliche Gespräch enthält die gesetzlich bestimmten Beratungsinhalte."
     [counselSource, debtServicesSource, personalSource] f.counsellingProvided,
   finding f "particular-debt-counselling-pointer" "Im Gespräch wurde auf die Schuldnerberatungsdienste nach dem Schuldnerberatungsdienstegesetz hingewiesen."
     [debtServicesSource] (f.conversationOccurred (·.services.guard)),
   finding f "personal-conversation" "Die Beratung erfolgte im konkreten persönlichen Gespräch."
     [personalSource] (f.conversationOccurred (·.method.personal)),
   finding f "personal-remote-conversation" "Das konkrete persönliche Gespräch wurde beachtlich mittels Fernkommunikation geführt."
     [remoteSource, personalSource] (f.conversationOccurred (fun c =>
       match c.method with
       | .personalRemote _ => c.method.personal
       | .unknown => fact remoteSource "Fernkommunikationsweg bleibt offen" .unknown
       | .disputed => fact remoteSource "Fernkommunikationsweg ist streitig" .disputed
       | _ => .bottom)),
   finding f "conversation-place-and-time-recorded" "Ort und Zeit des konkret geführten Beratungsgesprächs wurden dokumentiert."
     [counselRecordSource] (f.conversationOccurred (·.recorded)),
   finding f "repeat-duty" "Das frühere Beratungsangebot ist beim bezeugten erneuten Anlass zu wiederholen."
     [repeatSource, optOutSource] f.repeatDuty when,
   finding f "explicit-opt-out" "Die ausdrücklich geäußerte Entscheidung des Darlehensnehmers erfasst diesen Wiederholungsanlass."
     [optOutSource] (.all [f.offerConditions, f.dismissedByOptOut]) when]

namespace Examples

open ConsumerOverdraft.Examples (dated ref)

def july (n : Std.Time.Day.Ordinal) := dated 2027 7 n
def january (n : Std.Time.Day.Ordinal) := dated 2028 1 n

def overdraft : ConsumerOverdraft.Arrangement :=
  let a := ConsumerOverdraft.Examples.overdraft
  {a with loan := {a.loan with context := {a.loan.context with asOf := january 20}}}

def window : UseWindow where
  reference := ref
  began := dated 2026 12 6
  measuredThrough := july 2
  startMode := .event
  uninterruptedActualUse := .yes
  measurementIsLegallyCommensurate := .yes
  averageCoversRelevantSixMonths := .yes
  averageNumerator := 75001
  averageDenominator := 100

def trigger : TriggerRecord := ⟨ref, "Anlass A1", july 2, .withoutQuarterlyClosing .yes, .granted window⟩

def quarterEnding := dated 2027 6 30
def quarterRecord : QuarterlyStatement := ⟨ref, "Quartalsabschluss Q2", .occurred quarterEnding, .yes⟩

def firstAtQuarter : TriggerRecord :=
  {trigger with
    timing := .atQuarterlyClosing quarterRecord
    checkedAt := quarterEnding
    basis := .granted {window with measuredThrough := quarterEnding}}

def form : Form.DeclarationFacts where
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes

def offer : AdviceOffer :=
  ⟨ref, trigger.id, "Angebot B1", ref.loan.lender, ref.loan.borrower, .occurred (july 4), form,
    .yes, .yes, .unknown, .yes⟩

def response : Response := ⟨ref, offer.offer, ref.loan.borrower, ref.loan.lender, .occurred (july 7), .yes, .unknown⟩

def session : Conversation :=
  ⟨ref, offer.offer, "Gespräch C1", ref.loan.borrower, ref.loan.lender, .occurred (july 9),
    .personalRemote .yes, .yes, .yes, .statutoryServices .yes, .unknown, .yes, .yes⟩

def initial : CounsellingFacts where
  application := .granted overdraft
  trigger := trigger
  offer := .recorded offer
  response := .recorded response
  conversation := .recorded session
  earlier := .absent .yes
  product := .unknown
  optOut := .absent .yes
  renewedConditions := .no

def renewedTime := january 7

def renewedTrigger : TriggerRecord :=
  {trigger with
    id := "Anlass A2"
    checkedAt := renewedTime
    basis := .granted {window with measuredThrough := renewedTime}}

def previous : EarlierOffer := ⟨ref, offer, .yes, .no⟩
def noNewProduct : AlternativeProduct := ⟨ref, offer.offer, renewedTime, .no⟩

def repeated : CounsellingFacts where
  application := .granted overdraft
  trigger := renewedTrigger
  earlier := .recorded previous
  product := .recorded noNewProduct
  optOut := .absent .yes
  renewedConditions := .yes

def optOut : OptOut :=
  ⟨ref, ref.loan.borrower, january 20, .occurred (dated 2027 12 19), .yes, .yes⟩

def corresponding : ConsumerOverdraft.CorrespondingScope :=
  ⟨ref, .occurred (dated 2026 12 5), january 20, ConsumerLoanScope.reformCutoff, .yes, .unknown, .yes⟩

def repeatedCorresponding : CounsellingFacts :=
  {repeated with
    application := .section505 corresponding
    trigger := {renewedTrigger with basis := .section505 ⟨ref, renewedTime, .yes⟩}
    optOut := .recorded optOut}

def evaluatedAt (t : Moment) (w : UseWindow) : CounsellingFacts :=
  let selected := {trigger with checkedAt := t, basis := .granted {w with measuredThrough := t}}
  {initial with trigger := selected}

def unresolved (g : Guard) : Bool := !g.established && !(g.established false)

def ambiguousQuarter : TriggerRecord :=
  {trigger with timing := .atQuarterlyClosing {quarterRecord with effectivelyThisQuarterlyClosing := .unknown}}

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem strictAverageAndContinuousSixMonthsAreNecessary :
  initial.initialOfferDuty.established ∧
  (evaluatedAt (july 2) {window with averageNumerator := 75000}).initialOfferDuty.established false ∧
  (evaluatedAt (july 2) {window with uninterruptedActualUse := .no}).initialOfferDuty.established false ∧
  (evaluatedAt (dated 2027 6 5) window).initialOfferDuty.established false ∧
  unresolved (evaluatedAt (dated 2027 6 6) window).initialOfferDuty ∧
  (evaluatedAt (dated 2027 6 6) {window with fullSixMonthsAtLastDay := .yes}).initialOfferDuty.established ∧
  unresolved (evaluatedAt (july 2) {window with averageCoversRelevantSixMonths := .unknown}).initialOfferDuty := by decide

theorem onlyTheActualQuarterCloseIsRelevantWhenRequired :
  ({initial with trigger := firstAtQuarter}).initialOfferDuty.established ∧
  ({initial with trigger := {trigger with timing := .atQuarterlyClosing quarterRecord}}).initialOfferDuty.established false ∧
  unresolved ({initial with trigger := ambiguousQuarter}).initialOfferDuty := by decide

theorem offerFormAndRecordAreIndependentlyVerified :
  initial.offerFormSatisfied.established ∧ initial.offerDocumented.established ∧
  ({initial with offer := .recorded {offer with customaryContactChannel := .no}}).offerFormSatisfied.established false ∧
  ({initial with offer := .recorded {offer with form := {form with unchangedReproduction := .no}}}).offerFormSatisfied.established false ∧
  ({initial with offer := .recorded {offer with documented := .no}}).offerFormSatisfied.established ∧
  ({initial with offer := .recorded {offer with documented := .no}}).offerDocumented.established false := by decide

theorem acceptedOfferRequiresPersonalCounsellingAndDebtServicePointer :
  initial.counsellingDuty.established ∧ initial.counsellingProvided.established ∧
  ({initial with response := .recorded {response with accepts := .no}}).counsellingDuty.established false ∧
  unresolved ({initial with response := .unknown}).counsellingDuty ∧
  ({initial with conversation := .recorded {session with method := .asynchronous}}).counsellingProvided.established false ∧
  ({initial with conversation := .recorded {session with services := .absent}}).counsellingProvided.established false ∧
  ({initial with conversation := .recorded {session with services := .namedProvider .lenderOrLoanBroker .yes}}).counsellingProvided.established false ∧
  ({initial with conversation := .recorded {session with placeRecorded := .no}}).counsellingProvided.established ∧
  (({initial with conversation := .recorded {session with placeRecorded := .no}}).conversationOccurred (·.recorded)).established false := by decide

theorem repetitionAndExpressOptOutAreSeparateAndLimitedByScope :
  repeated.repeatDuty.established ∧ repeated.initialOfferDuty.established false ∧
  ({repeated with optOut := .recorded optOut}).repeatDuty.established false ∧
  ({repeated with optOut := .recorded {optOut with expresslyWantsNoFurtherSuchOffers := .no}}).repeatDuty.established ∧
  ({repeated with optOut := .recorded {optOut with statement := .occurred (january 8)}}).repeatDuty.established ∧
  ({repeated with product := .recorded {noNewProduct with aSuitableCheaperProductWasAgreed := .yes}}).repeatDuty.established false ∧
  ({repeated with product := .unknown, earlier := .recorded {previous with noAcceptanceUntilRenewedTrigger := .yes}}).repeatDuty.established ∧
  unresolved ({repeated with product := .unknown}).repeatDuty ∧
  repeatedCorresponding.repeatDuty.established ∧ repeatedCorresponding.dismissedByOptOut.established false := by decide

private def demo (id text : String) (f : CounsellingFacts) : PackageCase :=
  ⟨"overc-" ++ id, text, f.rules, f.application.asOf.tick?, [], []⟩

def cases : List PackageCase := [
  demo "six-months-above" "Es liegt eine ununterbrochene Überziehung vor. Der rechtlich zugeordnete Durchschnitt liegt bei 750,01 EUR von 1.000 EUR Höchstbetrag. Das konkrete Angebot und seine Annahme sind bezeugt."
    initial,
  demo "exact-seventy-five" "Der Durchschnitt der ununterbrochenen Inanspruchnahme liegt bei exakt 750 EUR von 1.000 EUR."
    (evaluatedAt (july 2) {window with averageNumerator := 75000}),
  demo "usage-interrupted" "Die Überziehung lag im Durchschnitt über der Grenze, hatte aber eine bezeugte Unterbrechung."
    (evaluatedAt (july 2) {window with uninterruptedActualUse := .no}),
  demo "shorter-than-six-months" "Der gewählte Prüfzeitpunkt liegt vor Ablauf der sechs Kalendermonate."
    (evaluatedAt (dated 2027 6 5) window),
  demo "sixth-month-boundary-open" "Die Prüfung findet am rechnerisch letzten Tag der sechs Kalendermonate statt. Die rechtlich volle Dauer zu diesem Zeitpunkt bleibt offen."
    (evaluatedAt (dated 2027 6 6) window),
  demo "average-coverage-open" "Die Höhe der Inanspruchnahme liegt als Zahlenwert vor. Ob der Wert den maßgeblichen Sechsmonatszeitraum überhaupt abdeckt, bleibt offen."
    (evaluatedAt (july 2) {window with averageCoversRelevantSixMonths := .unknown}),
  demo "quarterly-closing" "Die Prüfung der Nutzung erfolgt exakt beim bezeugten Quartalsabschluss."
    {initial with trigger := firstAtQuarter, offer := .unknown},
  demo "under-quarterly-before-or-after-close" "Für das quartalsweise abgerechnete Konto wird an einem anderen Tag als dem bezeugten Rechnungsabschluss geprüft."
    {initial with trigger := {trigger with timing := .atQuarterlyClosing quarterRecord}},
  demo "usual-contact-missing" "Das konkret unterbreitete Beratungsangebot genügt im Übrigen der Textform. Es benutzt nachweislich nicht den üblicherweise verwendeten Kommunikationsweg."
    {initial with offer := .recorded {offer with customaryContactChannel := .no}},
  demo "offer-not-documented" "Unterbreitung und Textform sind vorhanden, die Dokumentation fehlt nachweislich."
    {initial with offer := .recorded {offer with documented := .no}},
  demo "personal-remote" "Der Darlehensnehmer nimmt an. Das tatsächliche persönliche Ferngespräch behandelt Alternativen, Konsequenzen und Schuldnerberatungsdienste. Ort und Zeit sind bezeugt dokumentiert."
    initial,
  demo "explicit-decline" "Der Darlehensnehmer lehnt das konkrete Beratungsangebot ab. Eine Annahme liegt ausdrücklich nicht vor."
    {initial with response := .recorded {response with accepts := .no}, conversation := .absent .yes},
  demo "acceptance-open" "Das Beratungsangebot ging zu. Ob es angenommen wurde, bleibt ohne beweiskräftige Reaktionsakte offen."
    {initial with response := .unknown, conversation := .unknown},
  demo "async-only" "Die Sachakte weist einen bloßen asynchronen Schriftwechsel statt eines persönlichen Gesprächs aus."
    {initial with conversation := .recorded {session with method := .asynchronous}},
  demo "debt-services-missing" "Im persönlichen Gespräch werden Alternativen und Folgen erörtert. Der Hinweis auf die Schuldnerberatungsdienste fehlt ausdrücklich."
    {initial with conversation := .recorded {session with services := .absent}},
  demo "lender-as-debt-service" "Der Darlehensgeber weist ausschließlich auf seine eigene Beratung und keinen gesetzlich erfassten Schuldnerberatungsdienst hin."
    {initial with conversation := .recorded {session with services := .namedProvider .lenderOrLoanBroker .yes}},
  demo "place-record-missing" "Ein persönliches Gespräch mit allen gesetzlich vorgesehenen Beratungsinhalten ist bezeugt. Der Gesprächsort ist nicht dokumentiert."
    {initial with conversation := .recorded {session with placeRecorded := .no}},
  demo "renewed-without-product" "Trotz früherer Angebotsannahme ist kein geeignetes kostengünstigeres Finanzprodukt vereinbart. Die Nutzungsvoraussetzungen liegen ausdrücklich erneut vor."
    repeated,
  demo "renewed-with-no-acceptance" "Das frühere Angebot ist nachweislich nicht angenommen. Der Abschluss eines günstigeren Finanzprodukts bleibt im erneuten Anlass offen."
    {repeated with product := .unknown, earlier := .recorded {previous with noAcceptanceUntilRenewedTrigger := .yes}},
  demo "renewed-product-open" "Das frühere Angebot war angenommen. Ob ein geeignetes kostengünstigeres Finanzprodukt zustande kam, bleibt offen."
    {repeated with product := .unknown},
  demo "express-opt-out" "Trotz erneuter Voraussetzungen ist eine ausdrückliche einschlägige Erklärung gegen weitere Beratungsangebote für das konkret eingeräumte Darlehen belegt."
    {repeated with optOut := .recorded optOut},
  demo "opt-out-too-late" "Die ausdrückliche einschlägige Erklärung erfolgt nach dem geprüften erneuten Anlass."
    {repeated with optOut := .recorded {optOut with statement := .occurred (january 8)}},
  demo "tolerated-overrun-repeat" "Die entsprechende Anwendung des § 504a auf diesen regelmäßigen geduldeten Überziehungsfall ist bezeugt. Der Normverweis aus § 505 erfasst den Wiederholungssatz."
    repeatedCorresponding]

end Examples

def package : Package :=
  ⟨"overdraft-counselling", "Beratungsangebot bei Überziehung (§ 504a BGB)", Examples.cases⟩

end GermanLegalLean.BGB.OverdraftCounselling
