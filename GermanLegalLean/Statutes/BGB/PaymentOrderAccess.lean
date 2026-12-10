import GermanLegalLean.Statutes.BGB.PaymentServiceAgreements

namespace GermanLegalLean.BGB.PaymentOrderAccess

open PaidBusinessManagement (fact gap chronology)
open PaymentServiceScope (Reference)
open PaymentServiceAgreements (DatedEvent Order Transaction ordered)
open AvoidanceGrounds (Moment)
open Deadlines (Date dateText)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev accessSource := "bgb.675n.1.1.order-effective-on-receipt-by-payers-provider"
abbrev offDaySource := "bgb.675n.1.2.next-business-day-if-received-on-closed-day"
abbrev cutoffSource := "bgb.675n.1.3.execution-cutoff-near-end-of-business-day"
abbrev calendarSource := "bgb.675n.1.4.business-day-of-relevant-payment-provider"
abbrev scheduledSource := "bgb.675n.2.1.agreed-execution-start-as-receipt-for-deadline"
abbrev scheduledOffDaySource := "bgb.675n.2.2.next-business-day-after-agreed-closed-day"

structure OrderCase where
  context : PaymentServiceAgreements.Context
  order : Order
  payment : Transaction
  deriving Repr

def OrderCase.bound (q : OrderCase) (source : String) : Guard := .all [
  q.order.qualifies q.payment q.context,
  .check "Auftrag ist dem Zahlungsdienstleister des Zahlers und der konkreten Zahlung zugeordnet"
    (q.order.scope == q.context.scope &&
      q.order.issuer == q.payment.payer && q.order.addressedToPayersProvider == q.context.scope.serviceProvider),
  fact source "Erteilter Auftrag und Zahlung werden über ihren nachgewiesenen konkreten Vorgangsbezug ausgewertet" .yes]

def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

def lastMoment (d : Date) : Moment := ⟨d,⟨86399,by decide⟩⟩

private def mergeDayFacts (a b : Evidence) : Evidence :=
  match a,b with
  | .unknown, other | other, .unknown => other
  | .yes,.yes => .yes
  | .no,.no => .no
  | _,_ => .disputed

structure BusinessDayFact where
  day : Date
  maintainsTheOperationalProcessesNecessaryForExecution : Evidence := .unknown
  deriving Repr

structure Calendar where
  scope : Reference
  serviceProvider : String
  payment : String
  days : List BusinessDayFact
  legallyControlsThisClock : Evidence := .unknown
  deriving Repr

def Calendar.bound (c : Calendar) (q : OrderCase) (targetProvider source : String) : Guard := .all [
  .check "Geschäftstagsakte gehört genau zu diesem Zahlungsvorgang und zum maßgeblichen Anbieter"
    (c.scope == q.context.scope && c.payment == q.payment.id &&
      c.serviceProvider == targetProvider && !c.serviceProvider.isEmpty),
  fact source "Die kalenderbezogene Geschäftstätigkeit genau dieses an der Ausführung beteiligten Anbieters ist maßgeblich"
    c.legallyControlsThisClock]

def Calendar.status (c : Calendar) (date : Date) : Evidence :=
  c.days.foldl (fun state item =>
    if item.day == date then mergeDayFacts state item.maintainsTheOperationalProcessesNecessaryForExecution
    else state) .unknown

def Calendar.businessDay (c : Calendar) (date : Date) : Guard :=
  fact calendarSource s!"Der für die Zahlung notwendige Geschäftsbetrieb von {c.serviceProvider} findet am {dateText date} statt"
    (c.status date)

inductive SearchDirection where
  | forward | backward
  deriving Repr

inductive SearchIssue where
  | missingDay (date : Date)
  | disputedDay (date : Date)
  | limitReached (lastVisited : Date)
  deriving Repr

private def SearchDirection.step (dir : SearchDirection) (fromDay : Date) : Date :=
  match dir with | .forward => fromDay.addDays 1 | .backward => fromDay.subDays 1

/-- Ungedeckte Kalendertage und eine ausgeschöpfte Suchgrenze beenden die
    Ermittlung offen. Kalenderdaten werden am jeweiligen Zahlungsanbieter gebunden. -/
def Calendar.findBusinessDay (c : Calendar) (direction : SearchDirection) (current : Date) :
    (steps count : Nat) → Except SearchIssue Date
  | _,0 => .ok current
  | 0,_ + 1 => .error (.limitReached current)
  | fuel + 1,wanted + 1 =>
    let candidate := direction.step current
    match c.status candidate with
    | .yes => c.findBusinessDay direction candidate fuel wanted
    | .no => c.findBusinessDay direction candidate fuel (wanted + 1)
    | .unknown => .error (.missingDay candidate)
    | .disputed => .error (.disputedDay candidate)

abbrev calendarHorizon : Nat := 40

def Calendar.withBusinessDay (c : Calendar) (dir : SearchDirection) (fromDay : Date) (count : Nat)
    (source : String) (next : Date → Guard) : Guard :=
  match c.findBusinessDay dir fromDay calendarHorizon count with
  | .ok date => .all [
    fact calendarSource s!"Der {count}. festgestellte Geschäftstag relativ zu {dateText fromDay} ist {dateText date}" .yes,
    next date]
  | .error (.missingDay date) =>
    gap source s!"Betroffener Geschäftstag {dateText date} ist in der konkreten Kalenderakte nicht festgestellt"
  | .error (.disputedDay date) =>
    fact source s!"Widersprüchliche Feststellungen zum Geschäftstag {dateText date}" .disputed
  | .error (.limitReached date) =>
    gap source s!"Geschäftstag ist bis zur Modellgrenze von {calendarHorizon} Kalendertagen ({dateText date}) nicht festgestellt"

inductive LegalReceiptTime where
  | exact (event : DatedEvent) (localTime : Moment)
  | duringDay (date : Date)
  deriving Repr

def LegalReceiptTime.day : LegalReceiptTime → Date
  | .exact _ t => t.day
  | .duringDay d => d

def LegalReceiptTime.precedes (l : LegalReceiptTime) (candidate : DatedEvent) (sameMark : Evidence)
    (source : String) : Guard :=
  match l with
  | .exact e _ => ordered e.event candidate.event sameMark "Maßgeblicher Zugang liegt vor dem konkreten Bezugsvorgang" source
  | .duringDay day =>
    candidate.localTime.checked "Zeitpunkt des konkret zugeordneten Bezugsvorgangs" [source] fun t =>
      match compare day t.day with
      | .lt => .top
      | .gt => .bottom
      | .eq => gap source "Der fiktive Zugang ist für diesen Tag bestimmt. Für die Reihenfolge innerhalb des Tages fehlt ein rechtlicher Beleg"

structure Receipt where
  scope : Reference
  order : String
  provider : String
  actual : DatedEvent
  legallyReachedProviderOfPayer : Evidence := .unknown
  issuedBeforeReceiptAtSharedMark : Evidence := .unknown
  deriving Repr

def Receipt.observed (r : Receipt) (q : OrderCase) : Guard := .all [
  q.bound accessSource,
  .check "Genau der konkret geprüfte Zahlungsauftrag wurde dem Zahlungsdienstleister des Zahlers zugeleitet"
    (r.scope == q.context.scope && r.order == q.order.id && r.provider == q.order.addressedToPayersProvider),
  r.actual.observed q.context.contract.asOf "Tatsächlicher Zugang des Auftrags beim exakt bezeichneten Anbieter" accessSource,
  chronology accessSource [q.context.contract.concluded,q.order.issued,r.actual.event],
  ordered q.order.issued r.actual.event r.issuedBeforeReceiptAtSharedMark
    "Tatsächlich erteilter Auftrag erreicht den eigenen Zahlungsdienstleister" accessSource,
  fact accessSource "Adressat, tatsächliche Empfangsumstände und rechtlicher Zugang des Auftrags wurden eingeordnet"
    r.legallyReachedProviderOfPayer]

def Receipt.withOrdinaryTime (r : Receipt) (q : OrderCase) (c : Calendar)
    (result : LegalReceiptTime → Guard) : Guard := .all [
  r.observed q,c.bound q r.provider calendarSource,
  r.actual.localTime.checked "Tatsächlicher Zugangszeitpunkt in örtlicher Kalenderzeit" [accessSource] fun t =>
    match c.status t.day with
    | .yes => .all [c.businessDay t.day,result (.exact r.actual t)]
    | .no => .all [.deny (c.businessDay t.day),
      c.withBusinessDay .forward t.day 1 offDaySource fun day => result (.duringDay day)]
    | _ => c.businessDay t.day]

def Receipt.ordinarilyEffectiveByAssessment (r : Receipt) (q : OrderCase) (c : Calendar) : Guard :=
  r.withOrdinaryTime q c fun t =>
    match t with
    | .exact _ atTime => .check "Tatsächlicher rechtlicher Zugangszeitpunkt ist bei Bewertung erreicht"
        (atTime.noLaterThan q.context.evaluated)
    | .duringDay day =>
      match compare day q.context.evaluated.day with
      | .lt => .top
      | .gt => .bottom
      | .eq => gap offDaySource "Am fiktiven Zugangstag ist die konkrete Uhrzeit der Wirkung noch nicht rechtlich bestimmt"

structure DailyCutoff where
  scope : Reference
  provider : String
  applicableDay : Date
  second : Fin 86400
  validlySetNearBusinessClose : Evidence := .unknown
  deriving Repr

def DailyCutoff.requiredShift (p : DailyCutoff) (r : Receipt) (t : Moment) : Guard :=
  if p.scope != r.scope || p.provider != r.provider || p.applicableDay != t.day then
    gap cutoffSource "Vom konkreten Anbieter festgelegte Zugangsschwelle genau für diesen Geschäftstag"
  else .all [
    fact cutoffSource "Bank hat die Schwelle rechtlich wirksam nahe dem Ende genau dieses Geschäftstags festgelegt"
      p.validlySetNearBusinessClose,
    .check "Tatsächlicher Zugang erfolgt nach der festgelegten Zeitgrenze" (p.second.val < t.second.val)]

inductive ScheduleStart where
  | atFixedDay (day : Datum Date)
  | onPeriodEnd (day : Datum Date) (determinedUnderTheAgreedPeriod : Evidence)
  | whenFundsMadeAvailable (provided : DatedEvent) (sufficientSpecificFundsActuallyMadeAvailable : Evidence)
  deriving Repr

structure Schedule where
  scope : Reference
  order : String
  initiatingUser : String
  usersOwnProvider : String
  agreement : Occurrence
  start : ScheduleStart
  exactAndValidInitiatingUsersAgreement : Evidence := .unknown
  payeesServiceRelationship : Datum Reference := .unknown
  receivedBeforeAgreedExecutionAtSharedDay : Evidence := .unknown
  deriving Repr

def Schedule.relevantParties (a : Schedule) (q : OrderCase) : Guard :=
  let payer := q.payment.payer
  let payerProvider := q.order.addressedToPayersProvider
  match q.order.route with
  | .direct _ => .check "Termin zum direkten Zahlerauftrag ist mit dessen zuständigem Zahlungsdienstleister vereinbart"
    (a.initiatingUser == payer && a.usersOwnProvider == payerProvider)
  | .throughInitiation provider qualifies => .all [
      .check "Beim Auslösungsweg stammt die Abrede vom Zahler und betrifft einen konkret beteiligten Anbieter"
        (a.initiatingUser == payer && (a.usersOwnProvider == payerProvider || a.usersOwnProvider == provider)),
      fact scheduledSource "Auslösedienst ist für diesen Auftrag rechtlich zugeordnet" qualifies]
  | .throughPayee payee =>
    if a.initiatingUser == payer then
      .check "Auftrag des Zahlers hat eine zu diesem Anbieter gehörige Terminabrede" (a.usersOwnProvider == payerProvider)
    else if a.initiatingUser == payee && payee == q.payment.payee then
      a.payeesServiceRelationship.checked "Eigenständiges Zahlungsdienstverhältnis des auslösenden oder vermittelnden Empfängers"
        [scheduledSource] fun own => .all [own.identified,
          .check "Beim Empfängerweg gehört die Terminabrede zu dessen eigenem konkret bezeichneten Dienstleister"
            (own.user == payee && own.serviceProvider == a.usersOwnProvider)]
    else fact scheduledSource "Konkreter Nutzer ist in diesem Auslösungsweg Partei der Terminabrede" .no
  | .other => fact scheduledSource "Für diesen Auftragsweg wurde eine einschlägige Terminvereinbarung festgestellt" .no
  | .unknown => gap scheduledSource "Auslösungsweg und dessen maßgebliche Vertragsparteien"
  | .disputed => fact scheduledSource "Maßgebliche Vertragsparteien des beteiligten Auslösungswegs sind streitig" .disputed

def Schedule.events (a : Schedule) : List Occurrence :=
  match a.start with
  | .whenFundsMadeAvailable supplied _ => [a.agreement,supplied.event]
  | _ => [a.agreement]

def Schedule.common (a : Schedule) (q : OrderCase) : Guard := .all [
  q.bound scheduledSource,
  .check "Abrede betrifft genau den Auftrag und den tatsächlich auslösenden oder vermittelnden Zahlungsdienstnutzer"
    (a.scope == q.context.scope && a.order == q.order.id &&
      (a.initiatingUser == q.payment.payer || a.initiatingUser == q.payment.payee) &&
      !a.usersOwnProvider.isEmpty && !a.agreement.name.isEmpty),
  a.relevantParties q,
  a.agreement.observed q.context.contract.asOf "Auslösender Nutzer und sein Dienstleister vereinbaren die konkrete Ausführung" [scheduledSource],
  chronology scheduledSource [q.context.contract.concluded,q.order.issued,a.agreement],
  fact scheduledSource "Abrede ist für genau diesen Auftrag zwischen dem maßgeblichen Nutzer und seinem Zahlungsdienstleister wirksam getroffen"
    a.exactAndValidInitiatingUsersAgreement]

def Schedule.withAgreedDay (a : Schedule) (q : OrderCase) (k : Date → Guard) : Guard :=
  let chronologyOfDay := fun (day : Date) =>
    match (lastMoment day).tick? with
    | none => gap scheduledSource "Rechtlich bestimmter Tag liegt im unterstützten örtlichen Kalender"
    | some limit => .all [
      .check "Rechtlich vereinbarter Tag liegt nicht vor der tatsächlich erklärten Abrede" (a.agreement.atTime ≤ limit),
      k day]
  .all [
    a.common q,
    match a.start with
    | .atFixedDay day => day.checked "Vereinbarter bestimmter Ausführungstag" [scheduledSource] chronologyOfDay
    | .onPeriodEnd day legal => .all [
      fact scheduledSource "Ablauf des konkret vereinbarten Ausführungszeitraums ist rechtlich bestimmt" legal,
      day.checked "Ende des konkret vereinbarten Zeitraums" [scheduledSource] chronologyOfDay]
    | .whenFundsMadeAvailable provided enough => .all [
      provided.observed q.context.contract.asOf "Zahler stellt dem Anbieter für genau diesen Auftrag den notwendigen Geldbetrag zur Verfügung" scheduledSource,
      chronology scheduledSource [q.context.contract.concluded,q.order.issued,a.agreement,provided.event],
      fact scheduledSource "Dieser für den bezeichneten Auftrag erforderliche Geldbetrag wurde gerade dem vorgesehenen Dienstleister bereitgestellt" enough,
      provided.localTime.checked "Termin der tatsächlichen zugeordneten Bereitstellung" [scheduledSource] fun when =>
        chronologyOfDay when.day]]

def Receipt.withExecutionAnchor (r : Receipt) (q : OrderCase) (c : Calendar)
    (cutoff : Datum (Option DailyCutoff)) (schedule : Datum (Option Schedule)) (k : Date → Guard) : Guard := .all [
  r.observed q,c.bound q r.provider calendarSource,
  schedule.checked "Geltende Vereinbarung über einen abweichenden Ausführungsbeginn" [scheduledSource] fun
    | some planned =>
      let consistent := chronology scheduledSource ([q.context.contract.concluded,q.order.issued,r.actual.event] ++ planned.events)
      if !consistent.established then consistent
      else planned.withAgreedDay q fun chosen =>
        r.actual.localTime.checked "Tatsächlicher Empfang des zum Termin gehörigen Zahlungsauftrags" [accessSource] fun actual =>
          .all [
            (match compare actual.day chosen with
            | .lt => .top
            | .gt => .bottom
            | .eq => fact scheduledSource "Beim gemeinsamen Kalendertag ging der Auftrag dem vereinbarten Ausführungsbeginn voraus"
                planned.receivedBeforeAgreedExecutionAtSharedDay),
            (match c.status chosen with
            | .yes => .all [c.businessDay chosen,k chosen]
            | .no => .all [.deny (c.businessDay chosen),
              c.withBusinessDay .forward chosen 1 scheduledOffDaySource k]
            | _ => c.businessDay chosen)]
    | none => r.withOrdinaryTime q c fun
      | .duringDay date => k date
      | .exact _ t =>
        cutoff.checked "Am tatsächlichen Zugangstag wirksame Festlegung einer Geschäftstagsschwelle" [cutoffSource] fun
          | none => k t.day
          | some bound =>
            let shifts := bound.requiredShift r t
            .any [
              .all [shifts,c.withBusinessDay .forward t.day 1 cutoffSource k],
              .all [.deny shifts,k t.day]]]

end GermanLegalLean.BGB.PaymentOrderAccess
