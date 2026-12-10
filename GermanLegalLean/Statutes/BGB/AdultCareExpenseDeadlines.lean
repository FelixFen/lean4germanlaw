import GermanLegalLean.Statutes.BGB.AdultCareExpenseBasis
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.AdultCareExpenseDeadlines

open AdultCareAppointment (CaseEvent)
open AdultCareExpenseBasis (ExpenseKey ExpenseReview)
open AdultCareRemuneration (PaymentReview)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)

abbrev lapseId := "bgb.1877.4.1.lapse-without-timely-judicial-filing"
abbrev courtFilingId := "bgb.1877.4.2.care-court-means-filing-against-resident"
abbrev treasuryFilingId := "bgb.1877.4.3.filing-against-resident-also-applies-against-treasury"
abbrev changeId := "bgb.1877.5.1.court-may-set-different-term"
abbrev prolongId := "bgb.1877.5.1.court-may-extend-set-term-on-application"
abbrev warningId := "bgb.1877.5.2.warn-about-lapse-with-deadline-order"
abbrev quantifyId := "bgb.1877.5.3.state-amount-within-the-deadline"

structure CalendarEvent where
  event : CaseEvent
  day : Deadlines.Date
  matchesLegalLocalDate : Evidence := .unknown
  deriving Repr

def CalendarEvent.dateProved (d : CalendarEvent) (source : String) : Guard :=
  fact source "Kalendarisches Datum ist für genau diesen Vorgang und den rechtlich maßgeblichen Ort festgestellt"
    (match d.matchesLegalLocalDate with | .yes => .yes | .disputed => .disputed | _ => .unknown)

structure FilingCalendar where
  place : String
  holidays : Deadlines.Holidays := []
  applicableAtPlace : Evidence := .unknown
  deriving Repr

def FilingCalendar.lastDay (c : FilingCalendar) (raw : Deadlines.Date) : Option Deadlines.Date :=
  if c.place.isEmpty || c.applicableAtPlace != .yes then none
  else ((Deadlines.firstWorkday c.holidays c.place raw 7).final.toOption)

def FilingCalendar.within (c : FilingCalendar) (atTime raw : Deadlines.Date) (source : String) : Guard :=
  if compare atTime raw != .gt then .check "Vorgang liegt bereits in der unverschobenen Frist" true
  else match c.lastDay raw with
  | some t => .check ("Vorgang liegt spätestens am letzten maßgeblichen Kalendertag " ++ Deadlines.dateText t)
      (compare atTime t != .gt)
  | none => gap source "Der örtliche Kalender oder die begrenzte Suche lassen den letzten Fristtag offen"

def FilingCalendar.compareLastDays (c : FilingCalendar) (left right : Deadlines.Date) : Option Ordering :=
  if left == right then some .eq
  else match c.lastDay left,c.lastDay right with
  | some l,some r => some (compare l r)
  | some l,none => if compare l right == .lt then some .lt else none
  | none,some r => if compare left r == .gt then some .gt else none
  | none,none => none

structure ReviewContext where
  expense : ExpenseReview
  accrual : CalendarEvent
  evaluatedDay : Deadlines.Date
  evaluatedDateProved : Evidence := .unknown
  calendar : FilingCalendar
  deriving Repr

def ReviewContext.identified (r : ReviewContext) : Guard :=
  let a := r.accrual.event
  let origin := r.expense.incurred
  if a.eventId != origin.eventId || a.docket != origin.docket || a.person != origin.person ||
      a.actor != origin.actor || a.subject != origin.subject then
    gap lapseId "Fristbeginn bezieht sich auf die Entstehung genau des geprüften Aufwendungsersatzanspruchs"
  else .all [r.expense.recoverable,r.accrual.dateProved lapseId,
    (match verifiedAt a,verifiedAt origin with
    | some t,some u => if t == u then .top
      else fact lapseId "Für denselben Entstehungsvorgang sind verschiedene Zeitmarken belegt" .disputed
    | _,_ => gap lapseId "Der Entstehungstag ist dem geklärten Zeitpunkt des Entstehungsereignisses zugeordnet"),
    fact lapseId "Der Bewertungsstichtag ist in demselben rechtlichen Kalender festgestellt" r.evaluatedDateProved,
    if r.evaluatedDateProved == .yes && (r.accrual.dateProved lapseId).established then
      .check "Der Anspruch ist spätestens am Bewertungsstichtag entstanden"
        (compare r.accrual.day r.evaluatedDay != .gt)
    else .top]

def ReviewContext.statutoryRawLastDay (r : ReviewContext) : Deadlines.Date :=
  r.accrual.day.addMonthsClip (Std.Time.Month.Offset.ofNat 15)

theorem statutory_raw_day_matches_the_shared_event_period_calculation (r : ReviewContext) :
    (Deadlines.periodEnd r.accrual.day .event (.months 15)).toOption.map (·.lastDay) =
      some r.statutoryRawLastDay := by rfl

inductive FilingRoute where
  | careCourt
  | civilAgainstResident (court : String) (procedurallyAgainstThisResident : Evidence)
  | judicialAgainstTreasury (court : String) (procedurallyAgainstTreasury : Evidence)
  deriving Repr

inductive Quantification where
  | amount (cents : Nat)
  | absentAfterReview
  | unknown
  | disputed
  deriving Repr

structure JudicialFiling where
  expense : ExpenseKey
  received : CalendarEvent
  route : FilingRoute
  legallyAssertsClaimOnBehalfOfCaretaker : Evidence := .unknown
  quantification : Quantification := .unknown
  coversExactlyExaminedClaimExtent : Evidence := .unknown
  deriving Repr

def JudicialFiling.presentedForPosition (f : JudicialFiling) (payment : PaymentReview) (item : String) (source : String) :
    Guard :=
  let c := payment.care.context
  let event := f.received.event
  if f.expense != ⟨payment.key,item⟩ then
    gap source "Die gerichtliche Geltendmachung betrifft genau den bezeichneten Aufwendungsanspruch"
  else .all [payment.identified source,
    (verifiedEvent event).forSubject c event.actor item source
      "Der konkrete Eingang der gerichtlichen Geltendmachung ist belegt" c.asOf,
    fact source "Der Vorgang ist im Namen des anspruchsberechtigten Betreuers als gerichtliche Geltendmachung zugeordnet"
      f.legallyAssertsClaimOnBehalfOfCaretaker,
    match f.route with
    | .careCourt => event.forRecipient payment.care.court source
    | .civilAgainstResident court against =>
      .all [event.forRecipient court source,
        fact source "Vorgang ist die gerichtliche Inanspruchnahme genau dieser betreuten Person" against]
    | .judicialAgainstTreasury court against =>
      .all [event.forRecipient court source,
        fact source "Die Geltendmachung richtet sich auf zulässigem gerichtlichem Weg gegen die Staatskasse" against]]

def JudicialFiling.presented (f : JudicialFiling) (payment : PaymentReview) (item : String) (source : String) :
    Guard := .all [f.presentedForPosition payment item source,
  fact source "Die Geltendmachung erfasst den genau geprüften Anspruchsteil" f.coversExactlyExaminedClaimExtent]

private def JudicialFiling.residentRoute (f : JudicialFiling) : Guard :=
  match f.route with | .careCourt | .civilAgainstResident .. => .top | .judicialAgainstTreasury .. => .bottom

def JudicialFiling.countsAgainstResident (f : JudicialFiling) (payment : PaymentReview) (item : String) : Guard :=
  .all [f.presented payment item courtFilingId,f.residentRoute]

def JudicialFiling.countsAgainstTreasury (f : JudicialFiling) (payment : PaymentReview) (item : String) : Guard :=
  .any [f.countsAgainstResident payment item,
    match f.route with
    | .judicialAgainstTreasury .. => f.presented payment item treasuryFilingId
    | _ => .bottom]

structure CourtLimit where
  expense : ExpenseKey
  reference : String
  decision : CaseEvent
  served : CalendarEvent
  rawLastDay : Deadlines.Date
  operativeForThisClaim : Evidence := .unknown
  warnedAboutLapseInThisNotice : Evidence := .unknown
  changeRemainsLegallyAvailableIfPriorTermPassed : Evidence := .unknown
  deriving Repr

def CourtLimit.recorded (a : CourtLimit) (r : ReviewContext) (source : String) : Guard :=
  let c := r.expense.payment.care
  if a.expense != r.expense.key || a.reference.isEmpty then
    gap source "Gerichtliche Frist und rechtlich maßgebliche Bekanntgabe betreffen genau diese Kostenposition"
  else .all [r.identified,
    (verifiedEvent a.decision).forSubject c.context c.court a.reference source
      "Das zuständige Betreuungsgericht hat in dieser Sache den konkreten Fristbeschluss gefasst" c.context.asOf,
    (verifiedEvent a.served.event).forSubject c.context c.court a.reference source
      "Die wirksame Bekanntgabe des für diese Position belegten Fristbeschlusses ist festgestellt" c.context.asOf,
    a.served.event.forRecipient r.expense.payment.office.order.holder source,
    a.served.dateProved source,
    before source "Die Bekanntgabe der gerichtlichen Frist liegt beim oder nach ihrem Erlass"
      (verifiedAt a.decision) (verifiedAt a.served.event) true,
    (if (a.served.dateProved source).established && (r.accrual.dateProved source).established &&
        r.evaluatedDateProved == .yes then .all [
      .check "Die gerichtliche Frist gilt nach Anspruchsentstehung und beginnt nicht nach dem gesetzten Ende"
        (compare r.accrual.day a.served.day != .gt && compare a.served.day a.rawLastDay != .gt),
      .check "Die Bekanntgabe des Fristbeschlusses ist spätestens am Bewertungsdatum erfolgt"
        (compare a.served.day r.evaluatedDay != .gt)]
      else .top),
    fact source "Der Beschluss ist für die Änderung der Frist dieses Ersatzanspruchs rechtlich operativ"
      a.operativeForThisClaim]

def CourtLimit.initial (a : CourtLimit) (r : ReviewContext) : Guard :=
  let recorded := a.recorded r changeId
  if !recorded.established then recorded
  else .all [recorded,
    .any [r.calendar.within a.served.day r.statutoryRawLastDay changeId,
      fact changeId "Die Änderung wirkt nach gesonderter rechtlicher Prüfung trotz zuvor abgelaufenem regulären Endtag"
        a.changeRemainsLegallyAvailableIfPriorTermPassed],
    match r.calendar.compareLastDays a.rawLastDay r.statutoryRawLastDay with
    | some order => .check "Der konkret gesetzte Endtag weicht vom gesetzlich bestimmten Endtag ab" (order != .eq)
    | none => gap changeId "Die abweichende Wirkung des gesetzten Endtags ist kalendarisch geprüft"]

def CourtLimit.warning (a : CourtLimit) (r : ReviewContext) : Guard := .all [
  a.recorded r warningId,
  fact warningId "Mit Bekanntgabe dieses Fristbeschlusses erfolgte die Belehrung über das Erlöschen bei Versäumung"
    a.warnedAboutLapseInThisNotice]

structure Extension where
  priorOrder : String
  application : CalendarEvent
  followingOrder : CourtLimit
  appliesToExtendTheSpecificOrder : Evidence := .unknown
  deriving Repr

def Extension.authorized (e : Extension) (previous : CourtLimit) (r : ReviewContext) : Guard :=
  let c := r.expense.payment.care
  if e.priorOrder != previous.reference then
    gap prolongId "Der Antrag betrifft genau die vorher gesetzte gerichtlich wirksame Frist"
  else
    let documented := Guard.all [previous.recorded r prolongId,e.followingOrder.recorded r prolongId,
    .check "Die Verlängerung ist eine eigene gerichtliche Entscheidung" (e.followingOrder.reference != previous.reference),
    (verifiedEvent e.application.event).forSubject c.context r.expense.payment.office.order.holder
      previous.reference prolongId "Der zugeordnete Antrag auf Verlängerung ist nachgewiesen" c.context.asOf,
    e.application.event.forRecipient c.court prolongId,e.application.dateProved prolongId,
    before prolongId "Der Antrag geht nach Bekanntgabe der vorherigen Frist ein"
      (verifiedAt previous.served.event) (verifiedAt e.application.event),
    (if e.application.event.eventId == e.followingOrder.decision.eventId then
      fact prolongId "Antragseingang und Erlass der Verlängerung beanspruchen dieselbe Ereigniskennung" .disputed
     else .top),
    before prolongId "Der zugeordnete Verlängerungsbeschluss ergeht nach dem Eingang des Antrags"
      (verifiedAt e.application.event) (verifiedAt e.followingOrder.decision),
      fact prolongId "Der Antrag zielt auf die Verlängerung genau dieser früheren gerichtlichen Frist"
        e.appliesToExtendTheSpecificOrder]
    if !documented.established then documented
    else .all [documented,
      (match r.calendar.compareLastDays previous.rawLastDay e.followingOrder.rawLastDay with
      | some order => .check "Mit dem erneuten Beschluss wird dieselbe Frist auf einen späteren Tag verlängert" (order == .lt)
      | none => gap prolongId "Die gerichtliche Frist wird kalendarisch verlängert"),
      .check "Der Eingang des Verlängerungsantrags ist kalendarisch der Reihenfolge zugeordnet"
      (compare previous.served.day e.application.day != .gt &&
        compare e.application.day e.followingOrder.served.day != .gt),
      .any [.all [r.calendar.within e.application.day previous.rawLastDay prolongId,
          r.calendar.within e.followingOrder.served.day previous.rawLastDay prolongId],
        fact prolongId "Die konkret beantragte Verlängerung bleibt trotz zuvor abgelaufenem Endtag rechtlich zulässig"
          e.followingOrder.changeRemainsLegallyAvailableIfPriorTermPassed]]

structure CourtHistory where
  initial : CourtLimit
  extensions : List Extension
  reviewOfThisDeadlineHistoryComplete : Evidence := .unknown
  deriving Repr

structure DeadlineSelection where
  rawLastDay : Deadlines.Date
  order : Option CourtLimit
  known : Guard

private def DeadlineSelection.consider (s : DeadlineSelection) (order : CourtLimit) (accepted : Guard) :
    DeadlineSelection :=
  if !s.known.established then s
  else if accepted.established then ⟨order.rawLastDay,some order,.all [s.known,accepted]⟩
  else if accepted.established false then s
  else {s with known := .all [s.known,accepted]}

def CourtHistory.select (h : CourtHistory) (r : ReviewContext) : DeadlineSelection :=
  let ordinary : DeadlineSelection := ⟨r.statutoryRawLastDay,none,r.identified⟩
  let initial := ordinary.consider h.initial (h.initial.initial r)
  let terminal := h.extensions.foldl (fun s extension => match s.order with
    | none => s
    | some court => s.consider extension.followingOrder (extension.authorized court r)) initial
  let decisions := h.initial.reference :: h.extensions.map (·.followingOrder.reference)
  {terminal with known := .all [terminal.known,
    (if decisions.length == decisions.eraseDups.length then .top
    else fact prolongId "Fristentscheidungen sind im selben Vorgang mehrfach bezeichnet" .disputed),
    fact changeId "Die Akte zu gerichtlichen Fristbestimmungen für genau diesen Anspruch ist vollständig geprüft"
      h.reviewOfThisDeadlineHistoryComplete]}

structure ClaimHistory where
  context : ReviewContext
  deadlineOrders : CaseFile CourtHistory := .unknown
  filings : List JudicialFiling := []
  completeFilingsAtCutoff : Evidence := .unknown
  deriving Repr

def ClaimHistory.selection (h : ClaimHistory) : DeadlineSelection :=
  let r := h.context
  match h.deadlineOrders with
  | .absentAfterReview => ⟨r.statutoryRawLastDay,none,r.identified⟩
  | .documented d .yes => d.select r
  | .documented _ .disputed | .disputed =>
    ⟨r.statutoryRawLastDay,none,fact changeId "Maßgebliche gerichtliche Fristbestimmung ist streitig" .disputed⟩
  | _ => ⟨r.statutoryRawLastDay,none,gap changeId "Ob für den Anspruch eine gerichtliche Fristbestimmung gilt, ist offen"⟩

def ClaimHistory.lastDay (h : ClaimHistory) : Option Deadlines.Date :=
  if h.selection.known.established then h.context.calendar.lastDay h.selection.rawLastDay else none

def JudicialFiling.quantified (f : JudicialFiling) : Guard :=
  match f.quantification with
  | .amount n => .check "Der in dieser Geltendmachung bezifferte Ersatzanspruch ist positiv" (0 < n)
  | .absentAfterReview => .check "Die geprüfte Geltendmachung enthält keinen bezifferten Ersatzanspruch" false
  | .unknown => gap quantifyId "Bezifferung der zugeordneten Geltendmachung liegt innerhalb der gesetzten Frist vor"
  | .disputed => fact quantifyId "Die innerhalb der gesetzten Frist eingegangene Bezifferung ist streitig" .disputed

def ClaimHistory.positionFiledInTime (h : ClaimHistory) (f : JudicialFiling) : Guard :=
  let s := h.selection
  let r := h.context
  let date := f.received.dateProved lapseId
  .all [f.presentedForPosition r.expense.payment r.expense.position lapseId,
    before lapseId "Die Geltendmachung liegt bei oder nach Entstehung des geprüften Ersatzanspruchs"
      (verifiedAt r.accrual.event) (verifiedAt f.received.event) true,
    if s.known.established && date.established then .all [s.known,date,
      .check "Der Vorgang liegt kalendarisch zwischen Entstehung und Bewertungsstichtag"
        (compare r.accrual.day f.received.day != .gt && compare f.received.day r.evaluatedDay != .gt),
      r.calendar.within f.received.day s.rawLastDay lapseId,
      if s.order.isSome then f.quantified else .top]
    else .all [s.known,date]]

private def JudicialFiling.extentConflict (f : JudicialFiling) (source : String) : Guard :=
  fact source "Der bezifferte Teilbetrag widerspricht der Angabe, dieselbe Position vollständig geltend gemacht zu haben"
    (if f.coversExactlyExaminedClaimExtent == .yes || f.coversExactlyExaminedClaimExtent == .disputed then
      .disputed else .no)

def JudicialFiling.fullExtent (f : JudicialFiling) (total : Option Nat) (source : String) : Guard :=
  let covers := fact source "Die Geltendmachung erfasst den gesamten geprüften Anspruch" f.coversExactlyExaminedClaimExtent
  match f.quantification,total with
  | .amount stated,some whole => if stated < whole then f.extentConflict source else covers
  | _,_ => covers

def ClaimHistory.filedInTime (h : ClaimHistory) (f : JudicialFiling) : Guard :=
  .all [h.positionFiledInTime f,f.fullExtent h.context.expense.cents lapseId]

def JudicialFiling.partExtent (f : JudicialFiling) (total : Option Nat) (source : String) : Guard :=
  match f.quantification,total with
  | .amount stated,some whole =>
    if stated > 0 && stated < whole then
      if f.coversExactlyExaminedClaimExtent == .yes || f.coversExactlyExaminedClaimExtent == .disputed then
        f.extentConflict source
      else .check s!"Von der geprüften Position über {whole} Cent sind {stated} Cent beziffert" true
    else .check "Die Erklärung beziffert einen positiven Teilbetrag unter dem geprüften Gesamtbetrag" false
  | _,_ => gap source "Ein möglicher fristwahrend geltend gemachter Teilbetrag ist noch genau zugeordnet und bestimmt"

def ClaimHistory.filedPartInTime (h : ClaimHistory) (f : JudicialFiling) : Guard :=
  .all [h.positionFiledInTime f,f.partExtent h.context.expense.cents lapseId]

def ClaimHistory.preserved (h : ClaimHistory) : Guard := .any (h.filings.map h.filedInTime ++ [
  fact lapseId "Eine weitere fristwahrende Geltendmachung bleibt bis zur vollständigen Prüfung möglich"
    (match h.completeFilingsAtCutoff with | .yes => .no | .disputed => .disputed | _ => .unknown)])

def ClaimHistory.lapsed (h : ClaimHistory) : Guard := .all [
  h.context.identified,h.selection.known,
  (match h.lastDay with
  | some last => .check ("Der Bewertungsstichtag liegt nach dem letzten Fristtag " ++ Deadlines.dateText last)
      (compare last h.context.evaluatedDay == .lt)
  | none => gap lapseId "Ablauf der konkreten Frist ist noch nicht festgestellt"),
  .deny (.any (h.preserved :: h.filings.map h.filedPartInTime))]

def ClaimHistory.findings (h : ClaimHistory) : List (Branch String) :=
  let r := h.context
  let s := h.selection
  let emit := report "adult-care-expense-deadlines" r.expense.position
  let filingFindings (f : JudicialFiling) :=
    let ref := f.received.event.eventId
    let emitFiling := report "adult-care-expense-deadlines" ref
    let total := r.expense.cents
    let presentedPart (source : String) := Guard.all [
      f.presentedForPosition r.expense.payment r.expense.position source,f.partExtent total source]
    [emitFiling "opposes-resident" [courtFilingId]
       "Die gerichtliche Erklärung gilt für den gesamten geprüften Anspruch als Geltendmachung gegen die betreute Person."
       (.all [f.countsAgainstResident r.expense.payment r.expense.position,f.fullExtent total courtFilingId])
       (verifiedAt f.received.event),
     emitFiling "opposes-treasury" [treasuryFilingId]
       "Die gerichtliche Erklärung kann den gesamten geprüften Anspruch auch gegenüber der Staatskasse wahren, falls die Frist eingehalten ist."
       (.all [f.countsAgainstTreasury r.expense.payment r.expense.position,f.fullExtent total treasuryFilingId])
       (verifiedAt f.received.event),
     emitFiling "part-opposes-resident" [courtFilingId]
       "Die gerichtliche Erklärung gilt für den festgestellten Teilbetrag als Geltendmachung gegen die betreute Person."
       (.all [presentedPart courtFilingId,f.residentRoute]) (verifiedAt f.received.event),
     emitFiling "part-opposes-treasury" [treasuryFilingId]
       "Die gerichtliche Erklärung erfasst gegenüber der Staatskasse den festgestellten Teilbetrag. Die Fristwahrung wird gesondert geprüft."
       (presentedPart treasuryFilingId) (verifiedAt f.received.event),
     emitFiling "specified-in-court-set-time" [quantifyId]
       "Die konkret bezifferte Aufwendungsersatzforderung ist innerhalb der gerichtlich bestimmten Frist geltend gemacht."
       (if !s.known.established then s.known else .all [
         .check "Die im Fall maßgebliche Frist ist gerichtlich bestimmt" s.order.isSome,h.filedInTime f])
       (verifiedAt f.received.event),
     emitFiling "specified-part-in-time" (lapseId :: if s.order.isSome then [quantifyId] else [])
       (match f.quantification with
        | .amount part => s!"Die Geltendmachung wahrt den bezifferten Teilbetrag von {part} Cent. Weitere Beträge werden gesondert zugeordnet."
        | _ => "Der Umfang einer möglichen fristgerechten Geltendmachung für einen Teilbetrag ist zu bestimmen.")
       (h.filedPartInTime f)
       (verifiedAt f.received.event)]
  [emit "expense-claim-preserved" [lapseId] "Der Ersatzanspruch wurde innerhalb der maßgeblichen Frist gerichtlich geltend gemacht."
     h.preserved none,
   emit "expense-claim-lapsed" [lapseId]
     ("Der Ersatzanspruch ist nach dem " ++ (h.lastDay.map Deadlines.dateText).getD "noch offenen Fristtag" ++ " erloschen.")
     h.lapsed none,
   emit "active-court-term" [changeId,prolongId]
     ("Der Anspruch unterliegt einer abweichenden gerichtlichen Frist zum " ++
       (h.lastDay.map Deadlines.dateText).getD "noch offenen Endtag" ++ ".")
     (if !s.known.established then s.known else
       .all [s.known,.check "Eine abweichend gesetzte oder verlängerte gerichtliche Frist gilt" s.order.isSome])
     (s.order.bind (fun order => verifiedAt order.served.event))] ++
  (match s.order with
  | none => []
  | some order => [emit "expiry-warning" [warningId]
    "Mit der wirksamen gerichtlichen Fristbestimmung ist über das Erlöschen bei Versäumung belehrt worden."
    (.all [s.known,order.warning r]) (verifiedAt order.served.event)]) ++
  h.filings.flatMap filingFindings

namespace Examples

open Std.Time
open AdultCareExpenseBasis.Examples (standard event holder court context)

private def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Deadlines.Date :=
  PlainDate.ofYearMonthDayClip year month day
private def place := "Hochdorf, Gerichtsstand im Fall"
private def calendar : FilingCalendar := ⟨place,
  [⟨date 2026 4 30,place,.no⟩,⟨date 2025 9 30,place,.no⟩,⟨date 2025 12 31,place,.no⟩,
    ⟨date 2026 2 27,place,.no⟩,⟨date 2026 11 2,place,.no⟩],.yes⟩
private def baseline : ReviewContext :=
  ⟨standard,⟨standard.incurred,date 2025 1 31,.yes⟩,date 2026 5 6,.yes,calendar⟩
private def ordinary : ClaimHistory := ⟨baseline,.absentAfterReview,[],.yes⟩
private def demand (r : ReviewContext) (n : String) (venue : String) (t : Tick) (d : Deadlines.Date)
    (route : FilingRoute := .careCourt) (q : Quantification := .unknown) : JudicialFiling :=
  ⟨r.expense.key,⟨event n holder venue r.expense.position t,d,.yes⟩,route,.yes,q,.yes⟩
private def timely := demand baseline "Eingang A31" court 135 (date 2026 4 30)
private def late := demand baseline "Eingang A32" court 140 (date 2026 5 4)
private def civil := demand baseline "Klage E23" "Amtsgericht Hochdorf, Prozessabteilung" 141
  (date 2026 4 29) (.civilAgainstResident "Amtsgericht Hochdorf, Prozessabteilung" .yes)

private def courtLimit (id : String) (issue effective : Tick) (announced last : Deadlines.Date) (advice : Evidence) :
    CourtLimit :=
  ⟨standard.key,id,event ("E " ++ id) court "Gerichtsakte" id issue,
    ⟨event ("B " ++ id) court holder id effective,announced,.yes⟩,last,.yes,advice,.no⟩
private def shorter := courtLimit "Fristsetzung R1" 98 101 (date 2025 7 3) (date 2025 9 30) .yes
private def prolonged := courtLimit "Fristverlängerung R2" 117 122 (date 2025 9 18) (date 2025 12 31) .yes
private def prolongedAgain := courtLimit "Fristverlängerung R3" 129 132 (date 2025 12 18) (date 2026 2 27) .yes
private def motion (id : String) (prior : String) (t : Tick) (day : Deadlines.Date) : CalendarEvent :=
  ⟨event id holder court prior t,day,.yes⟩
private def extension : Extension :=
  ⟨shorter.reference,motion "Verlängerungsantrag M1" shorter.reference 113 (date 2025 9 10),prolonged,.yes⟩
private def secondExtension : Extension :=
  ⟨prolonged.reference,motion "Verlängerungsantrag M2" prolonged.reference 128 (date 2025 12 9),prolongedAgain,.yes⟩
private def motionAfterDecision : Extension :=
  {extension with application := motion "Antrag nach Erlass" shorter.reference 119 (date 2025 9 17)}
private def motionWhenDecisionIssued : Extension :=
  {extension with application := motion "Antrag zur Erlasszeitmarke" shorter.reference 117 (date 2025 9 17)}
private def withHistory (first : CourtLimit := shorter) (extensions : List Extension := []) : ClaimHistory :=
  {ordinary with deadlineOrders := .documented ⟨first,extensions,.yes⟩ .yes}
private def no (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 22000000

theorem fifteen_months_run_from_actual_accrual_and_known_absence_is_required_for_lapse :
    let notFullyReviewed := {ordinary with completeFilingsAtCutoff := .unknown}
    let conflictingAccrual := {baseline with accrual := {baseline.accrual with
      event := {baseline.accrual.event with event := KinshipAndParentage.Event.known 77}}}
    ordinary.lastDay.map Deadlines.dateText = some "2026-04-30" ∧ ordinary.lapsed.established ∧
    no ({ordinary with filings := [timely]}.lapsed) ∧ ({ordinary with filings := [late]}.lapsed).established ∧
    opened notFullyReviewed.lapsed ∧ opened ({ordinary with deadlineOrders := .unknown}.lapsed) ∧
    opened ({ordinary with context := conflictingAccrual}.lapsed) ∧
    opened (({ordinary with deadlineOrders := .unknown} : ClaimHistory).filedInTime late) := by decide

theorem weekday_rollover_requires_local_holiday_data_only_when_it_affects_timeliness :
    let c := {baseline with
      accrual := {baseline.accrual with day := date 2025 7 31}
      evaluatedDay := date 2026 11 6}
    let early := demand c "Vor dem Wochenende" court 131 (date 2026 10 29)
    let monday := demand c "Am Montag" court 131 (date 2026 11 2)
    let h := {ordinary with context := c}
    let openCalendar := {h with context := {c with calendar := {calendar with holidays := []}}}
    h.lastDay.map Deadlines.dateText = some "2026-11-02" ∧ (h.filedInTime monday).established ∧
    (openCalendar.filedInTime early).established ∧ opened (openCalendar.filedInTime monday) ∧
    opened openCalendar.lapsed := by decide

theorem filing_with_the_caretaking_court_or_against_the_resident_preserves_the_relevant_route :
    let stray := {timely with received := {timely.received with event :=
      {timely.received.event with recipient := "Gemeindeverwaltung"}}}
    let directTreasury := demand baseline "Antrag gegen Staatskasse" court 134 (date 2026 4 15)
      (.judicialAgainstTreasury court .yes)
    let unknownDay := {timely with received := {timely.received with matchesLegalLocalDate := .unknown}}
    (timely.countsAgainstResident standard.payment standard.position).established ∧
    (timely.countsAgainstTreasury standard.payment standard.position).established ∧
    (civil.countsAgainstResident standard.payment standard.position).established ∧
    (civil.countsAgainstTreasury standard.payment standard.position).established ∧
    no (stray.countsAgainstResident standard.payment standard.position) ∧
    no (directTreasury.countsAgainstResident standard.payment standard.position) ∧
    (unknownDay.countsAgainstTreasury standard.payment standard.position).established ∧
    opened (ordinary.filedInTime unknownDay) ∧
    (ordinary.filedInTime directTreasury).established := by decide

theorem a_term_is_only_extended_by_the_matched_court_decision_on_a_made_application :
    let missingMotion := {extension with application := {extension.application with event := {
      extension.application.event with qualified := .no}}}
    let wrongOrder := {extension with priorOrder := "Fremde Frist R7"}
    let lateService := courtLimit "Fristverlängerung R2" 117 122 (date 2025 10 3) (date 2025 12 31) .yes
    let disqualified := {extension with followingOrder := lateService}
    (shorter.initial baseline).established ∧
    (withHistory shorter [extension,secondExtension]).lastDay.map Deadlines.dateText = some "2026-02-27" ∧
    (withHistory shorter [missingMotion]).lastDay.map Deadlines.dateText = some "2025-09-30" ∧
    (withHistory shorter [disqualified]).lastDay.map Deadlines.dateText = some "2025-09-30" ∧
    (withHistory shorter [wrongOrder]).lastDay = none := by decide

theorem later_service_does_not_replace_issuance_after_the_application :
    no (motionAfterDecision.authorized shorter baseline) ∧
    (withHistory shorter [motionAfterDecision]).lastDay.map Deadlines.dateText = some "2025-09-30" ∧
    opened (motionWhenDecisionIssued.authorized shorter baseline) ∧
    (withHistory shorter [motionWhenDecisionIssued]).lastDay = none := by decide

theorem warning_and_quantification_are_separate_from_an_effective_court_limit :
    let noWarning := {shorter with warnedAboutLapseInThisNotice := .no}
    let proper := demand baseline "Bezifferte Ausgabe H21" court 115 (date 2025 9 30) .careCourt (.amount 1800)
    let missing := {proper with quantification := .absentAfterReview}
    let unknown := {proper with quantification := .unknown}
    let h := withHistory noWarning
    (shorter.warning baseline).established ∧ no (noWarning.warning baseline) ∧
    (noWarning.initial baseline).established ∧ (h.filedInTime proper).established ∧
    no (h.filedInTime missing) ∧ opened (h.filedInTime unknown) ∧
    ({h with filings := [missing]}.lapsed).established ∧ opened ({h with filings := [unknown]}.lapsed) := by decide

private def filingForPart (coversFull : Evidence) : JudicialFiling :=
  {demand baseline "Teilantrag über 1 Cent" court 115 (date 2025 9 30) .careCourt (.amount 1) with
    coversExactlyExaminedClaimExtent := coversFull}

private def directTreasuryPart : JudicialFiling :=
  {filingForPart .no with route := .judicialAgainstTreasury court .yes}

theorem a_quantified_part_does_not_preserve_the_whole_expense_or_prove_it_has_all_lapsed :
    let partFiling := filingForPart .no
    let inconsistent := filingForPart .yes
    let recognized := {withHistory shorter with filings := [partFiling]}
    let contested := {withHistory shorter with filings := [inconsistent]}
    no recognized.preserved ∧ (recognized.filedPartInTime partFiling).established ∧ no recognized.lapsed ∧
    opened contested.preserved ∧ contested.preserved.gaps.any (·.evidence == .disputed) ∧
    opened (contested.filedPartInTime inconsistent) ∧ opened contested.lapsed := by decide

private def filingFinding (history : ClaimHistory) (name : String) : Guard :=
  ((history.findings.find? (fun branch => branch.id == "adult-care-expense-deadlines-" ++ name)).map
    (·.guard)).getD .bottom

theorem the_two_filing_fictions_preserve_only_the_matching_claim_extent :
    let inconsistent := {withHistory shorter with filings := [filingForPart .yes]}
    let part := {withHistory shorter with filings := [filingForPart .no]}
    let direct := {withHistory shorter with filings := [directTreasuryPart]}
    let resident := filingFinding inconsistent "opposes-resident"
    let treasury := filingFinding inconsistent "opposes-treasury"
    opened resident ∧ resident.gaps.any (·.evidence == .disputed) ∧
    opened treasury ∧ treasury.gaps.any (·.evidence == .disputed) ∧
    no (filingFinding part "opposes-resident") ∧ no (filingFinding part "opposes-treasury") ∧
    (filingFinding part "part-opposes-resident").established ∧
    (filingFinding part "part-opposes-treasury").established ∧
    no (filingFinding direct "part-opposes-resident") ∧
    (filingFinding direct "part-opposes-treasury").established := by decide +kernel

private def row (id description : String) (h : ClaimHistory) : PackageCase :=
  ⟨"AUFWANDSFRIST-" ++ id,description,h.findings,some context.asOf,[],
    ["Bewertungsdatum " ++ Deadlines.dateText h.context.evaluatedDay]⟩

def cases : List PackageCase :=
  let delayed := {baseline with
    accrual := {baseline.accrual with day := date 2025 7 31}
    evaluatedDay := date 2026 11 6 }
  let noHolidays := {delayed with calendar := {calendar with holidays := []}}
  let monday := demand delayed "Montagseingang" court 134 (date 2026 11 2)
  let paid := demand baseline "Bezifferte Ausgabe H21" court 115 (date 2025 9 30) .careCourt (.amount 1800)
  let withEarlyEnd := withHistory shorter
  [
    row "STATUTORY-TERM-TIMELY" "Der gerichtliche Eingang fällt auf den aus dem Entstehungsereignis berechneten letzten Tag." {ordinary with filings := [timely]},
    row "STATUTORY-TERM-MISSED" "Die vollständige gerichtliche Akte enthält nur einen Eingang nach Ablauf der Fünfzehnmonatsfrist." {ordinary with filings := [late]},
    row "NO-CLAIM-FILING-REVIEW" "Nach vollständiger Prüfung fehlt jede gerichtliche Geltendmachung." ordinary,
    row "FILING-RECORD-INCOMPLETE" "Die Akte zum gerichtlichen Eingang wurde noch nicht vollständig geprüft." {ordinary with completeFilingsAtCutoff := .unknown},
    row "LOCAL-WEEKEND-ROLLOVER" "Der unverschobene letzte Tag fällt auf einen Samstag. Die Einreichung am belegten folgenden Werktag ist rechtzeitig." {ordinary with context := delayed,filings := [monday]},
    row "LOCAL-CALENDAR-UNKNOWN" "Beim Eingang nach dem unverschobenen Ende bleibt der Status des nächsten Montags im örtlichen Feiertagskalender offen." {ordinary with context := noHolidays,filings := [monday]},
    row "CIVIL-CLAIM-COUNTS-AGAINST-TREASURY" "Eine vor Ablauf gerichtlich gegen die betreute Person geltend gemachte Forderung wurde nachgewiesen." {ordinary with filings := [civil]},
    row "WRONG-FILING-RECIPIENT" "Das Schreiben an die Gemeindeverwaltung ist keine Geltendmachung beim Betreuungsgericht."
      {ordinary with filings := [{timely with received := {timely.received with event := {timely.received.event with recipient := "Gemeindeverwaltung"}}}]},
    row "SHORTENED-TERM-WITH-WARNING" "Das Gericht hat die Frist wirksam verkürzt und mit der Bekanntgabe über das Erlöschen belehrt." withEarlyEnd,
    row "EXTENDED-TERM-ON-APPLICATION" "Zwei getrennte, dokumentierte Anträge gehen rechtzeitig ein. Die Verlängerungen werden jeweils vor dem bisherigen Ablauf wirksam." (withHistory shorter [extension,secondExtension]),
    row "EXTENSION-ISSUED-BEFORE-APPLICATION" "Der Antrag geht erst nach Erlass des bezeichneten Verlängerungsbeschlusses ein. Dessen spätere Bekanntgabe ändert diese Reihenfolge nicht." (withHistory shorter [motionAfterDecision]),
    row "EXTENSION-APPLICATION-ORDER-OPEN" "Für Erlass und Antragseingang ist dieselbe Zeitmarke belegt. Ihre genaue Reihenfolge ist offen." (withHistory shorter [motionWhenDecisionIssued]),
    row "NO-PROVEN-EXTENSION-APPLICATION" "Die spätere Entscheidung wird ohne einen rechtlich bestätigten passenden Antrag zur Auswertung gestellt." (withHistory shorter [{extension with appliesToExtendTheSpecificOrder := .unknown}]),
    row "REQUIRED-WARNING-MISSING" "Die wirksame gerichtliche Frist wurde ohne die gebotene Belehrung bekannt gegeben." (withHistory {shorter with warnedAboutLapseInThisNotice := .no}),
    row "COURT-TERM-QUANTIFIED" "Der Ersatzanspruch wird innerhalb der gerichtlich bestimmten Frist beziffert." {withEarlyEnd with filings := [paid]},
    row "COURT-TERM-PARTIAL-AMOUNT" "Innerhalb der Gerichtsfrist wird für eine festgestellte Position über 18 Euro ausdrücklich nur 1 Cent beantragt." {withEarlyEnd with filings := [filingForPart .no]},
    row "COURT-TERM-DIRECT-TREASURY-PART" "Der ausdrücklich auf 1 Cent begrenzte gerichtliche Antrag richtet sich auf einem festgestellten zulässigen Weg unmittelbar gegen die Staatskasse." {withEarlyEnd with filings := [directTreasuryPart]},
    row "COURT-TERM-QUANTIFICATION-DISPUTED" "Für eine Position über 18 Euro ist ein Antrag über 1 Cent belegt. Zugleich ist die Geltendmachung des gesamten Anspruchs angegeben." {withEarlyEnd with filings := [filingForPart .yes]},
    row "COURT-TERM-UNQUANTIFIED" "Die innerhalb der wirksamen Gerichtsfrist geltend gemachte Forderung ist nach Aktenprüfung unbeziffert." {withEarlyEnd with filings := [{paid with quantification := .absentAfterReview}]},
    row "COURT-TERM-AMOUNT-OPEN" "Ob die gerichtliche Geltendmachung den Ersatzanspruch beziffert, bleibt offen." {withEarlyEnd with filings := [{paid with quantification := .unknown}]}
  ]

end Examples

def package : Package := ⟨"adult-care-expenses","Aufwendungsersatz und Anspruchswahrung nach § 1877 BGB",
  AdultCareExpenseBasis.Examples.cases ++ Examples.cases⟩

end GermanLegalLean.BGB.AdultCareExpenseDeadlines
