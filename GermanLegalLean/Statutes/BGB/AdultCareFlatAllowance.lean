import GermanLegalLean.Statutes.BGB.AdultCareExpenseDeadlines

namespace GermanLegalLean.BGB.AdultCareFlatAllowance

open AdultCareAppointment
open AdultCareRemuneration (PaymentReview PaymentKey)
open AdultCareExpenseBasis (ExpenseKey)
open AdultCareExpenseDeadlines (CalendarEvent FilingCalendar JudicialFiling)
open AdultCareJudicialOversight (OfficeKey)
open AdultCareApprovalProcedure (CaseFile before)
open AdultCareDepositBlocking (verifiedAt verifiedEvent)
open AdultCareTransactionApprovals (fact gap report)
open Std.Time

abbrev allowanceId := "bgb.1878.1.1.flat-allowance-for-unremunerated-care"
abbrev annualRateId := "bgb.1878.1.2.eighteen-times-witness-hour"
abbrev creditsId := "bgb.1878.1.3.reduce-by-advance-or-reimbursement-already-received"
abbrev allAppointeesId := "bgb.1878.2.1.each-appointed-caretaker-may-claim"
abbrev substituteId := "bgb.1878.2.2.substitute-only-for-actual-work"
abbrev ordinaryDueId := "bgb.1878.3.1.annual-payment-after-first-year"
abbrev endingDueId := "bgb.1878.3.2.partial-year-payment-on-office-end"
abbrev partialMonthId := "bgb.1878.3.2.started-month-counts-as-complete"
abbrev expiryId := "bgb.1878.4.1.lapse-six-months-after-accrual-year"
abbrev presentationId := "bgb.1878.4.2.judicial-filing-equivalence"
abbrev reportId := "bgb.1878.4.3.annual-report-deemed-subsequent-application"
abbrev waiverId := "bgb.1878.4.3.express-waiver-bars-deemed-report-application"

def witnessHourlyCapCents : Nat := 2500
def annualCents : Nat := 18 * witnessHourlyCapCents

inductive YearEnding where
  | completed (sameOfficeOperativeUntilAnniversary : Evidence)
  | earlyOfficeEnd (legalEnd : CalendarEvent)
  | unknown
  | disputed
  deriving Repr

/-- Rechtlich bestimmter Jahreswechsel dieses Amts. Der Kalendertag ist der
    Jahrestag selbst oder der erste Zeitpunkt des nächsten Tages. -/
structure AnniversaryBoundary where
  office : OfficeKey
  appointmentEvent : String
  completedYears : Nat
  atTime : Tick
  atStartOfFollowingDay : Bool := false
  deriving Repr

structure CareYear where
  payment : PaymentReview
  appointment : CalendarEvent
  afterCompletedYears : Nat
  ending : YearEnding
  assessedDay : Deadlines.Date
  assessingDateProved : Evidence
  currentVersionAppliesToClaim : Evidence := .unknown
  openingBoundary : CaseFile AnniversaryBoundary := .unknown
  closingBoundary : CaseFile AnniversaryBoundary := .unknown
  deriving Repr

def CareYear.anniversary (y : CareYear) (years : Nat) : Deadlines.Date :=
  y.appointment.day.addMonthsClip (Month.Offset.ofNat (12 * years))

def CareYear.startedOn (y : CareYear) : Deadlines.Date := y.anniversary y.afterCompletedYears
def CareYear.endsOrdinarily (y : CareYear) : Deadlines.Date := y.anniversary (y.afterCompletedYears + 1)

private def AnniversaryBoundary.civilDay (boundary : AnniversaryBoundary) (nominal : Deadlines.Date) :
    Deadlines.Date :=
  if boundary.atStartOfFollowingDay then nominal.addDays 1 else nominal

private def CareYear.boundaryEvidence (y : CareYear) (years : Nat) (source : String)
    (file : CaseFile AnniversaryBoundary) : Guard :=
  let question := "Die rechtlich maßgebliche Zeitgrenze ist für dieses Amt und diesen Jahrestag festgestellt"
  match file with
  | .documented b proof =>
    if b.office != OfficeKey.of y.payment.office || b.appointmentEvent != y.appointment.event.eventId ||
        b.completedYears != years then gap source question
    else if proof == .yes && ((verifiedAt y.appointment.event).any (fun t => b.atTime ≤ t)) then
      fact source "Die belegte Jahresgrenze liegt beim oder vor dem Wirksamwerden der Bestellung" .disputed
    else if proof == .disputed then fact source question .disputed
    else if proof == .yes then fact source question .yes
    else gap source question
  | .disputed => fact source question .disputed
  | _ => gap source question

private def CareYear.reachedAnniversary (y : CareYear) (years : Nat) (file : CaseFile AnniversaryBoundary)
    (day : Deadlines.Date) (atTime : Option Tick) (source label : String)
    (sameTickSuffices : Bool := true) : Guard :=
  let nominal := y.anniversary years
  let proof := y.boundaryEvidence years source file
  if proof.gaps.any (·.evidence == .disputed) then proof
  else match file.data? with
  | some b => if proof.established then
      let dayOrder := compare day (b.civilDay nominal)
      match atTime with
      | some point =>
        let timeOrder := compare point b.atTime
        if (dayOrder == .lt && timeOrder != .lt) || (dayOrder == .gt && timeOrder != .gt) ||
            (b.atStartOfFollowingDay && dayOrder == .eq && timeOrder == .lt) then
          fact source "Belegter Kalendertag und Zeitmarke widersprechen einander an der Jahresgrenze" .disputed
        else .all [proof, before source label (some b.atTime) atTime sameTickSuffices]
      | none =>
        if dayOrder != .eq then .check label (dayOrder == .gt)
        else if b.atStartOfFollowingDay && sameTickSuffices then .top
        else gap source label
    else if day == nominal then proof
    else .check label (compare day nominal == .gt)
  | none => if day == nominal then proof else .check label (compare day nominal == .gt)

private def CareYear.closingReached (y : CareYear) (day : Deadlines.Date) (atTime : Option Tick)
    (source label : String) (sameTickSuffices : Bool := true) : Guard :=
  y.reachedAnniversary (y.afterCompletedYears + 1) y.closingBoundary day atTime source label sameTickSuffices

private def CareYear.openingPassed (y : CareYear) (day : Deadlines.Date) (atTime : Option Tick)
    (source : String) (sameTickSuffices : Bool := false) : Guard :=
  let label := "Das konkrete Betreuungsjahr hat zu diesem Zeitpunkt begonnen"
  if y.afterCompletedYears == 0 then .all [
    .check label (compare day y.appointment.day != .lt),
    before source label (verifiedAt y.appointment.event) atTime sameTickSuffices]
  else y.reachedAnniversary y.afterCompletedYears y.openingBoundary day atTime source label sameTickSuffices

private def CareYear.determinedClosingDay (y : CareYear) : Option Deadlines.Date :=
  if (y.boundaryEvidence (y.afterCompletedYears + 1) ordinaryDueId y.closingBoundary).established then
    y.closingBoundary.data?.map (·.civilDay y.endsOrdinarily)
  else none

private def CareYear.coherentBoundaries (y : CareYear) (source : String) : Guard :=
  if y.afterCompletedYears == 0 then .top else
    match y.openingBoundary.data?,y.closingBoundary.data? with
    | some opening,some closing =>
      if (y.boundaryEvidence y.afterCompletedYears source y.openingBoundary).established &&
          (y.boundaryEvidence (y.afterCompletedYears + 1) source y.closingBoundary).established &&
          closing.atTime ≤ opening.atTime then
        fact source "Die belegte Jahresgrenze liegt beim oder vor dem belegten Beginn dieses Betreuungsjahrs" .disputed
      else .top
    | _,_ => .top

def CareYear.identified (y : CareYear) (source : String) : Guard :=
  let c := y.payment.care.context
  let o := y.payment.office
  let a := y.appointment.event
  .all [y.payment.identified source,
    (verifiedEvent a).forSubject c a.actor o.order.reference source
      "Rechtlich wirksame Bestellung dieses Betreuers ist dem Beginn des Zeitraums zugeordnet" c.asOf,
    y.appointment.dateProved source,
    (match o.effectTime,verifiedAt a with
    | some time,some marked =>
      if time == marked then .top
      else fact source "Für dieselbe wirksame Bestellung sind unterschiedliche Zeitmarken belegt" .disputed
    | _,_ => gap source "Wirksamkeitszeit der Bestellung und ihr kalendarischer Tag sind nachgewiesen"),
    fact source "Datum zum konkreten Bewertungszeitpunkt ist belegt" y.assessingDateProved,
    if y.assessingDateProved == .yes && (y.appointment.dateProved source).established &&
      (compare y.assessedDay y.appointment.day == .lt ||
        (verifiedAt a == some c.asOf && y.assessedDay != y.appointment.day)) then
      fact source "Datum der Bestellung und Bewertungsdatum widersprechen der belegten Zeitfolge" .disputed
    else .top,
    y.coherentBoundaries source,
    fact source "Die geprüfte Fassung von § 1878 ist zeitlich gerade auf diesen Anspruch anzuwenden" y.currentVersionAppliesToClaim]

def CareYear.ordinaryDue (y : CareYear) : Guard := .all [y.identified ordinaryDueId,
  match y.ending with
  | .completed held => .all [fact ordinaryDueId "Dasselbe wirksame Amt besteht bis zum vollständigen Ende dieses Betreuungsjahrs" held,
    y.closingReached y.assessedDay (some y.payment.care.context.asOf) ordinaryDueId
      "Das volle Betreuungsjahr ist zum konkreten Bewertungszeitpunkt abgelaufen"]
  | .earlyOfficeEnd .. => .bottom
  | .unknown => gap ordinaryDueId "Ein früheres Ende des Amtes im Betreuungsjahr ist geprüft"
  | .disputed => fact ordinaryDueId "Ein früheres Ende des Amtes im Betreuungsjahr ist streitig" .disputed]

def CareYear.endingDue (y : CareYear) : Guard := .all [y.identified endingDueId,
  match y.ending with
  | .earlyOfficeEnd d =>
    let c := y.payment.care.context
    .all [(verifiedEvent d.event).forSubject c d.event.actor y.payment.office.order.reference endingDueId
      "Wirksames Ende genau dieses Amts ist für das angefangene Betreuungsjahr belegt" c.asOf,
      d.dateProved endingDueId,
      if d.event.eventId == y.appointment.event.eventId then
        fact endingDueId "Bestellung und späteres Amtsende beanspruchen dieselbe Ereigniskennung" .disputed
      else .top,
      before endingDueId "Ende des Amtes liegt nach der wirksamen Bestellung"
        (verifiedAt y.appointment.event) (verifiedAt d.event),
      y.openingPassed d.day (verifiedAt d.event) endingDueId,
      .deny (y.closingReached d.day (verifiedAt d.event) endingDueId
        "Das Betreuungsjahr war beim Amtsende bereits abgelaufen" false),
      if (d.dateProved endingDueId).established && y.assessingDateProved == .yes &&
          verifiedAt d.event == some c.asOf && d.day != y.assessedDay then
        fact endingDueId "Amtsende und Bewertung teilen eine Zeitmarke mit verschiedenen Kalendertagen" .disputed
      else .check "Das Ende des Amtes liegt spätestens beim Bewertungsdatum" (compare d.day y.assessedDay != .gt)]
  | .completed _ => .bottom
  | .unknown => gap endingDueId "Das genaue Ende des Amts im Betreuungsjahr ist aufgeklärt"
  | .disputed => fact endingDueId "Das Ende des Amts im Betreuungsjahr ist streitig" .disputed]

def CareYear.countBegunMonths (y : CareYear) (endDay : Deadlines.Date) : Nat :=
  1 + ((List.range 11).filter (fun i =>
    let boundary := y.appointment.day.addMonthsClip (Month.Offset.ofNat (12 * y.afterCompletedYears + i + 1))
    compare boundary endDay == .lt)).length

def CareYear.dueSpan (y : CareYear) : Option (Deadlines.Date × Nat) :=
  if y.ordinaryDue.established then some (y.determinedClosingDay.getD y.endsOrdinarily,12)
  else if y.endingDue.established then
    match y.ending with
    | .earlyOfficeEnd finish => some (finish.day,y.countBegunMonths finish.day)
    | _ => none
  else none

private def CareYear.consistentWithOfficeEvents (y : CareYear) (event : CalendarEvent) (source : String) : Guard :=
  let consistentWith (officeEvent : CalendarEvent) : Guard :=
    if !event.event.eventId.isEmpty && event.event.eventId == officeEvent.event.eventId then
      fact source "Ein gesondert zu belegender Vorgang beansprucht dieselbe Ereigniskennung wie Bestellung oder Amtsende"
        .disputed
    else if (event.dateProved source).established && (officeEvent.dateProved source).established then
      match verifiedAt event.event,verifiedAt officeEvent.event with
      | some time,some officeTime =>
        let times := compare time officeTime
        let days := compare event.day officeEvent.day
        if (times == .lt && days == .gt) || (times == .gt && days == .lt) ||
          (times == .eq && days != .eq) then
          fact source "Kalenderdatum und Zeitmarke widersprechen der belegten Reihenfolge zum Amtsereignis" .disputed
        else .top
      | _,_ => .top
    else .top
  .all [consistentWith y.appointment,
    match y.ending with | .earlyOfficeEnd ending => consistentWith ending | _ => .top]

structure PartOfYear where
  scope : ExpenseKey
  checkedForCycle : Nat
  actualWork : CalendarEvent
  allowedNumerator : Nat
  allowedDenominator : Nat
  exactActivityShareLegallyDetermined : Evidence := .unknown
  deriving Repr

def PartOfYear.approved (p : PartOfYear) (y : CareYear) (key : ExpenseKey) : Guard :=
  if p.scope != key || p.checkedForCycle != y.afterCompletedYears then
    gap substituteId "Zeitanteil der tatsächlichen Verhinderungstätigkeit ist genau diesem Anspruch und Betreuungsjahr zugeordnet"
  else
    let c := y.payment.care
    let chronology := y.consistentWithOfficeEvents p.actualWork substituteId
    .all [(verifiedEvent p.actualWork.event).forSubject c.context y.payment.office.order.holder key.position
      substituteId "Die konkrete Tätigkeit als Verhinderungsbetreuer ist belegt" c.context.asOf,
      p.actualWork.dateProved substituteId,
      chronology,
      (if chronology.established then .all [
        (match y.ending with
        | .earlyOfficeEnd ending => before substituteId "Die Tätigkeit erfolgt vor Beendigung des konkreten Amts"
            (verifiedAt p.actualWork.event) (verifiedAt ending.event)
        | _ => .top),
        y.openingPassed p.actualWork.day (verifiedAt p.actualWork.event) substituteId true,
        .deny (y.closingReached p.actualWork.day (verifiedAt p.actualWork.event) substituteId
          "Das Betreuungsjahr war bei der konkreten Tätigkeit bereits abgelaufen")]
      else .top),
      if (y.dueSpan).isSome then .top
      else gap substituteId "Das für die quotierte Verhinderungstätigkeit maßgebliche Betreuungsjahr steht fest",
      .check "Der festgestellte positive Tätigkeitsanteil ist höchstens der ganze Zeitraum"
        (0 < p.allowedNumerator && p.allowedNumerator ≤ p.allowedDenominator),
      fact substituteId "Der Anteil bildet nach rechtlicher Prüfung nur die tatsächlichen Tätigkeitszeiten ab"
        p.exactActivityShareLegallyDetermined]

inductive AllowanceRole where
  | regular
  | preventionCaretaker (appointmentUnder1817IV : Evidence) (activity : CaseFile PartOfYear)
  | unknown
  | disputed
  deriving Repr

structure AllowanceReview where
  year : CareYear
  claim : String
  role : AllowanceRole
  noRemunerationForThisCare : Evidence := .unknown
  deriving Repr

def AllowanceReview.key (r : AllowanceReview) : ExpenseKey := ⟨r.year.payment.key,r.claim⟩

def AllowanceReview.eligible (r : AllowanceReview) : Guard := .all [
  r.year.identified allowanceId,r.year.payment.regime .volunteerBgb,
  .check "Die Pauschale gehört zur einzeln bezeichneten Betreuung und Abrechnungsperiode" !r.claim.isEmpty,
  fact allowanceId "Für die Führung dieser konkreten Betreuung erhält der Betreuer im geprüften Umfang keine Vergütung"
    r.noRemunerationForThisCare,
  match r.role with
  | .regular => .top
  | .preventionCaretaker appointed activity => .all [
    .fact "Die Bestellung zum Verhinderungsbetreuer nach § 1817 Absatz 4 ist rechtlich belegt"
      appointed [substituteId,"bgb.1817.4.1.precautionary-appointee-for-factual-hindrance"],
    activity.check substituteId "Tatsächliche Tätigkeit während der Vertretung ist nachgewiesen"
      (·.approved r.year r.key)]
  | .unknown => gap substituteId "Einordnung als Hauptbetreuer, weiterer regulärer Betreuer oder Verhinderungsbetreuer ist geklärt"
  | .disputed => fact substituteId "Form der Bestellung zur Betreuung ist streitig" .disputed]

def AllowanceReview.due (r : AllowanceReview) : Guard := .all [
  r.eligible,.any [r.year.ordinaryDue,r.year.endingDue]]

def AllowanceReview.grossCents (r : AllowanceReview) : Option Nat := do
  if !r.due.established then none else
    let (_,months) ← r.year.dueSpan
    let gross := annualCents * months / 12
    match r.role with
    | .preventionCaretaker _ activity => do
      let p ← activity.data?
      let scaled := gross * p.allowedNumerator
      if scaled % p.allowedDenominator == 0 then some (scaled / p.allowedDenominator) else none
    | .regular => some gross
    | _ => none

inductive ReceiptType where
  | advance | reimbursement
  deriving Repr

structure PriorReceipt where
  forAllowance : ExpenseKey
  amountCents : Nat
  money : CalendarEvent
  kind : ReceiptType
  actuallyPaidForExpensesOfThisPeriod : Evidence := .unknown
  checkedForCycle : Nat
  deriving Repr

def PriorReceipt.credited (p : PriorReceipt) (r : AllowanceReview) : Guard :=
  let c := r.year.payment.care.context
  let actor := p.money.event.actor
  if p.forAllowance != r.key || p.checkedForCycle != r.year.afterCompletedYears then
    gap creditsId "Empfangene Zahlung gehört zur konkreten Aufwandsposition und genau diesem Betreuungsjahr"
  else .all [(verifiedEvent p.money.event).forSubject c actor r.claim creditsId
      "Vorschuss oder Ersatz wurde tatsächlich gezahlt" c.asOf,
    p.money.event.forRecipient r.year.payment.office.order.holder creditsId,p.money.dateProved creditsId,
    r.year.consistentWithOfficeEvents p.money creditsId,
    .check "Der tatsächlich erhaltene und der Position zugeordnete Betrag ist positiv" (0 < p.amountCents),
    .check "Belegter Zahlungseingang liegt spätestens am Bewertungsdatum"
      (compare p.money.day r.year.assessedDay != .gt),
    fact creditsId "Der bekannte Zahlungseingang betrifft die von der Pauschale umfassten Aufwendungen"
      p.actuallyPaidForExpensesOfThisPeriod]

structure CreditReview where
  receipts : List PriorReceipt
  inventoryComplete : Evidence := .unknown
  deriving Repr

def CreditReview.checked (p : CreditReview) (r : AllowanceReview) : Guard :=
  let ids := p.receipts.map (·.money.event.eventId)
  if ids.length != ids.eraseDups.length then fact creditsId "Derselbe Zahlungsvorgang ist mehrfach vorhanden" .disputed
  else .all [fact creditsId "Alle anzurechnenden Zahlungen für diesen Pauschalzeitraum sind geprüft"
      p.inventoryComplete,
    .all (p.receipts.map (·.credited r))]

def AllowanceReview.netCents (r : AllowanceReview) (p : CreditReview) : Option Nat :=
  if (p.checked r).established then
    r.grossCents.map (fun gross => gross - (p.receipts.map (·.amountCents)).sum)
  else none

structure ReportApplication where
  earlierClaim : JudicialFiling
  earlierCycle : Nat
  earlierExplicitClaimForThisContinuingOffice : Evidence := .unknown
  report : CalendarEvent
  statutoryAnnualReportForThisPeriod : Evidence := .unknown
  expressWaiver : CaseFile CalendarEvent := .unknown
  deriving Repr

def ReportApplication.waiver (f : ReportApplication) (r : AllowanceReview) : Guard :=
  f.expressWaiver.check waiverId "Ein eindeutiger Verzicht auf spätere Geltendmachung ist nachgewiesen" fun w =>
    let c := r.year.payment.care
    .all [(verifiedEvent w.event).forSubject c.context r.year.payment.office.order.holder r.claim waiverId
      "Der Verzicht erfasst weitere Anträge auf genau diese Pauschale" c.context.asOf,
      w.event.forRecipient c.court waiverId,w.dateProved waiverId,
      r.year.consistentWithOfficeEvents w waiverId,
      if w.event.eventId == f.report.event.eventId then
        if verifiedAt w.event == verifiedAt f.report.event && w.day == f.report.day then .top
        else fact waiverId "Dieselbe Eingabe wird als Verzicht und Bericht mit verschiedenen Zeiten geführt" .disputed
      else before waiverId "Der gesonderte Verzicht geht vor dem späteren Jahresbericht ein"
        (verifiedAt w.event) (verifiedAt f.report.event)]

def ReportApplication.deemed (f : ReportApplication) (r : AllowanceReview) : Guard :=
  let c := r.year.payment.care
  let previous := f.earlierClaim.expense
  let earlierReceipt := f.earlierClaim.received
  let earlierChronology := r.year.consistentWithOfficeEvents earlierReceipt reportId
  .all [
    r.year.identified reportId,
    f.earlierClaim.presented r.year.payment previous.position reportId,
    earlierReceipt.dateProved reportId,earlierChronology,
    if earlierChronology.established then
      before reportId "Der ausdrückliche Erstantrag geht erst nach dem Wirksamwerden dieses Amts ein"
        (verifiedAt r.year.appointment.event) (verifiedAt earlierReceipt.event)
    else .top,
    .check "Der frühere ausdrückliche Antrag gehört zu derselben Bestellung in einem früheren Betreuungsjahr"
      (f.earlierCycle < r.year.afterCompletedYears),
    fact reportId "Die frühere ausdrücklich geltend gemachte Forderung war die Pauschale für genau dieses fortdauernde Amt"
      f.earlierExplicitClaimForThisContinuingOffice,
    (verifiedEvent f.report.event).forSubject c.context r.year.payment.office.order.holder r.claim reportId
      "Der tatsächliche Eingang des Jahresberichts für die konkrete Abrechnungsperiode ist belegt" c.context.asOf,
    f.report.event.forRecipient c.court reportId,f.report.dateProved reportId,
    r.year.consistentWithOfficeEvents f.report reportId,
    if f.earlierClaim.received.event.eventId == f.report.event.eventId then
      fact reportId "Früherer ausdrücklicher Antrag und späterer Jahresbericht beanspruchen dieselbe Ereigniskennung" .disputed
    else .top,
    before reportId "Der Jahresbericht folgt der früheren ausdrücklichen gerichtlichen Geltendmachung"
      (verifiedAt f.earlierClaim.received.event) (verifiedAt f.report.event),
    .fact "Dokument ist der gesetzlich vorgesehene Jahresbericht für genau diesen Folgeantrag"
      f.statutoryAnnualReportForThisPeriod [reportId,"bgb.1863.3.1.annual-report-on-personal-circumstances"],
    .deny (f.waiver r)]

structure ClaimReview where
  allowance : AllowanceReview
  calendar : FilingCalendar
  explicit : List JudicialFiling := []
  reports : List ReportApplication := []
  completeCourtReview : Evidence := .unknown
  credits : CreditReview := ⟨[],.unknown⟩
  deriving Repr

def ClaimReview.rawDeadline (q : ClaimReview) : Option Deadlines.Date :=
  let y := q.allowance.year
  y.dueSpan.bind fun (born,_) =>
    if y.ordinaryDue.established && y.determinedClosingDay.isNone && born.year != (born.addDays 1).year then none
    else some ((PlainDate.ofYearMonthDayClip born.year 12 31).addMonthsClip (Month.Offset.ofNat 6))

def ClaimReview.timely (q : ClaimReview) (when : CalendarEvent) : Guard :=
  let r := q.allowance
  let chronology := r.year.consistentWithOfficeEvents when expiryId
  .all [r.due,when.dateProved expiryId,
    chronology,
    (if chronology.established then match r.year.ending with
    | .earlyOfficeEnd ending => before expiryId "Die Geltendmachung erfolgt beim oder nach dem Amtsende"
        (verifiedAt ending.event) (verifiedAt when.event) true
    | .completed _ => r.year.closingReached when.day (verifiedAt when.event) expiryId
        "Das volle Betreuungsjahr ist beim Eingang der Geltendmachung bereits abgelaufen"
    | _ => .top else .top),
    match r.year.dueSpan,q.rawDeadline with
    | some (accrual,_),some last => .all [
      .check "Geltendmachung liegt kalendarisch zwischen Anspruchsentstehung und Stichtag"
        (compare accrual when.day != .gt && compare when.day r.year.assessedDay != .gt),
      q.calendar.within when.day last expiryId]
    | _,_ => gap expiryId "Entstehungsjahr und letzter Fristtag sind festgestellt"]

def ClaimReview.wholeClaimFiled (q : ClaimReview) (claim : JudicialFiling) : Guard :=
  let r := q.allowance
  .all [claim.countsAgainstTreasury r.year.payment r.claim,q.timely claim.received,
    claim.fullExtent (r.netCents q.credits) expiryId]

def ClaimReview.partClaimFiled (q : ClaimReview) (claim : JudicialFiling) : Guard :=
  let r := q.allowance
  .all [claim.presentedForPosition r.year.payment r.claim expiryId,q.timely claim.received,
    claim.partExtent (r.netCents q.credits) expiryId]

def ClaimReview.preserved (q : ClaimReview) : Guard :=
  let r := q.allowance
  .any ((q.explicit.map q.wholeClaimFiled) ++
    (q.reports.map fun report => .all [report.deemed r,q.timely report.report]) ++
    [fact expiryId "Eine weitere fristwahrende Erklärung ist nach dem Aktenstand noch möglich"
      (match q.completeCourtReview with | .yes => .no | .disputed => .disputed | _ => .unknown)])

def ClaimReview.lapsed (q : ClaimReview) : Guard := .all [q.allowance.due,
  .deny (.any (q.preserved :: q.explicit.map q.partClaimFiled)),
  (match q.allowance.netCents q.credits with
  | some n => .check "Von der Pauschale verbleibt eine offene Forderung" (0 < n)
  | none => .top),
  match q.rawDeadline.bind q.calendar.lastDay with
  | some last => .check "Nach dem maßgeblichen Ablaufzeitpunkt ist keine rechtzeitige gerichtliche Geltendmachung erfolgt"
      (compare last q.allowance.year.assessedDay == .lt)
  | none => gap expiryId "Verbindliches Fristende ist im örtlichen Kalender noch nicht bestimmt"]

def ClaimReview.findings (q : ClaimReview) : List (Branch String) :=
  let r := q.allowance
  let y := r.year
  let emit := report "adult-care-flat-allowance" r.claim
  let amount (cents : Option Nat) := cents.elim "ein noch nicht bestimmter Betrag" (fun n => s!"{n} Cent")
  let afterDeduction : Guard := .all [r.due,q.credits.checked r,
    if (r.grossCents).isSome then .top
    else gap creditsId "Nettohöhe setzt einen festgestellten Centbetrag vor der Anrechnung voraus"]
  let earlierMonthText := (y.dueSpan.map (fun (_,months) => s!"Die zeitanteilige Pauschale umfasst {months} begonnene Monate.")).getD
    "Die Anzahl anzurechnender Monate ist noch zu bestimmen."
  [emit "eligible-claim" [allowanceId,allAppointeesId]
      "Für die einzeln bestimmte nicht vergütete Betreuung kann dieser Betreuer die Aufwandspauschale zur Abgeltung verlangen."
      r.eligible none,
    emit "rate-for-full-year" [annualRateId]
      (s!"Für ein volles Betreuungsjahr beträgt die Aufwandspauschale das Achtzehnfache des Höchstsatzes einer Zeugenstunde, also {annualCents} Cent.")
      r.eligible none,
    emit "substitute-limited-to-activity" [substituteId]
      "Für die konkrete Verhinderungsbetreuung bestimmt nur die nachgewiesene tatsächliche Tätigkeit den Anspruchszeitraum."
      (.all [r.eligible,match r.role with
        | .preventionCaretaker .. => .top
        | .regular => .bottom
        | _ => gap substituteId "Bestellung zum Verhinderungsbetreuer ist geprüft"]) none,
    emit "ordinary-year-due" [ordinaryDueId] "Die Jahrespauschale ist nach Abschluss des geprüften Betreuungsjahrs zu zahlen."
      (.all [r.eligible,y.ordinaryDue])
      (if y.determinedClosingDay.isSome then y.closingBoundary.data?.map (·.atTime) else none),
    emit "partial-year-due" [endingDueId,partialMonthId] earlierMonthText
      (.all [r.eligible,y.endingDue])
      (match y.ending with | .earlyOfficeEnd d => verifiedAt d.event | _ => none),
    emit "as-prorated" [annualRateId]
      (s!"Vor der Anrechnung ist für den anerkannten Zeitraum {amount r.grossCents} anzusetzen.")
      (.all [r.due,if r.grossCents.isSome then .top
        else gap annualRateId "Die festgestellte Quote ergibt keinen ganzen Centbetrag. Die konkrete Rundungswirkung ist offen."]) none,
    emit "deductions-for-received-expenses" [creditsId]
      (s!"Unter Anrechnung der bereits für diese Abrechnungsperiode erhaltenen Beträge beträgt die verbleibende Pauschale {amount (r.netCents q.credits)}.")
      afterDeduction none,
    emit "allowance-preserved" [expiryId]
      "Eine rechtzeitige gerichtliche Geltendmachung ist für die konkrete Anspruchsperiode belegt."
      q.preserved none,
    emit "allowance-lapsed" [expiryId]
      "Nach Ablauf der Frist und ohne belegte rechtzeitige Geltendmachung ist eine verbleibende Aufwandspauschale erloschen."
      q.lapsed none] ++
  q.explicit.flatMap (fun f =>
    [emit "filing-against-resident" [presentationId]
      "Die gerichtliche Eingabe gilt in der geprüften Frist für den gesamten geprüften Anspruch als Geltendmachung gegen die betreute Person."
      (.all [f.countsAgainstResident y.payment r.claim,q.wholeClaimFiled f]) (verifiedAt f.received.event),
     emit "filing-against-treasury" [presentationId]
      "Die gerichtliche Eingabe wahrt den gesamten geprüften Anspruch auch gegenüber der Staatskasse."
      (q.wholeClaimFiled f) (verifiedAt f.received.event),
     emit "filed-part-of-allowance" [expiryId]
      "Der eindeutig bezifferte Teilbetrag der Pauschale ist fristgerecht geltend gemacht."
      (q.partClaimFiled f) (verifiedAt f.received.event)]) ++
  q.reports.flatMap (fun f =>
    [emit "annual-report-serves-as-application" [reportId]
      "Der eingereichte Jahresbericht zählt aufgrund des früheren ausdrücklichen Antrags als Geltendmachung für dieses Folgejahr."
      (.all [f.deemed r,q.timely f.report]) (verifiedAt f.report.event),
     emit "express-waiver-disables-deemed-application" [waiverId]
      "Wegen des für diese Periode nachgewiesenen ausdrücklichen Verzichts gilt der Jahresbericht nicht als erneuter Antrag."
      (f.waiver r) (verifiedAt f.report.event)])

end GermanLegalLean.BGB.AdultCareFlatAllowance
