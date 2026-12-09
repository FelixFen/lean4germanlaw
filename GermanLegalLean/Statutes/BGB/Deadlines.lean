import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.BGB.Deadlines

open Std.Time

abbrev Date := PlainDate

def dateText (date : Date) : String :=
  let pad (value : Int) := (if value < 10 then "0" else "") ++ toString value
  s!"{date.year}-{pad date.month.val}-{pad date.day.val}"

def scopeSource := "bgb.186.1.scope"
def eventSource := "bgb.187.1.1.event-day"
def dayStartSource := "bgb.187.2.1.start-of-day"
def ageSource := "bgb.187.2.2.age"
def daysSource := "bgb.188.1.1.last-day"
def monthsSource := "bgb.188.2.1.weeks-and-months"
def clipSource := "bgb.188.3.1.missing-calendar-day"
def halfYearSource := "bgb.189.1.1.half-year"
def quarterYearSource := "bgb.189.1.1.quarter-year"
def halfMonthSource := "bgb.189.1.1.half-month"
def tailSource := "bgb.189.2.1.half-month-last"
def extensionSource := "bgb.190.1.extension"
def separateMonthsSource := "bgb.191.1.noncontiguous-month"
def separateYearsSource := "bgb.191.1.noncontiguous-year"
def startMonthSource := "bgb.192.1.start-of-month"
def middleMonthSource := "bgb.192.1.mid-month"
def endMonthSource := "bgb.192.1.end-of-month"
def workingSource := "bgb.193.1.next-working-day"

inductive Origin where
  | statute | courtOrder | transaction | outside | unknown | disputed
  deriving DecidableEq, Repr

inductive StartBasis where
  | event | duringDay | dayStart | unknown | disputed
  deriving DecidableEq, Repr

inductive Span where
  | days (count : Nat)
  | weeks (count : Nat)
  | months (count : Nat)
  | years (count : Nat)
  | halfYear | quarterYear | halfMonth
  | monthsAndHalf (wholeMonths : Nat)
  deriving DecidableEq, Repr

inductive MonthTerm where
  | first | middle | last
  deriving DecidableEq, Repr

inductive Purpose where
  | declaration (place : Option String)
  | performance (place : Option String)
  | other | unknown | disputed
  deriving DecidableEq, Repr

inductive Request where
  | period (start : Date) (basis : StartBasis) (span : Span) (purpose : Purpose)
  | fixed (date : Date) (purpose : Purpose)
  | age (birthday : Date) (years : Nat)
  | extended (priorLastDay : Date) (span : Span) (purpose : Purpose)
  | noncontiguousMonths (count : Nat)
  | noncontiguousYears (count : Nat)
  | monthTerm (year : Year.Offset) (month : Month.Ordinal) (word : MonthTerm) (purpose : Purpose)
  deriving Repr

structure HolidayFact where
  date : Date
  place : String
  recognizedGeneralHoliday : Evidence
  deriving Repr

abbrev Holidays := List HolidayFact

private def mergeHolidayEvidence : Evidence → Evidence → Evidence
  | .unknown, other | other, .unknown => other
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .disputed

/-- Eingaben betreffen staatlich anerkannte allgemeine Feiertage je Ort.
    Fehlende Einträge liefern eine unbekannte Feiertagslage. -/
def holidayAt (holidays : Holidays) (place : String) (date : Date) : Evidence :=
  holidays.foldl (fun evidence entry =>
    if entry.place = place ∧ entry.date = date then
      mergeHolidayEvidence evidence entry.recognizedGeneralHoliday
    else evidence) .unknown

inductive ClosedBecause where
  | saturday | sunday | localHoliday
  deriving DecidableEq, Repr

inductive WorkingIssue where
  | holidayUnknown (place : String) (date : Date)
  | holidayDisputed (place : String) (date : Date)
  | horizonReached (date : Date)
  | missingPlace | purposeUnknown | purposeDisputed
  deriving DecidableEq, Repr

inductive DayStatus where
  | working
  | closed (reason : ClosedBecause)
  | openCase (issue : WorkingIssue)
  deriving DecidableEq, Repr

private def classifyDay (weekday : Weekday) (holiday : Evidence) (place : String) (date : Date) :
    DayStatus :=
  match weekday with
  | .saturday => .closed .saturday
  | .sunday => .closed .sunday
  | _ => match holiday with
    | .yes => .closed .localHoliday
    | .no => .working
    | .unknown => .openCase (.holidayUnknown place date)
    | .disputed => .openCase (.holidayDisputed place date)

def dayStatus (holidays : Holidays) (place : String) (date : Date) : DayStatus :=
  classifyDay date.weekday (holidayAt holidays place date) place date

abbrev SkippedDay := Date × ClosedBecause

structure WorkdaySearch where
  final : Except WorkingIssue Date
  skipped : List SkippedDay := []

private def examineDay (date : Date) (status : DayStatus) (closed : ClosedBecause → WorkdaySearch) :
    WorkdaySearch :=
  match status with
  | .working => ⟨.ok date, []⟩
  | .openCase issue => ⟨.error issue, []⟩
  | .closed reason => closed reason

/-- `maxAdvance` begrenzt die Zahl der Schritte nach dem Ausgangstag.
    Der erste unbekannte oder strittige Kandidat beendet die Suche offen. -/
def firstWorkday (holidays : Holidays) (place : String) (date : Date) : Nat → WorkdaySearch
  | 0 => examineDay date (dayStatus holidays place date) fun reason =>
      ⟨.error (.horizonReached date), [(date, reason)]⟩
  | remaining + 1 => examineDay date (dayStatus holidays place date) fun reason =>
      let next := firstWorkday holidays place (date.addDays 1) remaining
      { next with skipped := (date, reason) :: next.skipped }

def WorkingDay (holidays : Holidays) (place : String) (date : Date) : Prop :=
  date.weekday ≠ .saturday ∧ date.weekday ≠ .sunday ∧ holidayAt holidays place date = .no

def ClosedDay (holidays : Holidays) (place : String) (date : Date) : Prop :=
  date.weekday = .saturday ∨ date.weekday = .sunday ∨ holidayAt holidays place date = .yes

section WorkdayProofs

attribute [local irreducible] PlainDate.weekday PlainDate.addDays holidayAt

private theorem classifyWorking (weekday : Weekday) (holiday : Evidence) (place : String) (date : Date) :
    classifyDay weekday holiday place date = .working ↔
      weekday ≠ .saturday ∧ weekday ≠ .sunday ∧ holiday = .no := by
  cases weekday <;> cases holiday <;> simp [classifyDay]

theorem workingDayEstablished {holidays : Holidays} {place : String} {date : Date} :
    dayStatus holidays place date = .working ↔ WorkingDay holidays place date :=
  classifyWorking date.weekday (holidayAt holidays place date) place date

private theorem classifyClosed (weekday : Weekday) (holiday : Evidence) (place : String) (date : Date)
    {reason : ClosedBecause} (closed : classifyDay weekday holiday place date = .closed reason) :
    weekday = .saturday ∨ weekday = .sunday ∨ holiday = .yes := by
  cases weekday <;> cases holiday <;> simp_all [classifyDay]

theorem closedDayEstablished {holidays : Holidays} {place : String} {date : Date}
    {reason : ClosedBecause} (closed : dayStatus holidays place date = .closed reason) :
    ClosedDay holidays place date :=
  classifyClosed date.weekday (holidayAt holidays place date) place date closed

/-- Unmittelbar vor dem Werktag liegt eine lückenlose Folge von
    Sonnabenden, Sonntagen oder am Ort anerkannten allgemeinen Feiertagen. -/
inductive FirstWorkingDay (holidays : Holidays) (place : String) : Date → Nat → Date → Prop where
  | current {date : Date} (working : WorkingDay holidays place date) :
      FirstWorkingDay holidays place date 0 date
  | advance {date result : Date} {steps : Nat} (closed : ClosedDay holidays place date)
      (later : FirstWorkingDay holidays place (date.addDays 1) steps result) :
      FirstWorkingDay holidays place date (steps + 1) result

theorem firstWorkdaySound (holidays : Holidays) (place : String) (date : Date) (maxAdvance : Nat)
    (result : Date) (found : (firstWorkday holidays place date maxAdvance).final = .ok result) :
    ∃ steps, steps ≤ maxAdvance ∧ FirstWorkingDay holidays place date steps result := by
  induction maxAdvance generalizing date with
  | zero =>
    cases status : dayStatus holidays place date with
    | working =>
      simp [firstWorkday, examineDay, status] at found
      subst result
      exact ⟨0, Nat.le_refl 0, .current (workingDayEstablished.mp status)⟩
    | closed reason | openCase reason => simp [firstWorkday, examineDay, status] at found
  | succ remaining ih =>
    cases status : dayStatus holidays place date with
    | working =>
      simp [firstWorkday, examineDay, status] at found
      subst result
      exact ⟨0, Nat.zero_le _, .current (workingDayEstablished.mp status)⟩
    | openCase issue => simp [firstWorkday, examineDay, status] at found
    | closed reason =>
      simp [firstWorkday, examineDay, status] at found
      obtain ⟨steps, within, proof⟩ := ih (date.addDays 1) found
      exact ⟨steps + 1, Nat.succ_le_succ within, .advance (closedDayEstablished status) proof⟩

private theorem classifyRecognized (weekday : Weekday) (holiday : Evidence) (place : String) (date : Date)
    (closed : weekday = .saturday ∨ weekday = .sunday ∨ holiday = .yes) :
    ∃ reason, classifyDay weekday holiday place date = .closed reason := by
  cases weekday <;> cases holiday <;> simp_all [classifyDay]

theorem closedDayRecognized {holidays : Holidays} {place : String} {date : Date}
    (closed : ClosedDay holidays place date) :
    ∃ reason, dayStatus holidays place date = .closed reason :=
  classifyRecognized date.weekday (holidayAt holidays place date) place date closed

theorem firstWorkdayComplete {holidays : Holidays} {place : String} {date result : Date}
    {steps : Nat} (proof : FirstWorkingDay holidays place date steps result) (maxAdvance : Nat)
    (within : steps ≤ maxAdvance) : (firstWorkday holidays place date maxAdvance).final = .ok result := by
  induction proof generalizing maxAdvance with
  | current working =>
    have status := workingDayEstablished.mpr working
    cases maxAdvance <;> simp [firstWorkday, examineDay, status]
  | advance closed later ih =>
    obtain ⟨reason, status⟩ := closedDayRecognized closed
    cases maxAdvance with
    | zero => omega
    | succ remaining =>
      simpa [firstWorkday, examineDay, status] using ih remaining (Nat.le_of_succ_le_succ within)

end WorkdayProofs

inductive InputIssue where
  | originUnknown | originDisputed | outsideScope
  | startUnknown | startDisputed | zeroDuration
  deriving DecidableEq, Repr

structure CalendarEnd where
  lastDay : Date
  sources : List String
  deriving Repr

private def monthEnd (start : Date) (includeStart : Bool) (months : Nat) : CalendarEnd :=
  let offset := Month.Offset.ofNat months
  if includeStart && start.day.val == 1 then
    ⟨(start.addMonthsClip offset).subDays 1, [monthsSource]⟩
  else
    let anchor := if includeStart then start.subDays 1 else start
    let last := anchor.addMonthsClip offset
    let sources := if last.day.val < anchor.day.val then [monthsSource, clipSource] else [monthsSource]
    ⟨last, sources⟩

private def byDays (start : Date) (includeStart : Bool) (days : Nat) (source : String) :
    CalendarEnd :=
  ⟨start.addDays (Day.Offset.ofNat (days - if includeStart then 1 else 0)), [source]⟩

private def CalendarEnd.withSource (result : CalendarEnd) (source : String) : CalendarEnd :=
  { result with sources := source :: result.sources }

private def unitsEnd (start : Date) (includeStart : Bool) (span : Span) :
    Except InputIssue CalendarEnd := do
  match span with
  | .days 0 | .weeks 0 | .months 0 | .years 0 => throw .zeroDuration
  | .days count => return byDays start includeStart count daysSource
  | .weeks count => return byDays start includeStart (7 * count) monthsSource
  | .months count => return monthEnd start includeStart count
  | .years count => return monthEnd start includeStart (12 * count)
  | .halfYear => return (monthEnd start includeStart 6).withSource halfYearSource
  | .quarterYear => return (monthEnd start includeStart 3).withSource quarterYearSource
  | .halfMonth | .monthsAndHalf 0 =>
    return (byDays start includeStart 15 daysSource).withSource halfMonthSource
  | .monthsAndHalf count =>
    let whole := monthEnd start includeStart count
    return ⟨whole.lastDay.addDays 15, [halfMonthSource, tailSource, daysSource] ++ whole.sources⟩

def periodEnd (start : Date) (basis : StartBasis) (span : Span) : Except InputIssue CalendarEnd := do
  let (includeStart, source) ← match basis with
    | .event | .duringDay => pure (false, eventSource)
    | .dayStart => pure (true, dayStartSource)
    | .unknown => throw .startUnknown
    | .disputed => throw .startDisputed
  return (← unitsEnd start includeStart span).withSource source

def ageEnd (birthday : Date) (years : Nat) : Except InputIssue CalendarEnd := do
  return (← unitsEnd birthday true (.years years)).withSource ageSource

def extendedEnd (priorLastDay : Date) (span : Span) : Except InputIssue CalendarEnd := do
  return (← periodEnd (priorLastDay.addDays 1) .dayStart span).withSource extensionSource

def noncontiguousMonths (count : Nat) : Nat := count * 30

def noncontiguousYears (count : Nat) : Nat := count * 365

def interpretMonthTerm (year : Year.Offset) (month : Month.Ordinal) (word : MonthTerm) : CalendarEnd :=
  let (ordinal, source) : Day.Ordinal × String := match word with
    | .first => (1, startMonthSource)
    | .middle => (15, middleMonthSource)
    | .last => (31, endMonthSource)
  ⟨PlainDate.ofYearMonthDayClip year month ordinal, [source]⟩

inductive DayQuestion where
  | period | appointment | age
  deriving DecidableEq, Repr

structure DayResult where
  question : DayQuestion
  raw : CalendarEnd
  adjusted : WorkdaySearch
  section193Examined : Bool

/-- Exklusive Tagesgrenze für Fristen und Lebensalterschwellen. Termine
    bezeichnen hier einen Kalendertag mit offener Uhrzeitregel. -/
def DayResult.exclusiveBoundary (result : DayResult) : Option Date :=
  if result.question = .appointment then none else
  match result.adjusted.final with
  | .ok last => some (last.addDays 1)
  | .error _ => none

inductive Result where
  | calendar (result : DayResult)
  | dayUnits (days : Nat) (sources : List String)
  | openInput (issue : InputIssue)

def adjustEnd (question : DayQuestion) (raw : CalendarEnd) (purpose : Purpose)
    (holidays : Holidays) (maxAdvance : Nat) : DayResult :=
  let applicablePurpose := if question = .age then .other else purpose
  let (examined, adjusted) := match applicablePurpose with
    | .declaration (some place) | .performance (some place) =>
      (true, firstWorkday holidays place raw.lastDay maxAdvance)
    | .declaration none | .performance none => (true, ⟨.error .missingPlace, []⟩)
    | .other => (false, ⟨.ok raw.lastDay, []⟩)
    | .unknown => (true, ⟨.error .purposeUnknown, []⟩)
    | .disputed => (true, ⟨.error .purposeDisputed, []⟩)
  ⟨question, raw, adjusted, examined⟩

/-- Fristen und Termine stammen aus einer Anordnung im Sinne von § 186.
    Bei der Altersberechnung ist die Geburt von § 187 Abs. 2 Satz 2 erfasst. -/
def evaluate (origin : Origin) (request : Request) (holidays : Holidays := [])
    (maxAdvance : Nat := 7) : Result := Id.run do
  match origin with
  | .outside => return .openInput .outsideScope
  | .unknown => return .openInput .originUnknown
  | .disputed => return .openInput .originDisputed
  | .statute | .courtOrder | .transaction => pure ()
  let fromScope (sources : List String) := scopeSource :: sources
  let calendar (question : DayQuestion) (raw : Except InputIssue CalendarEnd) (purpose : Purpose) : Result :=
    match raw with
    | .ok endDay => .calendar (adjustEnd question (endDay.withSource scopeSource) purpose holidays maxAdvance)
    | .error issue => .openInput issue
  return match request with
  | .period start basis span purpose => calendar .period (periodEnd start basis span) purpose
  | .fixed date purpose => calendar .appointment (.ok ⟨date, []⟩) purpose
  | .age birthday years => calendar .age (ageEnd birthday years) .other
  | .extended priorLastDay span purpose => calendar .period (extendedEnd priorLastDay span) purpose
  | .noncontiguousMonths count => .dayUnits (noncontiguousMonths count) (fromScope [separateMonthsSource])
  | .noncontiguousYears count => .dayUnits (noncontiguousYears count) (fromScope [separateYearsSource])
  | .monthTerm year month word purpose => calendar .appointment (.ok (interpretMonthTerm year month word)) purpose

def Result.lastDay? : Result → Option Date
  | .calendar result =>
    match result.adjusted.final with
    | .ok date => some date
    | .error _ => none
  | _ => none

def Result.firstAfter? : Result → Option Date
  | .calendar result => result.exclusiveBoundary
  | _ => none

def Result.dayUnits? : Result → Option Nat
  | .dayUnits days _ => some days
  | _ => none

private def inputIssueText : InputIssue → String
  | .originUnknown => "Herkunft der Frist- oder Terminsbestimmung offen."
  | .originDisputed => "Herkunft der Frist- oder Terminsbestimmung widersprüchlich."
  | .outsideScope => "Außerhalb des Anwendungsbereichs der Auslegungsregeln nach § 186."
  | .startUnknown => "Rechtlich maßgeblicher Fristbeginn offen."
  | .startDisputed => "Rechtlich maßgeblicher Fristbeginn widersprüchlich."
  | .zeroDuration => "Für diese Berechnung wird eine positive Dauer benötigt."

private def workingIssueText : WorkingIssue → String
  | .holidayUnknown place date => s!"Feiertagslage am {dateText date} in {place} offen."
  | .holidayDisputed place date => s!"Feiertagsbelege am {dateText date} in {place} widersprüchlich."
  | .horizonReached date => s!"Endliche Suchgrenze am {dateText date} erreicht."
  | .missingPlace => "Maßgeblicher Erklärungs- oder Leistungsort fehlt."
  | .purposeUnknown => "Anwendbarkeit des § 193 aufgrund der verlangten Handlung offen."
  | .purposeDisputed => "Belege zur verlangten Handlung widersprüchlich."

private def reasonText : ClosedBecause → String
  | .saturday => "Sonnabend"
  | .sunday => "Sonntag"
  | .localHoliday => "staatlich anerkannter allgemeiner Feiertag am maßgeblichen Ort"

private def wholeDay (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (valid : year.Valid month day := by decide) : Date := ⟨year, month, day, valid⟩

private def finding (id : String) (sources : List String) (outcome : String)
    (guard : Guard := .top) : Branch String :=
  ⟨id, sources, "Frist, Termin oder Zeitraum", outcome, guard, none⟩

private def holidayPremise (holiday : HolidayFact) : Premise :=
  ⟨s!"{dateText holiday.date} ist in {holiday.place} ein staatlich anerkannter allgemeiner Feiertag",
    holiday.recognizedGeneralHoliday, .casePremise, [workingSource]⟩

private def originPremise (origin : Origin) : Premise :=
  let (label, evidence) := match origin with
    | .statute => ("Bestimmung in einem Gesetz", Evidence.yes)
    | .courtOrder => ("Bestimmung in einer gerichtlichen Verfügung", .yes)
    | .transaction => ("Bestimmung in einem Rechtsgeschäft", .yes)
    | .outside => ("Bestimmung im Anwendungsbereich des § 186", .no)
    | .unknown => ("Herkunft der Bestimmung", .unknown)
    | .disputed => ("Herkunft der Bestimmung", .disputed)
  ⟨label, evidence, .casePremise, [scopeSource]⟩

private def purposePremise (purpose : Purpose) : Premise :=
  let (label, evidence) := match purpose with
    | .declaration place => (place.elim "Abzugebende Willenserklärung, Ort offen"
        (fun name => s!"Abzugebende Willenserklärung am Ort {name}"), Evidence.yes)
    | .performance place => (place.elim "Zu bewirkende Leistung, Ort offen"
        (fun name => s!"Zu bewirkende Leistung am Ort {name}"), .yes)
    | .other => ("Abzugebende Willenserklärung oder zu bewirkende Leistung", .no)
    | .unknown => ("Abzugebende Willenserklärung oder zu bewirkende Leistung", .unknown)
    | .disputed => ("Abzugebende Willenserklärung oder zu bewirkende Leistung", .disputed)
  ⟨label, evidence, .casePremise, [workingSource]⟩

private def startPremise (start : Date) (basis : StartBasis) : Premise :=
  let (label, evidence, sources) := match basis with
    | .event => ("Maßgebliches Ereignis", Evidence.yes, [eventSource])
    | .duringDay => ("Maßgeblicher Zeitpunkt im Laufe des Tages", .yes, [eventSource])
    | .dayStart => ("Maßgeblicher Tagesbeginn", .yes, [dayStartSource])
    | .unknown => ("Maßgeblicher Beginn offen", .unknown, [eventSource, dayStartSource])
    | .disputed => ("Maßgeblicher Beginn widersprüchlich", .disputed, [eventSource, dayStartSource])
  ⟨s!"{label} am {dateText start}", evidence, .casePremise, sources⟩

private def requestPremises : Request → List Premise
  | .period start basis _ purpose => [startPremise start basis, purposePremise purpose]
  | .fixed _ purpose | .monthTerm _ _ _ purpose => [purposePremise purpose]
  | .extended date _ purpose =>
    [⟨s!"Rechtlich feststehender letzter Tag der vorigen Frist {dateText date}", .yes, .casePremise,
      [extensionSource]⟩, purposePremise purpose]
  | .age birthday _ =>
    [⟨s!"Geburtstag {dateText birthday}", .yes, .casePremise, [ageSource]⟩]
  | .noncontiguousMonths _ =>
    [⟨"Zeitraum braucht nicht zusammenhängend zu verlaufen", .yes, .casePremise, [separateMonthsSource]⟩]
  | .noncontiguousYears _ =>
    [⟨"Zeitraum braucht nicht zusammenhängend zu verlaufen", .yes, .casePremise, [separateYearsSource]⟩]

def demoCase (id description : String) (origin : Origin) (request : Request)
    (holidays : Holidays := []) (maxAdvance : Nat := 7) : PackageCase := Id.run do
  let premises := originPremise origin :: requestPremises request ++ holidays.map holidayPremise
  let (findings, issues) := match evaluate origin request holidays maxAdvance with
    | .openInput issue =>
      let text := inputIssueText issue
      let (evidence, sources) := match issue with
        | .originDisputed => (Evidence.disputed, [scopeSource])
        | .startDisputed => (.disputed, [eventSource, dayStartSource])
        | .startUnknown => (.unknown, [eventSource, dayStartSource])
        | .outsideScope | .zeroDuration => (.yes, [scopeSource])
        | .originUnknown => (.unknown, [scopeSource])
      ([finding "deadline-input" sources text (.fact text evidence sources)], [text])
    | .dayUnits days sources =>
      ([finding "time-day-units" sources s!"Rechenwert für den nicht zusammenhängenden Zeitraum {days} Tage"],
        ["Die Tage müssen dem Zeitraum im Fall gesondert zugeordnet werden."])
    | .calendar result =>
      let initialLabel := if result.question = .appointment then "Ursprünglicher Terminstag"
        else "Rechnerisch letzter Tag"
      let raw := finding "deadline-calendar" result.raw.sources s!"{initialLabel} {dateText result.raw.lastDay}"
      let skipped := result.adjusted.skipped.map fun (date, reason) =>
        finding (s!"deadline-skip-{dateText date}") [workingSource]
          s!"{dateText date} scheidet als Endtag aus ({reasonText reason})."
      let sources := if result.section193Examined then [workingSource] else result.raw.sources
      match result.adjusted.final with
      | .error issue =>
        let text := workingIssueText issue
        let evidence := match issue with
          | .holidayDisputed .. | .purposeDisputed => Evidence.disputed
          | _ => .unknown
        (raw :: skipped ++ [finding "deadline-open" sources text (.fact text evidence sources)], [text])
      | .ok last =>
        let finalLabel := if result.question = .appointment then "Maßgeblicher Terminstag" else "Maßgeblicher letzter Tag"
        let lastFinding := finding "deadline-last-day" sources s!"{finalLabel} {dateText last}"
        let purposeFinding := if result.section193Examined then [] else
          [finding "deadline-section193-no-action" [workingSource]
            "Die maßgebliche Grenze betrifft keine abzugebende Willenserklärung und keine zu bewirkende Leistung."]
        let boundary := result.exclusiveBoundary.toList.map fun date =>
          finding "deadline-exclusive-boundary" (result.raw.sources ++ sources).eraseDups
            s!"Exklusive Grenze ab Beginn des {dateText date}"
        (raw :: skipped ++ purposeFinding ++ [lastFinding] ++ boundary, [])
  return { id, description, findings, premises, issues }

private def decNinth := wholeDay 2026 12 9
private def janFirst := wholeDay 2026 1 1
private def janThirtieth := wholeDay 2026 1 30
private def janLast := wholeDay 2026 1 31
private def febLast := wholeDay 2026 2 28
private def leapBirthday := wholeDay 2008 2 29
private def marchMonday := wholeDay 2026 3 2
private def marchTuesday := wholeDay 2026 3 3
private def febReceipt := wholeDay 2026 2 14
private def placeA := "Fallort A"
private def placeB := "Fallort B"
private def mondayAvailable : Holidays := [⟨marchMonday, placeA, .no⟩]
private def localDifference : Holidays :=
  [⟨marchMonday, placeA, .yes⟩, ⟨marchTuesday, placeA, .no⟩, ⟨marchMonday, placeB, .no⟩]
private def contradictoryMonday : Holidays := [⟨marchMonday, placeA, .no⟩, ⟨marchMonday, placeA, .yes⟩]
private def approvalWindow : Request := .period febReceipt .event (.weeks 2) (.declaration (some placeA))

def package : Package :=
  ⟨"deadlines", "Fristen, Termine und Lebensalter (§§ 186–193 BGB)", [
    demoCase "B-FRIST-EREIGNIS" "Ereignis am 9.12.2026 mit einer Tagesfrist."
      .statute (.period decNinth .event (.days 1) .other),
    demoCase "B-FRIST-TAGESBEGINN" "Maßgeblicher Beginn des 9.12.2026 mit einer Tagesfrist."
      .courtOrder (.period decNinth .dayStart (.days 1) .other),
    demoCase "B-FRIST-TAGESLAUF" "Maßgeblicher Zeitpunkt im Laufe des 9.12.2026 mit zwei Wochen Frist."
      .transaction (.period decNinth .duringDay (.weeks 2) .other),
    demoCase "B-FRIST-ZWEIWOCHEN"
      "Beispiel für die Genehmigung nach § 108 Abs. 2. Empfang der Aufforderung am 14.2.2026. Am Ort A ist Montag kein Feiertag."
      .statute approvalWindow mondayAvailable,
    demoCase "B-FRIST-MONATSWECHSEL" "Ein Monat ab Beginn des 31.1.2026."
      .transaction (.period janLast .dayStart (.months 1) .other),
    demoCase "B-FRIST-MONATSERSTER" "Ein Monat ab Beginn des 1.1.2026."
      .transaction (.period janFirst .dayStart (.months 1) .other),
    demoCase "B-FRIST-SCHALTJAHR" "Ein Monat nach einem Ereignis am 31.1.2024."
      .transaction (.period (wholeDay 2024 1 31) .event (.months 1) .other),
    demoCase "B-ALTER-SCHALTTAG" "Vollendung des 18. Lebensjahres bei Geburt am 29.2.2008."
      .statute (.age leapBirthday 18),
    demoCase "B-FRIST-HALBJAHR" "Halbes Jahr ab Beginn des 1.1.2026."
      .transaction (.period janFirst .dayStart .halfYear .other),
    demoCase "B-FRIST-VIERTELJAHR" "Vierteljahr nach einem Ereignis am 31.1.2026."
      .transaction (.period janLast .event .quarterYear .other),
    demoCase "B-FRIST-HALBMONAT" "Halber Monat nach einem Ereignis am 9.12.2026."
      .transaction (.period decNinth .event .halfMonth .other),
    demoCase "B-FRIST-MONATE-UND-HALB" "Ein ganzer und ein halber Monat nach einem Ereignis am 30.1.2026."
      .transaction (.period janThirtieth .event (.monthsAndHalf 1) .other),
    demoCase "B-FRIST-VERLAENGERUNG" "Gesicherter früherer Fristablauf am 28.2.2026. Verlängerung um einen Monat."
      .courtOrder (.extended febLast (.months 1) .other),
    demoCase "B-ZEITRAUM-MONATE" "Zwölf vereinbarte Monate eines nicht zusammenhängenden Zeitraums."
      .transaction (.noncontiguousMonths 12),
    demoCase "B-ZEITRAUM-JAHRE" "Ein vereinbartes Jahr eines nicht zusammenhängenden Zeitraums."
      .transaction (.noncontiguousYears 1),
    demoCase "B-TERMIN-MONATSANFANG" "Anfang des Monats Februar 2024 als Bezugsdatum."
      .transaction (.monthTerm 2024 2 .first .other),
    demoCase "B-TERMIN-MONATSMITTE" "Mitte des Monats Februar 2024 als Bezugsdatum."
      .transaction (.monthTerm 2024 2 .middle .other),
    demoCase "B-TERMIN-MONATSENDE" "Ende des Monats Februar 2024 als Bezugsdatum."
      .transaction (.monthTerm 2024 2 .last .other),
    demoCase "B-TERMIN-ORT-A" "Leistung am 28.2.2026 am Ort A mit vorgegebener örtlicher Feiertagslage."
      .transaction (.fixed febLast (.performance (some placeA))) localDifference,
    demoCase "B-TERMIN-ORT-B" "Leistung am 28.2.2026 am Ort B mit abweichender Feiertagslage."
      .transaction (.fixed febLast (.performance (some placeB))) localDifference,
    demoCase "B-TERMIN-ANDERER-ZWECK" "Kalendertermin am Sonnabend ohne abzugebende Willenserklärung oder Leistung."
      .transaction (.fixed febLast .other),
    demoCase "B-FRIST-FEIERTAG-OFFEN" "Zweiwochenfrist mit fehlendem Feiertagsbeleg für Montag."
      .statute approvalWindow [⟨marchTuesday, placeA, .no⟩],
    demoCase "B-FRIST-FEIERTAG-WIDERSPRUCH" "Zweiwochenfrist mit widersprüchlichen Feiertagsbelegen für Montag."
      .statute approvalWindow contradictoryMonday,
    demoCase "B-FRIST-ORT-OFFEN" "Zweiwochenfrist ab Empfang am 14.2.2026 mit offenem Erklärungsort."
      .statute (.period febReceipt .event (.weeks 2) (.declaration none)),
    demoCase "B-FRIST-SUCHGRENZE" "Zweiwochenfrist bei Suche bis einen Tag nach dem rechnerischen Fristende."
      .statute approvalWindow mondayAvailable 1,
    demoCase "B-FRIST-BASIS-OFFEN" "Ausgangspunkt am 9.12.2026. Ereignisfrist oder Tagesbeginn offen."
      .statute (.period decNinth .unknown (.weeks 2) .other),
    demoCase "B-TERMIN-QUELLE-OFFEN" "Herkunft der Terminsbestimmung für den 28.2.2026 offen."
      .unknown (.fixed febLast .other) ]⟩

theorem scopeCasesChecked :
    (evaluate .statute (.period decNinth .event (.days 1) .other)).lastDay? = some (wholeDay 2026 12 10) ∧
    (evaluate .courtOrder (.period decNinth .event (.days 1) .other)).lastDay? = some (wholeDay 2026 12 10) ∧
    (evaluate .transaction (.fixed febLast .other)).lastDay? = some febLast ∧
    (evaluate .outside (.fixed febLast .other)).lastDay? = none := by decide

theorem dayAndWeekCasesChecked :
    (evaluate .statute (.period decNinth .event (.days 1) .other)).lastDay? = some (wholeDay 2026 12 10) ∧
    (evaluate .statute (.period decNinth .dayStart (.days 1) .other)).lastDay? = some decNinth ∧
    (evaluate .statute (.period decNinth .duringDay (.weeks 2) .other)).lastDay? = some (wholeDay 2026 12 23) ∧
    (evaluate .statute (.period decNinth .dayStart (.weeks 2) .other)).lastDay? = some (wholeDay 2026 12 22) :=
  by decide

theorem monthEndCasesChecked :
    (evaluate .transaction (.period janLast .dayStart (.months 1) .other)).lastDay? = some febLast ∧
    (evaluate .transaction (.period janFirst .dayStart (.months 1) .other)).lastDay? = some janLast ∧
    (evaluate .transaction (.period (wholeDay 2024 1 31) .event (.months 1) .other)).lastDay? =
      some (wholeDay 2024 2 29) := by decide

theorem leapAgeBoundaryChecked :
    (evaluate .statute (.age leapBirthday 18)).lastDay? = some febLast ∧
    (evaluate .statute (.age leapBirthday 18)).firstAfter? = some (wholeDay 2026 3 1) := by decide

theorem halfPeriodsChecked :
    (evaluate .transaction (.period janFirst .dayStart .halfYear .other)).lastDay? =
      some (wholeDay 2026 6 30) ∧
    (evaluate .transaction (.period janLast .event .quarterYear .other)).lastDay? =
      some (wholeDay 2026 4 30) ∧
    (evaluate .transaction (.period decNinth .event .halfMonth .other)).lastDay? =
      some (wholeDay 2026 12 24) ∧
    (evaluate .transaction (.period janThirtieth .event (.monthsAndHalf 1) .other)).lastDay? =
      some (wholeDay 2026 3 15) := by decide

theorem extensionCaseChecked :
    (evaluate .courtOrder (.extended febLast (.months 1) .other)).lastDay? =
      some (wholeDay 2026 3 31) := by decide

theorem noncontiguousCasesChecked :
    (evaluate .transaction (.noncontiguousMonths 12)).dayUnits? = some 360 ∧
    (evaluate .transaction (.noncontiguousYears 1)).dayUnits? = some 365 := by decide

theorem monthTermCasesChecked :
    (evaluate .transaction (.monthTerm 2024 2 .first .other)).lastDay? = some (wholeDay 2024 2 1) ∧
    (evaluate .transaction (.monthTerm 2024 2 .middle .other)).lastDay? = some (wholeDay 2024 2 15) ∧
    (evaluate .transaction (.monthTerm 2024 2 .last .other)).lastDay? = some (wholeDay 2024 2 29) :=
  by decide

theorem adjustedApprovalBoundaryChecked :
    (evaluate .statute approvalWindow mondayAvailable).lastDay? = some marchMonday ∧
    (evaluate .statute approvalWindow mondayAvailable).firstAfter? = some marchTuesday := by decide

theorem localHolidayAndPurposeChecked :
    (evaluate .transaction (.fixed febLast (.performance (some placeA))) localDifference).lastDay? =
      some marchTuesday ∧
    (evaluate .transaction (.fixed febLast (.performance (some placeB))) localDifference).lastDay? =
      some marchMonday ∧
    (evaluate .transaction (.fixed febLast .other)).lastDay? = some febLast := by decide

theorem calendarOpenCasesChecked :
    (firstWorkday [⟨marchTuesday, placeA, .no⟩] placeA febLast 7).final =
      .error (.holidayUnknown placeA marchMonday) ∧
    (firstWorkday contradictoryMonday placeA febLast 7).final =
      .error (.holidayDisputed placeA marchMonday) ∧
    (firstWorkday mondayAvailable placeA febLast 1).final =
      .error (.horizonReached (wholeDay 2026 3 1)) ∧
    (evaluate .statute (.period febReceipt .event (.weeks 2) (.declaration none))).firstAfter? =
      none := ⟨rfl, rfl, rfl, rfl⟩

end GermanLegalLean.BGB.Deadlines
