import GermanLegalLean.Statutes.BGB.ServiceContractDuration
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ServiceNoticePeriods

open AvoidanceGrounds (Moment)
open ServiceContractDuration (Notice Review fact gap)
open Deadlines (Date Holidays)
open Std.Time

abbrev dailySource := "bgb.621.1.1.next-day-for-daily-remuneration"
abbrev weeklySource := "bgb.621.1.2.first-working-day-for-the-following-saturday"
abbrev monthlySource := "bgb.621.1.3.fifteenth-for-the-calendar-month-end"
abbrev quarterSource := "bgb.621.1.4.six-weeks-for-quarter-end"
abbrev freelySource := "bgb.621.1.5.termination-for-remuneration-not-based-on-periods"
abbrev mainLivelihoodSource := "bgb.621.1.5.two-weeks-if-services-principally-occupy-provider"
abbrev writingSource := "bgb.623.1.writing-of-termination-or-mutual-release"
abbrev electronicSource := "bgb.623.1.electronic-form-excluded"

inductive PayPeriod where
  | daily | weekly | monthly | quarterlyOrLonger
  | notByTimePeriod (occupiesAllOrMainLivelihood : Evidence)
  | unknown | disputed
  deriving Repr

structure ClosingDayReview where
  ref : ServiceContracts.ServiceRef
  noticeId : String
  receiptAt : Moment
  proposedFirstAfter : Moment
  deriving Repr

def ClosingDayReview.scope (c : ClosingDayReview) (r : Review) (n : Notice) (source : String) : Guard :=
  if c.ref != r.agreement.ref || c.noticeId != n.id || c.noticeId.isEmpty then
    gap source "Kalendertage sind dem geprüften Dienstvertrag und der konkreten Kündigung zugeordnet"
  else
    let (access,tick) := n.accessed r source
    .all [access,
      match tick,c.receiptAt.tick? with
      | some actual,some provided =>
        if actual == provided then .top
        else fact source "Zugangszeit und Kalenderakte derselben Kündigung sind widersprüchlich" .disputed
      | _,_ => gap source "Für diese Kündigung ist ein konkreter Zugangstag nachgewiesen",
      .check "Geprüfte Beendigungsgrenze liegt nicht vor dem Zugang"
        (c.receiptAt.noLaterThan c.proposedFirstAfter)]

def ClosingDayReview.lastContinuedDay (c : ClosingDayReview) : Option Date :=
  if c.proposedFirstAfter.second.val == 0 then some (c.proposedFirstAfter.day.addDays (-1)) else none

def monthLast (date : Date) : Date :=
  PlainDate.ofYearMonthDayClip date.year date.month 31

def monthPoint (date : Date) (day : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip date.year date.month day

def dateLe (a b : Date) : Bool := (compare a b).isLE

def ClosingDayReview.byDayEnd (c : ClosingDayReview) (source : String)
    (test : Date → Guard) : Guard :=
  match c.lastContinuedDay with
  | some date => test date
  | none => fact source "Beendigung ist für den Ablauf eines Kalendertags erklärt" .no

def atLeast (receivedDay lastDay : Date) (length : Deadlines.Span) (source : String) : Guard :=
  match Deadlines.periodEnd receivedDay .event length with
  | .ok ending => .check s!"Letzter Tag des Dienstverhältnisses liegt frühestens am {Deadlines.dateText ending.lastDay}"
      (dateLe ending.lastDay lastDay)
  | .error _ => gap source "Gesetzliche Wochen- oder Monatsgrenze aus dem festgestellten Zugangstag"

structure WorkingWeek where
  ref : ServiceContracts.ServiceRef
  place : String
  placeControlsTheWorkingDay : Evidence := .unknown
  holidays : Holidays := []
  deriving Repr

private def WorkingWeek.isWorking (w : WorkingWeek) (date : Date) : Guard :=
  if date.weekday == .sunday then .bottom
  else .deny (fact weeklySource s!"Staatlich anerkannter Feiertag am {Deadlines.dateText date} im maßgeblichen Ort {w.place}"
    (Deadlines.holidayAt w.holidays w.place date))

private def WorkingWeek.weekly (w : WorkingWeek) (c : ClosingDayReview) (lastDay : Date) : Guard :=
  let monday := lastDay.addDays (-5)
  let dates := (List.range 6).map (fun index => monday.addDays (Day.Offset.ofNat index))
  if w.ref != c.ref then gap weeklySource "Feiertagskalender betrifft gerade das geprüfte Dienstverhältnis"
  else .all [.check "Der letzte fortdauernde Tag ist ein Sonnabend" (lastDay.weekday == .saturday),
    .check "Ein für Werktage maßgeblicher Ort ist bezeichnet" !w.place.isEmpty,
    fact weeklySource "Der bezeichnete Feiertagskalender ist für den konkreten Vertrag örtlich einschlägig"
      w.placeControlsTheWorkingDay,
    .any (dates.mapIdx fun i day =>
      .all [w.isWorking day,.all ((dates.take i).map fun earlier => .deny (w.isWorking earlier)),
        .check s!"Kündigung spätestens am ersten Werktag {Deadlines.dateText day} zugegangen"
          (dateLe c.receiptAt.day day)])]

structure NonEmploymentReview where
  relationship : Review
  termination : Notice
  calendar : ClosingDayReview
  pay : PayPeriod
  timingLegallyApplicable : Evidence := .unknown
  workingWeek : Option WorkingWeek := none
  deriving Repr

def NonEmploymentReview.scope (r : NonEmploymentReview) (source : String) : Guard :=
  .all [r.relationship.otherService source,
    r.calendar.scope r.relationship r.termination source,
    .check "Es wird die einschlägige einseitige Kündigung geprüft" (r.termination.form == .termination),
    fact source "Die gesetzliche Fristenregel des § 621 gilt für die konkret geprüfte Kündigung"
      r.timingLegallyApplicable]

def NonEmploymentReview.daily (r : NonEmploymentReview) : Guard := .all [r.scope dailySource,
  match r.pay with
  | .daily => r.calendar.byDayEnd dailySource fun last => .check
      "Die Kündigung erreicht frühestens den Ablauf des auf den Zugang folgenden Tages"
        (dateLe (r.calendar.receiptAt.day.addDays 1) last)
  | .unknown => gap dailySource "Bemessung der Dienstvergütung nach Tagen"
  | .disputed => fact dailySource "Bemessung der Dienstvergütung ist streitig" .disputed
  | _ => .bottom]

def NonEmploymentReview.weekly (r : NonEmploymentReview) : Guard := .all [r.scope weeklySource,
  match r.pay,r.workingWeek with
  | .weekly,some days => r.calendar.byDayEnd weeklySource (days.weekly r.calendar)
  | .weekly,none => gap weeklySource "Erster Werktag der Woche und Feiertage am rechtlich maßgeblichen Ort"
  | .unknown,_ => gap weeklySource "Bemessung der Dienstvergütung nach Wochen"
  | .disputed,_ => fact weeklySource "Bemessung der Dienstvergütung ist streitig" .disputed
  | _,_ => .bottom]

def NonEmploymentReview.monthly (r : NonEmploymentReview) : Guard := .all [r.scope monthlySource,
  match r.pay with
  | .monthly => r.calendar.byDayEnd monthlySource fun last => .all [
      .check "Beendigung zum Schluss eines Kalendermonats erklärt" (last == monthLast last),
      .check "Kündigung spätestens am 15. des maßgeblichen Monats zugegangen"
        (dateLe r.calendar.receiptAt.day (monthPoint last 15))]
  | .unknown => gap monthlySource "Bemessung der Dienstvergütung nach Monaten"
  | .disputed => fact monthlySource "Bemessung der Dienstvergütung ist streitig" .disputed
  | _ => .bottom]

def NonEmploymentReview.quarterEnd (r : NonEmploymentReview) : Guard := .all [r.scope quarterSource,
  match r.pay with
  | .quarterlyOrLonger => r.calendar.byDayEnd quarterSource fun last => .all [
      .check "Beendigung zum Schluss eines Kalendervierteljahrs erklärt" (last == monthLast last && last.month.val % 3 == 0),
      atLeast r.calendar.receiptAt.day last (.weeks 6) quarterSource]
  | .unknown => gap quarterSource "Bemessung nach Vierteljahren oder längeren Zeitabschnitten"
  | .disputed => fact quarterSource "Bemessung der Dienstvergütung ist streitig" .disputed
  | _ => .bottom]

private def occupation (r : NonEmploymentReview) (source : String) : Guard :=
  match r.pay with
  | .notByTimePeriod e => fact source "Dieses Dienstverhältnis beansprucht die Erwerbstätigkeit vollständig oder hauptsächlich" e
  | .unknown => gap source "Zeitabhängige Vergütung und Inanspruchnahme der Erwerbstätigkeit sind geklärt"
  | .disputed => fact source "Vergütungsart oder Inanspruchnahme der Erwerbstätigkeit ist streitig" .disputed
  | _ => .bottom

def NonEmploymentReview.independentOfPeriods (r : NonEmploymentReview) : Guard := .all [
  r.scope freelySource,
  match r.pay with
  | .notByTimePeriod _ => .deny (occupation r freelySource)
  | .unknown => gap freelySource "Vergütung wird unabhängig von Zeitabschnitten bemessen"
  | .disputed => fact freelySource "Bemessung der Dienstvergütung ist streitig" .disputed
  | _ => .bottom]

def NonEmploymentReview.twoWeeks (r : NonEmploymentReview) : Guard := .all [
  r.scope mainLivelihoodSource,occupation r mainLivelihoodSource,
  r.calendar.byDayEnd mainLivelihoodSource fun last =>
    atLeast r.calendar.receiptAt.day last (.weeks 2) mainLivelihoodSource]

def NonEmploymentReview.allowed (r : NonEmploymentReview) : Guard :=
  .any [r.daily,r.weekly,r.monthly,r.quarterEnd,r.independentOfPeriods,r.twoWeeks]

structure EmploymentFormReview where
  relationship : Review
  ending : Notice
  deriving Repr

def EmploymentFormReview.scope (r : EmploymentFormReview) : Guard :=
  .all [r.relationship.employment writingSource,r.ending.bound r.relationship writingSource]

def EmploymentFormReview.electronicExcluded (r : EmploymentFormReview) : Guard :=
  .all [r.scope,fact electronicSource "Für diese Beendigung des Arbeitsverhältnisses ist die elektronische Form ausgeschlossen" .yes]

def EmploymentFormReview.writingObserved (r : EmploymentFormReview) : Guard :=
  let agreesWithKind := r.ending.documents.declarations.isContract ==
    (r.ending.form == .mutualAgreement)
  .all [r.scope,
    .check "Die Formakte betrifft die einseitige Kündigung oder den beiderseitigen Auflösungsvertrag in der richtigen Formspur"
      agreesWithKind,
    Form.writtenForm {r.ending.documents with electronicReplacementExcluded := .yes}]

end GermanLegalLean.BGB.ServiceNoticePeriods
