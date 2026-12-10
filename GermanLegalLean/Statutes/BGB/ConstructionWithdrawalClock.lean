import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal

namespace GermanLegalLean.BGB.ConstructionWithdrawalClock

open ConsumerBuildingDescription (ConstructionContext)
open ConsumerConstructionWithdrawal (NoticeFile NotarialFile rightAttaches)
open AvoidanceGrounds (Moment)
open WorkContracts (fact gap)

abbrev noticeSource := "bgb.356e.1.period-requires-compliant-construction-notice"
abbrev expirySource := "bgb.356e.2.long-stop-from-contract-conclusion"

structure Scope where
  construction : ConstructionContext
  notarialReview : NotarialFile
  concluded : Moment
  rightUsableDespiteOtherValidityIssue : Evidence := .unknown
  deriving Repr

def Scope.qualified (s : Scope) (source : String) : Guard := .all [
  rightAttaches s.construction s.notarialReview,
  .any [s.construction.otherwiseEffective source,
    fact source "Das konkrete Widerrufsrecht ist unabhängig von der offenen oder anderweitig verneinten Vertragswirksamkeit ausübbar"
      s.rightUsableDespiteOtherValidityIssue],
  match s.concluded.tick? with
  | some tick => if tick == s.construction.contract.atTime then .top else
      fact source "Zwei Abschlusszeitpunkte für denselben Verbraucherbauvertrag widersprechen sich" .disputed
  | none => gap source "Kalendertag des belegten Vertragsschlusses"]

structure DatedNotice where
  notice : NoticeFile
  received : Moment
  noEarlierQualifiedNotice : Evidence := .unknown
  deriving Repr

def DatedNotice.firstProperDelivery (d : DatedNotice) (scope : Scope) : Guard :=
  let (access,atTime) := d.notice.delivered scope.construction
  .all [scope.qualified noticeSource,access,
    (match atTime,d.received.tick? with
     | some a,some b => if a == b then .top else
       fact noticeSource "Kalenderzeit und rechtlicher Zugang zur selben Belehrung widersprechen sich" .disputed
     | _,_ => gap noticeSource "Kalenderzeit der tatsächlich übermittelten Widerrufsbelehrung"),
    Form.textForm {declarations := .single d.notice.communicationForm},
    d.notice.content.complete,
    fact noticeSource "Eine frühere ordnungsgemäße Belehrung ist für genau diesen Verbraucherbauvertrag ausgeschlossen"
      d.noEarlierQualifiedNotice]

inductive NoticeHistory where
  | firstProper (delivery : DatedNotice)
  | noneThrough (contract : String) (through : Moment) (complete : Evidence)
  | unknown | disputed
  deriving Repr

private def completeness (checked : Evidence) : Evidence :=
  if checked == .no then .unknown else checked

def NoticeHistory.periodStarts (h : NoticeHistory) (s : Scope) : Guard × Option Moment :=
  match h with
  | .firstProper delivery =>
    let condition := delivery.firstProperDelivery s
    let start := if delivery.received.noLaterThan s.concluded then s.concluded else delivery.received
    (condition,if condition.established then some start else none)
  | .noneThrough contract through complete =>
    if contract != s.construction.contract.id || through.tick? != some s.construction.asOf then
      (gap noticeSource "Belehrungshistorie gehört zum konkreten Vertrag und gesamten Beobachtungszeitraum",none)
    else (.all [s.qualified noticeSource,
      .deny (fact noticeSource "Vollständige Belehrungsakte schließt ordnungsgemäße Belehrung bis zum Stichtag aus"
        (completeness complete))],none)
  | .unknown => (gap noticeSource "Erste wirksame Widerrufsbelehrung ist bestimmt",none)
  | .disputed => (fact noticeSource "Ordnungsgemäße Belehrung oder ihr Zeitpunkt sind streitig" .disputed,none)

inductive EndTreatment where
  | calendarEnd (usesUnadjustedCalendarEnd : Evidence)
  | workingDay (place : String) (holidays : Deadlines.Holidays) (section193Applies : Evidence)
  | unknown | disputed
  deriving Repr

def EndTreatment.last (setting : EndTreatment) (calendar : Deadlines.CalendarEnd)
    (source : String) : Guard × Option Deadlines.Date :=
  match setting with
  | .calendarEnd confirmed =>
    let established := fact source "Das kalendarisch berechnete Ende ist für diese Grenze rechtlich maßgeblich"
      (completeness confirmed)
    (established,if established.established then some calendar.lastDay else none)
  | .workingDay place holidays applies =>
    let result := Deadlines.adjustEnd .period calendar (.declaration (some place)) holidays 7
    let applied := fact source "Für diese Fristgrenze ist § 193 am zugeordneten Ort anzuwenden" applies
    match result.adjusted.final with
    | .ok date => (.all [.check "Der maßgebliche Feiertagsort ist bezeichnet" !place.isEmpty,applied],
      if applied.established && !place.isEmpty then some date else none)
    | .error _ => (.all [applied,gap source "Erster Werktag mit vollständigen Feiertagsbelegen im Suchfenster"],none)
  | .unknown => (gap source "Rechtliche Behandlung des Endtags einschließlich eines möglichen § 193-Anschlusses",none)
  | .disputed => (fact source "Rechtliche Behandlung des Endtags ist streitig" .disputed,none)

structure Clock where
  scope : Scope
  history : NoticeHistory
  regularTreatment : EndTreatment
  longStopTreatment : EndTreatment
  deriving Repr

private def Clock.regularCalendar (start : Moment) : Option Deadlines.CalendarEnd :=
  (Deadlines.periodEnd start.day .event (.days 14)).toOption

private def Clock.longStopCalendar (start : Moment) : Option Deadlines.CalendarEnd := do
  let anniversary ← (Deadlines.periodEnd start.day .event (.months 12)).toOption
  let twoWeeks ← (Deadlines.periodEnd anniversary.lastDay .event (.days 14)).toOption
  return ⟨twoWeeks.lastDay,anniversary.sources ++ twoWeeks.sources⟩

def Clock.regularEnd (clock : Clock) : Guard × Option Deadlines.Date :=
  let (basis,start) := clock.history.periodStarts clock.scope
  match start.bind Clock.regularCalendar with
  | some calendar =>
    let (ending,day) := clock.regularTreatment.last calendar noticeSource
    (.all [basis,ending],day)
  | none => (basis,none)

def Clock.longStop (clock : Clock) : Guard × Option Deadlines.Date :=
  let applies := clock.scope.qualified expirySource
  match Clock.longStopCalendar clock.scope.concluded with
  | some calendar =>
    let (ending,day) := clock.longStopTreatment.last calendar expirySource
    let checked := Guard.all [applies,ending]
    (checked,if checked.established then day else none)
  | none => (.all [applies,gap expirySource "Zwölf Monate und vierzehn Kalendertage sind berechnet"],none)

def Clock.expiredAtLongStop (clock : Clock) (when : Moment) : Guard :=
  match clock.longStop with
  | (supported,some last) => .all [supported,
    .check s!"Bezeichneter Tag liegt nach der äußersten Fristgrenze {Deadlines.dateText last}" (compare when.day last == .gt)]
  | (supported,none) =>
    let qualified := clock.scope.qualified expirySource
    match Clock.longStopCalendar clock.scope.concluded with
    | some earliest =>
      if qualified.established && (compare when.day earliest.lastDay).isLE then
        .all [qualified,
          .check s!"Die äußerste Frist kann vor Ende des {Deadlines.dateText earliest.lastDay} noch nicht abgelaufen sein" false]
      else .all [supported,gap expirySource "Äußerste Fristgrenze ist rechtlich bestimmt"]
    | none => .all [supported,gap expirySource "Äußerste Fristgrenze ist rechtlich bestimmt"]

private def stillWithin (ending : Guard × Option Deadlines.Date) (earliest : Option Deadlines.CalendarEnd)
    (when : Moment) (source : String) : Guard :=
  match ending with
  | (supported,some last) => .all [supported,
    .check s!"Bezeichneter Tag liegt spätestens am Fristende {Deadlines.dateText last}" ((compare when.day last).isLE)]
  | (supported,none) =>
    if let some day := earliest.filter (fun endDay => (compare when.day endDay.lastDay).isLE) then
      .check s!"Bezeichneter Tag liegt am oder vor dem frühestmöglichen Fristende {Deadlines.dateText day.lastDay}" true
    else
      let pending := gap source "Rechtlich bestimmtes Fristende für den bezeichneten Vorgang"
      if supported.established false then pending else .all [supported,pending]

private def Clock.withinRegular (clock : Clock) (sent : Moment) : Guard :=
  let earliest := (clock.history.periodStarts clock.scope).2.getD clock.scope.concluded
  stillWithin clock.regularEnd (Clock.regularCalendar earliest) sent noticeSource

def Clock.dispatchTimelyAfterConclusion (clock : Clock) (sent : Moment) : Guard :=
  if !clock.scope.concluded.noLaterThan sent then
    gap noticeSource "Beurteilung einer Widerrufserklärung vor Vertragsschluss"
  else .all [
    clock.scope.qualified noticeSource,
    .check "Absendung liegt spätestens am Bewertungszeitpunkt"
      (sent.tick?.isSome && sent.tick?.any (· ≤ clock.scope.construction.asOf)),
    stillWithin clock.longStop (Clock.longStopCalendar clock.scope.concluded) sent expirySource,
    match clock.history with
    | .noneThrough contract through complete =>
      if contract == clock.scope.construction.contract.id && sent.noLaterThan through &&
          through.tick?.any (· ≤ clock.scope.construction.asOf) then .any [
        fact noticeSource "Eine ordnungsgemäße frühere Belehrung ist für diesen Zeitraum vollständig ausgeschlossen"
          (completeness complete),clock.withinRegular sent]
      else clock.withinRegular sent
    | .firstProper delivery =>
      let verified := delivery.firstProperDelivery clock.scope
      if sent.noLaterThan delivery.received && verified.established then verified
      else clock.withinRegular sent
    | .unknown | .disputed => clock.withinRegular sent]

end GermanLegalLean.BGB.ConstructionWithdrawalClock
