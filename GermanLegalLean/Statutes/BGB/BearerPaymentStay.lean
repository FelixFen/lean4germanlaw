import GermanLegalLean.Statutes.BGB.BearerPaperCancellation
import GermanLegalLean.Statutes.BGB.LimitationSuspension

namespace GermanLegalLean.BGB.BearerPaymentStay

open BearerDebtInstruments BearerPaperCancellation
open SuretyAgreement (fact gap)
open PerformanceBreach (Occurrence)
open Deadlines (Date)
open Limitation (Finding)
open LimitationSuspension (Closing Episode monthBoundary)

abbrev pauseSource := "bgb.802.1.stay-suspends-start-and-course-of-presentation-and-limitation"
abbrev requestSource := "bgb.802.2.stay-starts-with-the-application-for-payment-ban"
abbrev dispositionSource := "bgb.802.2.stay-ends-with-conclusion-of-public-notice-proceeding"
abbrev preliminarySource := "bgb.802.2.preliminary-ban-stay-ends-after-unfiled-six-month-window"
abbrev timingSource := "bgb.802.3.sections-206-210-211-apply-to-the-six-month-period"

structure CalendarEvent where
  identity : String
  eventTime : Tick
  day : Date
  legallyThisNormalizedDate : Evidence := .unknown
  deriving Repr

def CalendarEvent.establishedFor (v : CalendarEvent) (e : Occurrence) (asOf : Tick) (source : String) : Guard :=
  if v.identity != e.name || v.eventTime != e.atTime then
    gap source "Maßgeblicher Kalendertag genau des erfassten rechtlichen Ereignisses"
  else .all [
    e.observed asOf "Tatsächlich zugeordneter Vorgang für den Fristlauf" [source],
    fact source "Kalendergrenze dieses Ereignisses ist für die Frist rechtlich bestimmt" v.legallyThisNormalizedDate]

structure ProceduralConclusion where
  key : Key
  proceeding : String
  disposition : Occurrence
  calendar : CalendarEvent
  legallyEndsThisProceeding : Evidence := .unknown
  deriving Repr

def ProceduralConclusion.appliesForKey (p : ProceduralConclusion) (key : Key) (a : Application)
    (asOf : Tick) : Guard :=
  if p.key != key || a.key != key || p.proceeding != a.proceeding then
    gap dispositionSource "Erledigung desselben Aufgebotsverfahrens zu dieser Urkunde"
  else .all [
    a.submitted.observed asOf "Antrag im konkret beendeten Aufgebotsverfahren" [dispositionSource],
    .check "Verfahrenserledigung liegt nicht vor dem Antrag im selben Verfahren"
      (a.submitted.atTime ≤ p.disposition.atTime),
    p.calendar.establishedFor p.disposition asOf dispositionSource,
    fact dispositionSource "Die bezeichnete Wirkung erledigt das genau zugeordnete Verfahren rechtlich" p.legallyEndsThisProceeding]

def ProceduralConclusion.applies (p : ProceduralConclusion) (b : Instrument) (a : Application)
    (asOf : Tick) : Guard :=
  p.appliesForKey b.key a asOf

structure PreliminaryWindow where
  key : Key
  proceeding : String
  hindranceRemoved : Occurrence
  normalizedRemoval : CalendarEvent
  actuallyRemovedTheLegalHindrance : Evidence := .unknown
  correspondingRulesResolved : Evidence := .unknown
  adjustedBoundary : Finding Date := .absent
  fullFilingRecordThrough : Option Date := none
  firstFiling : Option CalendarEvent := none
  deriving Repr

def PreliminaryWindow.calendarBoundaryForKey (p : PreliminaryWindow) (key : Key) (a : Application)
    (asOf : Tick) : Guard × Option Date :=
  if p.key != key || a.key != key || p.proceeding != a.proceeding then
    (gap timingSource "Sechsmonatsfrist für dasselbe frühere Zahlungsverbot und Aufgebotsverfahren",none)
  else
    let date := match p.adjustedBoundary with
      | .absent => (monthBoundary (.known p.normalizedRemoval.day) 6).value?
      | .known limit => some limit
      | _ => none
    let g := Guard.all [
      p.normalizedRemoval.establishedFor p.hindranceRemoved asOf timingSource,
      fact timingSource "Das konkret nachgewiesene Hindernis gegen die Einleitung des Verfahrens wurde beseitigt"
        p.actuallyRemovedTheLegalHindrance,
      fact timingSource "Anwendbare entsprechende Einflüsse aus §§ 206, 210 und 211 sind für diese Frist gesondert geklärt"
        (if p.correspondingRulesResolved == .no then .unknown else p.correspondingRulesResolved),
      match date with
      | some candidate =>
        .check "Die festgestellte Grenze der Sechsmonatsfrist liegt nach dem Wegfall des Hindernisses"
          (compare p.normalizedRemoval.day candidate == .lt)
      | none => gap timingSource "Rechtlich festgelegte Grenze der Sechsmonatsfrist nach erforderlicher Anpassung"]
    (g, if g.established then date else none)

def PreliminaryWindow.calendarBoundary (p : PreliminaryWindow) (b : Instrument) (a : Application)
    (asOf : Tick) : Guard × Option Date :=
  p.calendarBoundaryForKey b.key a asOf

def PreliminaryWindow.completedWithoutFilingForKey (p : PreliminaryWindow) (key : Key) (a : Application)
    (z : PaymentBan) (asOfTick : Tick) (asOf : Date) : Guard × Option Date :=
  let (calendar,boundary) := p.calendarBoundaryForKey key a asOfTick
  let proof := Guard.all [calendar,
    match z.timing with
    | .priorToProceeding .. => .top
    | _ => .bottom,
    match boundary with
    | none => gap preliminarySource "Festgestelltes Ende der Voranordnungsfrist"
    | some endDate =>
      let elapsed := Guard.check "Vor dem Prüfzeitpunkt ist die maßgebliche Sechsmonatsfrist abgelaufen"
        (compare asOf endDate != .lt)
      let complete := match p.fullFilingRecordThrough with
        | some time => if compare time endDate == .lt then gap preliminarySource "Einleitungsakte bis zum Ablauf der Sechsmonatsfrist"
            else .top
        | none => gap preliminarySource "Bis zum Ablauf vollständig überprüfte Akte der Verfahrenseinleitung"
      let absent := match p.firstFiling with
        | some found =>
          .all [found.establishedFor a.submitted asOfTick preliminarySource,
            .check "Die belegte erste Einleitung ist nicht vor dem Ablauf der Sechsmonatsfrist erfolgt"
              (compare found.day endDate != .lt)]
        | none =>
          if a.submitted.atTime > asOfTick then .top else
          match a.submitted.established with
          | .yes => gap preliminarySource "Ein dokumentierter Antrag ist mit dem Datum der konkreten ersten Einleitung abzugleichen"
          | .disputed => fact preliminarySource "Ein konkreter Einleitungsantrag ist in den Akten widersprüchlich vermerkt" .disputed
          | .no | .unknown => .top
      .all [elapsed,complete,absent]]
  (proof,if proof.established then boundary else none)

def PreliminaryWindow.completedWithoutFiling (p : PreliminaryWindow) (b : Instrument) (a : Application)
    (z : PaymentBan) (asOfTick : Tick) (asOf : Date) : Guard × Option Date :=
  p.completedWithoutFilingForKey b.key a z asOfTick asOf

structure StayReview where
  key : Key
  applicant : String
  application : Application
  ban : PaymentBan
  requestedDate : CalendarEvent
  relevantOrderReviewAt : Tick
  asOfTick : Tick
  asOf : Date
  courtConclusion : Option ProceduralConclusion := none
  preliminaryWindow : Option PreliminaryWindow := none
  /-- Rechtlich belegte Grenze für die noch nicht entschiedenen Endgründe. -/
  noEarlierEndingBeforeDay : Option Date := none
  proceedingOpening : Option CalendarEvent := none
  deriving Repr

def StayReview.startForKey (r : StayReview) (key : Key) : Guard :=
  if r.key != key || r.applicant.isEmpty || r.applicant != r.ban.obtainedBy ||
     r.applicant != r.application.applicant ||
     r.relevantOrderReviewAt > r.asOfTick then
    gap requestSource "Hemmung durch genau die erwirkte Zahlungssperre und zugunsten des konkreten Antragstellers"
  else .all [
    r.ban.appliesForKey r.application key r.relevantOrderReviewAt,
    r.requestedDate.establishedFor r.ban.requested r.asOfTick requestSource,
    .check "Der rechtlich normalisierte Antragsbeginn liegt im betrachteten Kalenderhorizont"
      (compare r.requestedDate.day r.asOf != .gt)]

def StayReview.start (r : StayReview) (b : Instrument) : Guard :=
  r.startForKey b.key

private def orderedEnd (start : Date) (confirmation : Guard) (ending : Option Date) (source : String) :
    Guard × Option Date :=
  if confirmation.established then
    match ending with
    | some value =>
      if compare value start == .lt then
        (.all [confirmation,fact source "Bestätigtes Kalenderende liegt vor dem bestätigten Beginn der Hemmung" .disputed],none)
      else (confirmation,ending)
    | none => (.all [confirmation,gap source "Rechtlich normalisierter Kalendertag des Endereignisses"],none)
  else (confirmation,none)

private def StayReview.openingCalendar (r : StayReview) (source : String) : Guard × List Date :=
  let window := r.preliminaryWindow.filter (fun p => p.key == r.key && p.proceeding == r.application.proceeding)
  let records := r.proceedingOpening.toList ++ (window.bind (·.firstFiling)).toList
  let checked := Guard.all (records.map (fun record => record.establishedFor r.application.submitted r.asOfTick source))
  let days := records.map (·.day)
  let disagreement := days.head?.any (fun first => days.any (fun day => compare day first != .eq))
  let beyondHorizon := days.any (fun day => compare day r.asOf == .gt)
  let beforeRequest := match r.ban.timing with
    | .duringProceeding _ => false
    | .priorToProceeding .. => days.any (fun day => compare day r.requestedDate.day == .lt)
  if checked.established && (disagreement || beyondHorizon || beforeRequest) then
    (.all [checked,fact source "Die belegten Kalendertage der Einleitung widersprechen der Akte zur Zahlungssperre" .disputed],[])
  else (checked,days)

def StayReview.procedureEndedForKey (r : StayReview) (key : Key) : Guard × Option Date :=
  match r.courtConclusion with
  | some closure =>
    let (opening,days) := r.openingCalendar dispositionSource
    let confirmed := Guard.all [r.startForKey key,opening,closure.appliesForKey key r.application r.asOfTick,
      .check "Kalendergrenze der Erledigung liegt innerhalb des erfassten Horizonts"
        (compare closure.calendar.day r.asOf != .gt)]
    let g := if confirmed.established && days.any (fun day => compare closure.calendar.day day == .lt) then
      .all [confirmed,fact dispositionSource "Bestätigtes Kalenderende des Verfahrens liegt vor seiner bestätigten Einleitung" .disputed]
      else confirmed
    orderedEnd r.requestedDate.day g (some closure.calendar.day) dispositionSource
  | none => (gap dispositionSource "Belegte Erledigung genau des zugeordneten Aufgebotsverfahrens",none)

def StayReview.procedureEnded (r : StayReview) (b : Instrument) : Guard × Option Date :=
  r.procedureEndedForKey b.key

def StayReview.preliminaryEndedForKey (r : StayReview) (key : Key) : Guard × Option Date :=
  if let .duringProceeding _ := r.ban.timing then (.bottom,none)
  else match r.preliminaryWindow with
  | some opportunity =>
    let opening := match opportunity.firstFiling with
      | some found => some found
      | none => r.proceedingOpening
    let window := {opportunity with firstFiling := opening}
    let (closure,date) := window.completedWithoutFilingForKey key r.application r.ban r.asOfTick r.asOf
    orderedEnd r.requestedDate.day (.all [r.startForKey key,(r.openingCalendar preliminarySource).1,closure]) date preliminarySource
  | none => (gap preliminarySource "Je nach Zeitlage Hinderniswegfall und fehlende Einleitung binnen sechs Monaten",none)

def StayReview.preliminaryEnded (r : StayReview) (b : Instrument) : Guard × Option Date :=
  r.preliminaryEndedForKey b.key

private def earlier (a b : Option Date) : Option Date := match a,b with
  | some x,some y => some (if compare x y == .gt then y else x)
  | some x,none | none,some x => some x
  | none,none => none

def StayReview.asEpisodeForKey (r : StayReview) (key : Key) : Episode :=
  let procedure := r.procedureEndedForKey key
  let preliminary := r.preliminaryEndedForKey key
  let candidate := earlier procedure.2 preliminary.2
  let disputed := (procedure.1.gaps true ++ preliminary.1.gaps true).any (·.evidence == .disputed)
  let unresolvedThrough := r.noEarlierEndingBeforeDay.filter (fun day => compare day r.asOf != .gt)
  let final :=
    if (procedure.2.isSome && preliminary.2.isSome) || procedure.1.established false || preliminary.1.established false then
      candidate
    else candidate.filter (fun date => unresolvedThrough.any (fun horizon => compare horizon date != .lt))
  let start : Branch (Finding Date) := ⟨"bearer-payment-stay", [pauseSource,requestSource], key.promise,
    .known r.requestedDate.day,r.startForKey key,none⟩
  let boundary := if disputed then .disputed else final.elim .unknown .known
  let closing : Closing := ⟨boundary,if disputed then none else unresolvedThrough,[dispositionSource,preliminarySource]⟩
  ⟨start,closing,none⟩

def StayReview.asEpisode (r : StayReview) (b : Instrument) : Episode := r.asEpisodeForKey b.key

end GermanLegalLean.BGB.BearerPaymentStay
