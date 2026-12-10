import GermanLegalLean.Statutes.BGB.ModernisationRentIncrease

namespace GermanLegalLean.BGB.ModernisationDutyPresumptions

open AvoidanceGrounds (Moment Observation)
open LeaseObligationsAndRentReduction (ProjectRef)
open ModernisationNotice (Notice)
open Obligations (Datum)
open ResidentialRentAgreements (Scope)
open Deadlines (Date)
open ModernisationRentIncrease (fact gap)

abbrev presumptionSource := "bgb.559d.1.presumed-breach-of-duty-for-the-specific-conduct"
abbrev delaySource := "bgb.559d.1.1.work-not-started-within-twelve-months"
abbrev doublingSource := "bgb.559d.1.2.announced-increase-would-at-least-double-monthly-rent"
abbrev hardshipSource := "bgb.559d.1.3.works-suited-to-substantial-objectively-unnecessary-burdens"
abbrev interruptionSource := "bgb.559d.1.4.work-interrupted-for-more-than-twelve-months"
abbrev rebuttalSource := "bgb.559d.2.no-presumption-for-landlords-demonstrated-objective-reason"

inductive Ground where
  | delayedStart | announcedDoubling | unnecessaryBurden | interruptedWork
  deriving BEq, Repr

def Ground.source : Ground → String
  | .delayedStart => delaySource | .announcedDoubling => doublingSource
  | .unnecessaryBurden => hardshipSource | .interruptedWork => interruptionSource

structure Review where
  tenancy : Scope
  project : ModernisationNotice.Review
  structuralChangeForThisTenancy : Evidence := .unknown
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.tenancy.rentRules source,r.project.measure.ref.applies r.tenancy.lease source,
  .check "Mietverhältnis und Maßnahme werden zum selben Kalenderzeitpunkt ausgewertet"
    (r.tenancy.atTime.tick? == r.project.assessment.tick? && r.tenancy.atTime.tick?.isSome),
  fact source "Es geht um die bauliche Veränderung des zugeordneten Mietverhältnisses" r.structuralChangeForThisTenancy]

def Review.modernConduct (r : Review) (conduct : Moment) (source : String) : Guard := .all [
  .check "Beurteiltes Verhalten liegt ab 1. Januar 2019 nach Art. 229 § 49 Abs. 1 EGBGB"
    ((compare date("2019-01-01") conduct.day).isLE),
  .check "Die maßgeblichen Zeitereignisse sind bis zur Bewertung eingetreten" (conduct.noLaterThan r.tenancy.atTime),
  r.tenancy.during (.occurred conduct) source]

private def noLaterDay (left right : Date) : Bool := (compare left right).isLE

private def firstAfterTwelveMonths (start : Date) : Option Date :=
  (Deadlines.periodEnd start .event (.months 12)).toOption.map (fun calendar => calendar.lastDay.addDays 1)

def Review.conductForSpan (r : Review) (start firstQualifying : Date) (through : Moment)
    (assignedOnTransition : Observation) (source : String) : Guard :=
  if !(noLaterDay date("2019-01-01") through.day) then .bottom
  else if noLaterDay date("2019-01-01") start then
    r.modernConduct ⟨firstQualifying,0⟩ source
  else .all [
    assignedOnTransition.seen r.tenancy.atTime "Rechtlich maßgebliches Verhalten bei einem über den Stichtag reichenden Zeitraum" [source],
    match assignedOnTransition.when? with
    | some assigned => .all [
      r.modernConduct assigned source,
      .check "Der als maßgeblich belegte Zeitpunkt liegt im Zeitraum des ausgebliebenen Beginns oder des Ruhens"
        (noLaterDay firstQualifying assigned.day && assigned.noLaterThan through)]
    | none => gap source "Zeitliche Zuordnung des andauernden Verhaltens nach Art. 229 § 49 Abs. 1 Satz 4 EGBGB"]

structure AnnouncedWorks where
  notice : Notice
  statutoryNoticeForThisProject : Evidence := .unknown
  assessedStart : Datum Date := .unknown
  spanUsesTheOrdinaryCalendar : Evidence := .unknown
  relevantConductWhenCrossing : Observation := .unknown
  deriving Repr

def AnnouncedWorks.noticeScope (a : AnnouncedWorks) (r : Review) (source : String) : Guard := .all [
  a.notice.received r.project r.tenancy.lease,
  fact source "Ankündigungsakte ist der baulichen Veränderung und den einschlägigen gesetzlichen Mitteilungen zugeordnet"
    a.statutoryNoticeForThisProject]

def AnnouncedWorks.start (a : AnnouncedWorks) : Guard × Option Date :=
  let assessed := a.assessedStart.checked "Rechtlich maßgeblicher Anknüpfungstag aus der Angabe" [delaySource] (fun _ => .top)
  let stated := a.notice.content.prospectiveStartLegallyStated
  let (g,date) := match a.notice.content.disclosedStart with
    | .missing =>
      if stated == .yes || stated == .disputed then
        (fact delaySource "Belege widersprechen der ausdrücklich fehlenden Angabe zum Beginn" .disputed,none)
      else match a.notice.receipt.when? with
        | some receipt => (.top,some receipt.day)
        | none => (gap delaySource "Mangels angekündigten Beginns ist der tatsächliche Zugangstag maßgeblich",none)
    | .unknown => (gap delaySource "Ob und wann der Beginn in der Ankündigung angegeben war",none)
    | .disputed => (fact delaySource "Angabe zum Beginn der baulichen Veränderung ist streitig" .disputed,none)
    | disclosed =>
      if stated != .yes then
        (fact delaySource "Zuordnung der Datumsangabe als rechtlich maßgeblich angekündigter Beginn"
          (if stated == .disputed then .disputed else .unknown),none)
      else match disclosed with
        | .day day => (.top,some day)
        | .period first last => match a.assessedStart.value? with
          | some chosen => (.check "Maßgeblicher Anknüpfungstag liegt im angekündigten Zeitraum"
              (noLaterDay first chosen && noLaterDay chosen last),some chosen)
          | none => (assessed,none)
        | _ => (assessed,a.assessedStart.value?)
  (g,if g.established then date else none)

inductive StartingHistory where
  | begun (project : ProjectRef) (start : Observation) (thisWasFirstActualStart : Evidence)
  | notBegun (project : ProjectRef) (examinedThrough : Moment) (continuousAbsenceVerified : Evidence)
  | unknown | disputed
  deriving Repr

def StartingHistory.through : StartingHistory → Option Moment
  | .begun _ start _ => start.when?
  | .notBegun _ through _ => some through
  | _ => none

def StartingHistory.missed (h : StartingHistory) (r : Review) (firstLate : Date) : Guard :=
  match h with
  | .begun project start verified => .all [
    .check "Beginn betrifft die konkrete bauliche Veränderung" (project == r.project.measure.ref.project),
    start.seen r.tenancy.atTime "Erster tatsächlicher Beginn dieser Arbeiten" [delaySource],
    fact delaySource "Erfasst ist der erste tatsächliche Beginn der bezeichneten baulichen Veränderung" verified,
    match start.when? with
    | some started => .check "Tatsächlicher Beginn liegt nach dem Ende des Zwölfmonatszeitraums"
        (noLaterDay firstLate started.day)
    | none => gap delaySource "Zeitpunkt des ersten tatsächlichen Beginns"]
  | .notBegun project through complete => .all [
    .check "Vollständige Chronik gehört zur konkreten baulichen Veränderung" (project == r.project.measure.ref.project),
    .check "Beobachtung erfasst die volle Zeitspanne bis zum Fristablauf"
      (noLaterDay firstLate through.day && through.noLaterThan r.tenancy.atTime),
    fact delaySource "Ununterbrochenes Ausbleiben eines Arbeitsbeginns bis zum belegten Tag ist positiv festgestellt" complete]
  | .unknown => gap delaySource "Erster tatsächlicher Beginn oder belegtes Ausbleiben"
  | .disputed => fact delaySource "Tatsächlicher Arbeitsbeginn ist streitig" .disputed

def Review.startDelay (r : Review) (a : AnnouncedWorks) (history : StartingHistory) : Guard :=
  let (which,first) := a.start
  .all [r.scope delaySource,a.noticeScope r delaySource,which,
    fact delaySource "Für den ermittelten Anknüpfungstag ist die verwendete Zwölfmonatsberechnung rechtlich einschlägig"
      a.spanUsesTheOrdinaryCalendar,
    match first,first.bind firstAfterTwelveMonths,a.notice.receipt.when?,history.through with
    | some start,some firstLate,some receipt,some through => .all [
      (if noLaterDay firstLate receipt.day then
        gap delaySource "Zeitliche Beurteilung einer erst nach der berechneten Frist zugegangenen Ankündigung"
       else .top),
      r.conductForSpan start firstLate through a.relevantConductWhenCrossing delaySource,
      history.missed r firstLate]
    | _,_,_,_ => gap delaySource "Ablauf des rechtlich maßgeblichen Zwölfmonatszeitraums und tatsächlicher Arbeitsbeginn oder belegtes Ausbleiben"]

structure MonthlyRent where
  project : ProjectRef
  noticeId : String
  baselineCents : Datum Nat := .unknown
  legallySameMonthlyRentBasis : Evidence := .unknown
  deriving Repr

def Review.announcedDoubling (r : Review) (a : AnnouncedWorks) (rent : MonthlyRent) : Guard := .all [
  r.scope doublingSource,a.noticeScope r doublingSource,
  .check "Vergleichsmiete betrifft genau dieselbe Wohnung und Ankündigung"
    (rent.noticeId == a.notice.ref.document && rent.project == r.project.measure.ref.project),
  a.notice.content.rentAmount,
  fact doublingSource "Erhöhungsbetrag und laufende Monatsmiete sind für dieselbe Vergleichsgröße festgestellt"
    rent.legallySameMonthlyRentBasis,
  (match a.notice.receipt.when? with
  | some receipt => r.modernConduct receipt doublingSource
  | none => gap doublingSource "Zugang der Ankündigung und Anwendungszeit der Vermutung"),
  rent.baselineCents.checked "Maßgebliche Monatsmiete vor der angekündigten Erhöhung in Cent" [doublingSource] (fun baseline =>
    a.notice.content.disclosedIncreaseInCents.checked "Tatsächlich angekündigte Erhöhung in Cent je Monat" [doublingSource]
      (fun increase => .check "Die angekündigte Erhöhung würde dieselbe positive monatliche Miete mindestens verdoppeln"
        (0 < baseline && baseline ≤ increase)))]

structure WorkMethod where
  project : ProjectRef
  episode : String
  conduct : Observation
  methodActuallyUsedForThisProject : Evidence := .unknown
  suitedToSubstantialBurdens : Evidence := .unknown
  burdensObjectivelyUnnecessary : Evidence := .unknown
  deriving Repr

def Review.unnecessaryBurden (r : Review) (m : WorkMethod) : Guard := .all [
  r.scope hardshipSource,
  .check "Durchführungsweise gehört zur konkret betroffenen Maßnahme"
    (m.project == r.project.measure.ref.project && !m.episode.isEmpty),
  m.conduct.seen r.tenancy.atTime "Tatsächliche Ausführung mit der bezeichneten Methode" [hardshipSource],
  fact hardshipSource "Die konkret beurteilte Art der Durchführung wurde für diese Arbeiten tatsächlich eingesetzt"
    m.methodActuallyUsedForThisProject,
  fact hardshipSource "Die konkret praktizierte Methode ist geeignet, diesen Mieter erheblich zu belasten"
    m.suitedToSubstantialBurdens,
  fact hardshipSource "Diese Belastungen sind nach der fallbezogenen Prüfung objektiv nicht notwendig"
    m.burdensObjectivelyUnnecessary,
  (match m.conduct.when? with
  | some conduct => r.modernConduct conduct hardshipSource
  | none => gap hardshipSource "Zeitpunkt der tatsächlich beurteilten Durchführung")]

structure WorkPause where
  project : ProjectRef
  episode : String
  firstStart : Observation
  startOfPause : Observation
  continuousThrough : Moment
  actualPauseForThisProject : Evidence := .unknown
  legallyApplicableCalendar : Evidence := .unknown
  relevantConductWhenCrossing : Observation := .unknown
  deriving Repr

def Review.longInterruption (r : Review) (p : WorkPause) : Guard := .all [
  r.scope interruptionSource,
  .check "Unterbrechung betrifft dieselben baulichen Arbeiten"
    (p.project == r.project.measure.ref.project && !p.episode.isEmpty),
  p.firstStart.seen r.tenancy.atTime "Tatsächlicher Beginn der baulichen Veränderung" [interruptionSource],
  p.startOfPause.seen r.tenancy.atTime "Tatsächlicher Beginn des Ruhens danach" [interruptionSource],
  fact interruptionSource "Für genau diese Arbeiten ist das durchgehende Ruhen bis zum bezeichneten Tag belegt"
    p.actualPauseForThisProject,
  fact interruptionSource "Berechnung des Zwölfmonatszeitraums ab Beginn des Ruhens ist im Fall rechtlich bestimmt"
    p.legallyApplicableCalendar,
  match p.firstStart.when?,p.startOfPause.when? with
  | some started,some paused =>
    match firstAfterTwelveMonths paused.day with
    | some firstLong => .all [
      .check "Die Unterbrechung begann nach dem tatsächlichen Arbeitsbeginn" (started.noLaterThan paused && !paused.noLaterThan started),
      .check "Die Arbeiten ruhten länger als zwölf Monate bis zum beurteilten Tag" (noLaterDay firstLong p.continuousThrough.day),
      .check "Das belegte Ende des Beobachtungszeitraums ist bis zur Bewertung erreicht"
        (p.continuousThrough.noLaterThan r.tenancy.atTime),
      r.conductForSpan paused.day firstLong p.continuousThrough p.relevantConductWhenCrossing interruptionSource]
    | none => gap interruptionSource "Zwölfmonatsvergleich ab dem Kalenderdatum der Unterbrechung"
  | _,_ => gap interruptionSource "Tatsächlicher Arbeitsbeginn und Beginn der Unterbrechung"]

structure ReasonSubmission where
  project : ProjectRef
  ground : Ground
  episode : String
  landlord : String
  presentedAt : Observation
  specificallyForThisConduct : Evidence := .unknown
  understandableObjectiveReason : Evidence := .unknown
  deriving Repr

def ReasonSubmission.rebuts (b : ReasonSubmission) (r : Review) (ground : Ground) (episode : String) : Guard :=
  if b.project != r.project.measure.ref.project || b.ground != ground || b.episode != episode ||
    b.landlord != r.tenancy.lease.key.landlord then
    gap rebuttalSource "Darlegung ist derselben Pflichtvermutung, Maßnahme und Vermieterpartei zugeordnet"
  else .all [
    b.presentedAt.seen r.tenancy.atTime "Der Vermieter hat die Gründe für das Verhalten dargelegt" [rebuttalSource],
    fact rebuttalSource "Darlegung betrifft genau den geprüften Vorgang" b.specificallyForThisConduct,
    fact rebuttalSource "Für dieses Verhalten liegt nach der Darlegung ein nachvollziehbarer objektiver Grund vor"
      b.understandableObjectiveReason]

inductive ReasonFile where
  | submission (record : ReasonSubmission)
  | absent (completeForGround : Evidence)
  | unknown | disputed
  deriving Repr

def ReasonFile.rebuts (f : ReasonFile) (r : Review) (g : Ground) (episode : String) : Guard := match f with
  | .submission b => b.rebuts r g episode
  | .absent .yes => fact rebuttalSource "Eine Darlegung für das konkrete Verhalten liegt nach vollständiger Akte vor" .no
  | .absent .disputed | .disputed => fact rebuttalSource "Vorliegen oder Inhalt der Darlegung ist streitig" .disputed
  | _ => gap rebuttalSource "Vollständigkeit der Darlegungsakte für diesen konkreten Vermutungsgrund"

structure Finding where
  ground : Ground
  trigger : Guard
  response : Guard
  deriving Repr

def Finding.presumption (f : Finding) : Guard := .all [f.trigger,.deny f.response]
def Finding.displaced (f : Finding) : Guard := .all [f.trigger,f.response]

inductive Conduct where
  | start (a : AnnouncedWorks) (history : StartingHistory)
  | rent (a : AnnouncedWorks) (rent : MonthlyRent)
  | method (m : WorkMethod)
  | pause (p : WorkPause)
  deriving Repr

def Review.finding (r : Review) (conduct : Conduct) (reason : ReasonFile) : Finding :=
  let (g,episode,trigger) : Ground × String × Guard := match conduct with
    | .start announcement history => (.delayedStart,announcement.notice.ref.document,r.startDelay announcement history)
    | .rent announcement rent => (.announcedDoubling,announcement.notice.ref.document,r.announcedDoubling announcement rent)
    | .method method => (.unnecessaryBurden,method.episode,r.unnecessaryBurden method)
    | .pause pause => (.interruptedWork,pause.episode,r.longInterruption pause)
  ⟨g,trigger,reason.rebuts r g episode⟩

end GermanLegalLean.BGB.ModernisationDutyPresumptions
