import GermanLegalLean.Statutes.BGB.BearerPaymentStay

namespace GermanLegalLean.BGB.BearerPresentationPeriods

open BearerDebtInstruments BearerPaperCancellation
open BearerPaymentStay (StayReview)
open SuretyAgreement (fact gap)
open LimitationSuspension (ClockInput ClockResult Episode computeClock)
open Deadlines (Date CalendarEnd StartBasis Span)
open Limitation (Finding)

abbrev expirySource := "bgb.801.1.1.bearer-claim-expires-without-timely-presentation"
abbrev limitationSource := "bgb.801.1.2.timely-presentation-leads-to-two-year-limitation-from-presentation-end"
abbrev courtSource := "bgb.801.1.3.judicial-assertion-equivalent-to-presentation"
abbrev couponSource := "bgb.801.2.1.four-year-presentation-period-for-coupons"
abbrev yearEndSource := "bgb.801.2.2.coupon-period-starts-at-end-of-due-year"
abbrev modifiedSource := "bgb.801.3.1.issuer-may-set-different-duration-and-beginning-in-document"

structure DayStart where
  day : Date
  basis : StartBasis
  deriving Repr

def DayStart.firstCounted (s : DayStart) : Date :=
  if s.basis == .dayStart then s.day else s.day.addDays 1

structure DueDate where
  key : Key
  moment : DayStart
  theActualPromisedPerformanceBecameDueOnThisDate : Evidence := .unknown
  deriving Repr

def DueDate.establishedFor (d : DueDate) (key : Key) : Guard :=
  if d.key != key then gap expirySource "Rechtlich bestimmter Leistungszeitpunkt genau dieser Urkunde"
  else fact expirySource "Der erfasste Kalendertag und seine Beginnart gehören zur tatsächlich fällig gewordenen Leistung"
    d.theActualPromisedPerformanceBecameDueOnThisDate

structure Alteration where
  key : Key
  clause : String
  start : Option DayStart := none
  duration : Option Span := none
  establishedInTheActualDocument : Evidence := .unknown
  deriving Repr

inductive AlterationReview where
  | standard (completeSearch : Evidence)
  | altered (change : Alteration)
  | unknown | disputed
  deriving Repr

def AlterationReview.departure (r : AlterationReview) (b : Instrument) : Guard := match r with
  | .standard proof => fact modifiedSource "In der Schuldverschreibung ist eine abweichende Vorlegungsfrist bestimmt"
      (absentEvidence proof)
  | .altered a =>
    if a.key != b.key || a.clause.isEmpty || (a.start.isNone && a.duration.isNone) then
      gap modifiedSource "Zuordnung des konkreten abweichenden Fristbeginns oder der abweichenden Dauer zum Inhalt der Urkunde"
    else fact modifiedSource "Der Aussteller hat in gerade dieser Urkunde eine wirksame Fristbestimmung getroffen"
      a.establishedInTheActualDocument
  | .unknown => gap modifiedSource "Besondere Fristbestimmung in der bezeichneten Urkunde"
  | .disputed => fact modifiedSource "Abweichende Bestimmung zum Fristbeginn oder zur Dauer ist streitig" .disputed

structure DeadlineTerms where
  due : DueDate
  kind : PaperKind
  kindAppliesToTheExactPaper : Evidence := .unknown
  variation : AlterationReview := .unknown
  deriving Repr

inductive CalendarComponent where
  | beginning | duration
  deriving BEq, Repr

def DeadlineTerms.usesDefault (t : DeadlineTerms) (b : Instrument) (component : CalendarComponent) : Guard :=
  let variation := t.variation.departure b
  match t.variation with
  | .altered departure => .all [variation,
    .check "Die wirksame Urkundenbestimmung ändert diesen Bestandteil der Vorlegungsfrist nicht"
      (if component == .beginning then departure.start.isNone else departure.duration.isNone)]
  | _ => .deny variation

def DeadlineTerms.isCoupon (t : DeadlineTerms) (b : Instrument) : Guard :=
  if t.due.key != b.key then gap couponSource "Klassifikation des genau bezeichneten Zins-, Renten- oder Gewinnanteilscheins"
  else
    let assessed := t.kindAppliesToTheExactPaper
    match t.kind with
    | .interestCoupon | .annuityCoupon | .profitShareCoupon =>
      fact couponSource "Die konkrete Urkunde ist ein Zins-, Renten- oder Gewinnanteilschein" assessed
    | .bearerDebt .. => fact couponSource "Die konkrete Urkunde ist einer der in Absatz 2 genannten Scheine" (absentEvidence assessed)
    | .unknown => gap couponSource "Maßgebliche Urkundenart für die Vorlegungsfrist"
    | .disputed => fact couponSource "Urkundenart für die Vorlegungsfrist ist streitig" .disputed

def DeadlineTerms.yearEnd (d : Date) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip d.year 12 31

structure CalendarBase where
  begins : DayStart
  span : Span
  afterLast : Date
  deriving Repr

def CalendarBase.create (start : DayStart) (span : Span) : Option CalendarBase :=
  match Deadlines.periodEnd start.day start.basis span with
  | .ok endDate => some ⟨start,span,endDate.lastDay.addDays 1⟩
  | .error _ => none

def DeadlineTerms.base (t : DeadlineTerms) (b : Instrument) : Guard × Option CalendarBase :=
  let coupon := t.isCoupon b
  let kind := Guard.any [coupon,.deny coupon]
  let change := t.variation.departure b
  let (scope,modifiedStart,modifiedDuration) := match t.variation with
    | .altered adjustment => (change,adjustment.start,adjustment.duration)
    | _ => (Guard.deny change,none,none)
  let (begins,start) := match modifiedStart with
    | some date => (Guard.top,date)
    | none => (.all [t.due.establishedFor b.key,kind],
      if coupon.established then ⟨yearEnd t.due.moment.day,.event⟩ else t.due.moment)
  let (duration,span) := match modifiedDuration with
    | some term => (Guard.top,term)
    | none => (kind,.years (if coupon.established then 4 else 30))
  let status := Guard.all [scope,begins,duration]
  let result := if status.established then CalendarBase.create start span else none
  let verified := if status.established && result.isNone then
    .all [status,gap expirySource "Kalendarisch bestimmbarer Beginn und Dauer der Vorlegungsfrist"]
  else status
  (verified,result)

inductive ClockPurpose where
  | presentation | limitation
  deriving BEq, Repr

/-- Die Wirkung aus § 802 braucht die zugehörige gerichtliche Sperre.
    Eine allgemeine Verjährungshemmung kann nur ihren belegten Bereich erreichen. -/
inductive RelatedEpisode where
  | paymentBan (actual : StayReview)
  | limitationOnly (key : Key) (claimant : String) (interval : Episode)
  deriving Repr

def RelatedEpisode.pertainsTo (item : RelatedEpisode) (purpose : ClockPurpose) : Bool :=
  match item with
  | .paymentBan _ => true
  | .limitationOnly .. => purpose == .limitation

def RelatedEpisode.scoped (item : RelatedEpisode) (b : Instrument) (claimant source : String)
    (asOfTick : Tick) (asOf : Date) : Guard × Episode :=
  let mismatch := gap source "Hemmungsabschnitt gehört nicht zu derselben Urkunde und dem erfassten Berechtigten"
  match item with
  | .paymentBan actual =>
    let scope :=
      if actual.key != b.key || actual.applicant != claimant then mismatch
      else if actual.asOfTick > asOfTick || compare actual.asOf asOf == .gt then
        gap source "Aktenstand der Zahlungssperre ist für den bewerteten Zeithorizont abzugrenzen"
      else .top
    (scope,actual.asEpisode b)
  | .limitationOnly key person interval =>
    (if key != b.key || person != claimant || interval.start.subject != b.key.promise then mismatch
      else .top,interval)

structure PeriodHistory where
  claim : Key
  claimant : String
  episodes : List RelatedEpisode := []
  fullyExamined : Evidence := .unknown
  residualCalendarRulesResolved : Evidence := .unknown
  maxCountingDays : Nat := 16000
  deriving Repr

def PeriodHistory.afterLast (h : PeriodHistory) (b : Instrument) (claimant : String) (base : CalendarBase)
    (purpose : ClockPurpose) (source : String) (asOfTick : Tick) (asOf : Date) : Guard × Option Date :=
  let relevant := (h.episodes.filter (·.pertainsTo purpose)).map (fun item => item.scoped b claimant source asOfTick asOf)
  if h.claim != b.key || h.claimant != claimant || claimant.isEmpty then
    (gap source "Fristverlauf genau der bezeichneten Urkunde und Person",none)
  else
    let confirmed := Guard.all (relevant.map Prod.fst ++ [
      fact source "Weitere für die konkrete Frist einschlägige Ereignisse sind vollständig geprüft"
        (if h.fullyExamined == .no then .unknown else h.fullyExamined),
      fact source "Die im geprüften Zeitverlauf zusätzlich maßgeblichen Kalender- und Fristregeln sind geklärt"
        (if h.residualCalendarRulesResolved == .no then .unknown else h.residualCalendarRulesResolved)])
    if !confirmed.established then (confirmed,none)
    else if relevant.isEmpty then (confirmed,some base.afterLast)
    else
      let input : ClockInput := ⟨b.key.promise,base.begins.firstCounted,base.afterLast,.yes,h.maxCountingDays⟩
      match computeClock input (relevant.map Prod.snd) with
      | .closed _ lawfulBoundary => (confirmed,some lawfulBoundary)
      | .openClock issue _ =>
        (gap source s!"Verbleibende Frage zur Beeinflussung der Frist: {reprStr issue}",none)

theorem PeriodHistory.limitationEpisodePreservesPresentation (h : PeriodHistory) (b : Instrument)
    (claimant : String) (base : CalendarBase) (source : String) (asOfTick : Tick) (asOf : Date)
    (key : Key) (person : String) (interval : Episode) :
    ({h with episodes := .limitationOnly key person interval :: h.episodes}.afterLast
      b claimant base .presentation source asOfTick asOf) =
      h.afterLast b claimant base .presentation source asOfTick asOf := by
  rfl

inductive SubmissionKind where
  | toIssuer (addressee : String)
  | judicial (court proceeding : String)
  deriving Repr

structure Submission where
  key : Key
  assertedBy : String
  act : String
  date : Date
  kind : SubmissionKind
  evidencedDate : Evidence := .unknown
  legallyEnforcesTheRightInThisInstrument : Evidence := .unknown
  deriving Repr

def Submission.qualifies (p : Submission) (b : Instrument) (asOf : Date) : Guard :=
  if p.key != b.key || p.assertedBy.isEmpty || p.act.isEmpty then
    gap expirySource "Vorlage oder gerichtliche Geltendmachung der genau bezeichneten Schuldverschreibung"
  else .all [
    .check "Die zeitlich zugeordnete Geltendmachung ist bereits erfolgt" (compare p.date asOf != .gt),
    fact expirySource "Der konkrete Vorgang und sein Kalendertag sind bestätigt" p.evidencedDate,
    match p.kind with
    | .toIssuer actual => .check "Die Einlösung wurde gegenüber dem Aussteller der Urkunde geltend gemacht" (actual == b.key.issuer)
    | .judicial court proceeding =>
      .check "Rechtlich einschlägige gerichtliche Geltendmachung ist als eigenes Verfahren bezeichnet"
        (!court.isEmpty && !proceeding.isEmpty),
    fact (match p.kind with | .judicial .. => courtSource | _ => expirySource)
      "Geltendmachung betrifft rechtlich gerade den Anspruch aus der konkret bezeichneten Urkunde"
      p.legallyEnforcesTheRightInThisInstrument]

def Submission.timely (p : Submission) (b : Instrument) (asOf afterLast : Date) : Guard :=
  .all [p.qualifies b asOf,
    .check "Der nachgewiesene Vorgang liegt vor dem Zeitpunkt nach Ablauf des letzten Vorlegungstags"
      (compare p.date afterLast == .lt)]

structure PresentationFile where
  candidate : Option Submission := none
  noOtherTimelyAssertionAtAssessment : Evidence := .unknown
  deriving Repr

def PresentationFile.saved (f : PresentationFile) (b : Instrument) (asOf afterLast : Date) : Guard :=
  let other := fact expirySource "Eine weitere rechtzeitige Vorlage oder gerichtliche Geltendmachung ist aus der vollständigen Akte festzustellen"
    (absentEvidence f.noOtherTimelyAssertionAtAssessment)
  match f.candidate with
  | some p => .any [p.timely b asOf afterLast,other]
  | none => other

structure Review where
  terms : DeadlineTerms
  circulation : Circulation
  claimant : String
  ticksAtAssessment : Tick
  assessmentCalendarDateMatchesTheEventHorizon : Evidence := .unknown
  presentations : PresentationFile
  presentationHistory : PeriodHistory
  limitationHistory : PeriodHistory
  asOf : Date
  deriving Repr

def Review.presentationEnd (r : Review) (b : Instrument) : Guard × Option Date :=
  let (proof,base) := r.terms.base b
  let basis := Guard.all [proof,r.circulation.binds b r.ticksAtAssessment,
    fact expirySource "Kalendertag des Stichtags entspricht dem Bewertungszeitpunkt der konkreten Urkunde"
      r.assessmentCalendarDateMatchesTheEventHorizon]
  match base with
  | some value =>
    let (g,result) := r.presentationHistory.afterLast b r.claimant value .presentation expirySource
      r.ticksAtAssessment r.asOf
    let qualified := Guard.all [basis,g]
    (qualified,if qualified.established then result else none)
  | none => (basis,none)

def Review.extinguished (r : Review) (b : Instrument) : Guard :=
  let (g,limit) := r.presentationEnd b
  .all [g,match limit with
    | some actual => .all [
      .check "Die Vorlegungsfrist ist zum geprüften Kalendertag abgelaufen" (compare r.asOf actual != .lt),
      .deny (r.presentations.saved b r.asOf actual)]
    | none => gap expirySource "Festgestelltes Ende der für den konkreten Anspruch laufenden Vorlegungsfrist"]

def Review.expiredLimitation (r : Review) (b : Instrument) : Guard × Option Date :=
  let (g,boundary) := r.presentationEnd b
  match boundary with
  | none => (.all [g,gap limitationSource "Festgestelltes Ende der Vorlegungsfrist"],none)
  | some startDay =>
    let condition := Guard.all [g,r.presentations.saved b r.asOf startDay]
    match CalendarBase.create ⟨startDay,.dayStart⟩ (.years 2) with
    | none => (.all [condition,gap limitationSource "Kalendergrenze der zweijährigen Verjährungsfrist"],none)
    | some base =>
      let (limitation,endBoundary) := r.limitationHistory.afterLast b r.claimant base .limitation limitationSource
        r.ticksAtAssessment r.asOf
      let clock := Guard.all [condition,limitation]
      let endStatus := match endBoundary with
        | some deadline => .all [clock,
          .check "Die ausgehend vom endgültigen Vorlegungsfristende berechnete Verjährung ist eingetreten"
            (compare r.asOf deadline != .lt)]
        | none => clock
      (endStatus, if clock.established then endBoundary else none)

end GermanLegalLean.BGB.BearerPresentationPeriods
