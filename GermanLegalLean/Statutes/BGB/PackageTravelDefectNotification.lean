import GermanLegalLean.Statutes.BGB.PackageTravelCure
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.PackageTravelDefectNotification

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking orderedAfter)
open PackageTravelCure (DefectCase TravellerCommunication)
open AvoidanceGrounds (Moment)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev reportSource := "bgb.651o.1.1.notify-the-organiser-without-undue-delay"
abbrev omittedSource := "bgb.651o.2.1.culpable-omission-prevents-cure-for-affected-part"
abbrev reductionSource := "bgb.651o.2.1.1.exclusion-of-reduction-rights-for-affected-part"
abbrev damagesSource := "bgb.651o.2.1.2.exclusion-of-damages-for-affected-part"

def currentTravelLawApplies (b : Booking) (t : Trip) (source : String) : Guard :=
  let effective : Moment := ⟨date("2018-07-01"),0⟩
  b.withConclusion t source fun concluded =>
    match effective.tick? with
    | some first => .check "Abschluss am 1. Juli 2018 oder später gemäß Art. 229 § 42 EGBGB"
        (first ≤ concluded.atTime)
    | none => gap source "Zeitliche Grenze des am 1. Juli 2018 in Kraft getretenen Reisevertragsrechts"

structure DefectRef where
  contract : String
  defect : String
  service : String
  issue : String
  deriving BEq, Repr

def DefectRef.ofCase (b : Booking) (d : DefectCase) : DefectRef :=
  ⟨b.contractId,d.id,d.assessment.scope.service,d.assessment.scope.examinedIssue⟩

def DefectRef.bound (ref : DefectRef) (d : DefectCase) (b : Booking) (source : String) : Guard :=
  if ref == DefectRef.ofCase b d then .top
  else gap source "Der Tatsachenbefund betrifft genau den betrachteten Reisevertrag, Mangel und Leistungsaspekt"

structure AffectedPart where
  defect : DefectRef
  component : String
  firstAffectedAt : Tick
  lastAffectedAt : Tick
  deriving BEq, Repr

def AffectedPart.bound (p : AffectedPart) (d : DefectCase) (b : Booking) (t : Trip) (source : String) : Guard := .all [
  p.defect.bound d b source,
  .check "Anspruchsteil und Betrachtungszeitraum sind bezeichnet" !p.component.isEmpty,
  .check "Anfang und Ende des betreffenden Anspruchsteils liegen in beobachteter Reihenfolge"
    (p.firstAffectedAt ≤ p.lastAffectedAt && p.lastAffectedAt ≤ t.asOf)]

structure ReportingWindow where
  defect : DefectRef
  reportableFrom : Occurrence
  startIsLegallyRelevantForThisDefect : Evidence := .unknown
  reportBy : Datum Tick := .unknown
  deadlineLegallyReflectsWithoutUndueDelay : Evidence := .unknown
  deriving Repr

def ReportingWindow.duty (w : ReportingWindow) (d : DefectCase) (b : Booking) (t : Trip) : Guard := .all [
  currentTravelLawApplies b t reportSource,
  w.defect.bound d b reportSource,
  .check "Beginn der rechtlich maßgeblichen Möglichkeit zur Anzeige ist bezeichnet" !w.reportableFrom.name.isEmpty,
  w.reportableFrom.observed t.asOf "Anzeigeanlass, regelmäßig Kenntnis des Reisenden vom konkreten Mangel" [reportSource],
  fact reportSource "Der bezeichnete Zeitpunkt löst bei diesem Reisenden die unverzügliche Anzeigepflicht für genau diesen Mangel aus"
    w.startIsLegallyRelevantForThisDefect,
  d.established b {t with asOf := w.reportableFrom.atTime},
  b.withConclusion t reportSource fun closing =>
    .all [
      LinkedOnlineTravel.evidenceTimeline [closing,w.reportableFrom] reportSource,
      .check "Der als Mangel angezeigte Umstand betrifft einen bereits abgeschlossenen Reisevertrag"
        (closing.atTime ≤ w.reportableFrom.atTime)]]

def ReportingWindow.withDeadline (w : ReportingWindow) (d : DefectCase) (b : Booking) (t : Trip)
    (compare : Tick → Guard) : Guard := .all [
  w.duty d b t,
  fact reportSource "Letzter Zeitpunkt einer unverzüglichen Anzeige ist für die konkrete Situation rechtlich bewertet"
    w.deadlineLegallyReflectsWithoutUndueDelay,
  w.reportBy.checked "Für die Prüfung zugrunde gelegte zeitliche Grenze der unverzüglichen Anzeige" [reportSource] fun deadline =>
    if deadline < w.reportableFrom.atTime then
      fact reportSource "Der als rechtlich maßgeblich belegte Endzeitpunkt liegt vor Entstehung der Anzeigepflicht" .disputed
    else compare deadline]

structure ReportedDefect where
  defect : DefectRef
  notice : TravellerCommunication
  communicatesExactlyThisDeficiency : Evidence := .unknown
  issuedAfterRecognitionAtSharedTick : Evidence := .unknown
  deriving Repr

def ReportedDefect.received (r : ReportedDefect) (w : ReportingWindow) (d : DefectCase) (b : Booking)
    (t : Trip) : Guard × Option Tick :=
  let (receipt,atTime) := r.notice.received b t reportSource
  let yesNotice := Guard.all [
    r.defect.bound d b reportSource,w.duty d b t,
    fact reportSource "Die Mitteilung zeigt gerade diesen Reisemangel an" r.communicatesExactlyThisDeficiency,
    orderedAfter reportSource "Mitteilung folgt auf den festgestellten Anzeigeanlass" w.reportableFrom r.notice.act.issued
      r.issuedAfterRecognitionAtSharedTick,
    receipt]
  (yesNotice,if yesNotice.established then atTime else none)

def ReportedDefect.prompt (r : ReportedDefect) (w : ReportingWindow) (d : DefectCase) (b : Booking)
    (t : Trip) : Guard :=
  let (guard,atTime) := r.received w d b t
  .all [guard,w.withDeadline d b t fun deadline =>
    match atTime with
    | some reached => .check "Anzeige ging bis zum rechtlich bestimmten Endzeitpunkt beim befugten Empfänger zu"
        (reached ≤ deadline)
    | none => gap reportSource "Genauer Zugang der konkreten Mängelanzeige"]

structure NoticeHistory where
  defect : DefectRef
  reported : List ReportedDefect := []
  checkedThrough : Datum Tick := .unknown
  exhaustiveForCompetingTimelyNotices : Evidence := .unknown
  deriving Repr

private def receiptDatesAgree (records : List ((String × String) × Tick)) : Bool :=
  records.all (fun (identity,stamp) =>
    records.all (fun (other,when) => identity != other || stamp == when))

def NoticeHistory.promptNotice (h : NoticeHistory) (w : ReportingWindow) (d : DefectCase) (b : Booking)
    (t : Trip) : Guard :=
  let matching := h.reported.filter (·.defect == DefectRef.ofCase b d)
  let receipts := matching.filterMap fun candidate =>
    (candidate.received w d b t).2.map fun when =>
      ((candidate.notice.act.issued.name,candidate.notice.act.recipient),when)
  let complete := w.withDeadline d b t fun endAt =>
    h.checkedThrough.checked "Die Akte der Anzeigen ist bis zu einem bezeichneten Zeitpunkt geprüft" [omittedSource]
      fun through =>
        if t.asOf < through then fact omittedSource "Kontrollzeit der Anzeigenakte liegt nach dem Bewertungszeitpunkt" .disputed
        else if through < endAt then gap omittedSource "Vollständige Anzeigenakte reicht bis zur rechtlich maßgeblichen Grenze"
        else fact omittedSource "Eine weitere rechtzeitige Anzeige ist für dieselbe Frist und denselben Mangel belegt"
          (absentEvidence h.exhaustiveForCompetingTimelyNotices)
  .all [
    h.defect.bound d b omittedSource,w.duty d b t,
    LinkedOnlineTravel.evidenceTimeline (w.reportableFrom :: matching.map (·.notice.act.issued)) reportSource,
    if receiptDatesAgree receipts then .top else
      fact reportSource "Die Anzeige mit gleicher Kennung und gleichem Empfänger ist mit zwei Zugangsdaten belegt" .disputed,
    .any (matching.map (fun r => r.prompt w d b t) ++ [complete])]

structure CureCausation where
  part : AffectedPart
  possibleWithTimelyNotice : Evidence := .unknown
  omissionCausedInabilityToCureThisPart : Evidence := .unknown
  assessmentCoversAllOfThisSeparatePart : Evidence := .unknown
  deriving Repr

def CureCausation.prevented (c : CureCausation) (p : AffectedPart) (w : ReportingWindow)
    (d : DefectCase) (b : Booking) (t : Trip) : Guard :=
  let causal := if c.possibleWithTimelyNotice == .no && c.omissionCausedInabilityToCureThisPart == .yes then
      fact omittedSource "Die grundsätzlich unmögliche Abhilfe wird zugleich als erst durch die unterlassene Anzeige vereitelt bezeichnet" .disputed
    else .all [
      fact omittedSource "Eine rechtzeitige Anzeige hätte eine geeignete rechtlich mögliche Abhilfe in diesem Abschnitt eröffnet"
        c.possibleWithTimelyNotice,
      fact omittedSource "Gerade infolge der unterlassenen Anzeige konnte der Veranstalter für diesen Teil nicht Abhilfe schaffen"
        c.omissionCausedInabilityToCureThisPart]
  .all [
    p.bound d b t omittedSource,
    if c.part == p then .top else gap omittedSource "Abhilfebefund bezieht sich genau auf den betrachteten Anspruchsteil",
    if p.lastAffectedAt < w.reportableFrom.atTime then
      .check "Der geprüfte Teil lag vollständig vor Auslösung der Anzeigepflicht" false
    else if p.firstAffectedAt < w.reportableFrom.atTime then
      gap omittedSource "Der betrachtete Teil umfasst Zeiten vor dem Anzeigeanlass und danach. Eine Aufteilung ist für die Ausschlusswirkung erforderlich."
    else .top,
    fact omittedSource "Befund über die vereitelte Abhilfe erfasst den ganzen gesondert ausgewiesenen Teil"
      (if c.assessmentCoversAllOfThisSeparatePart == .no then .unknown else c.assessmentCoversAllOfThisSeparatePart),
    causal]

structure Exclusion where
  window : ReportingWindow
  history : NoticeHistory
  culpablyFailedToNotifyInTime : Evidence := .unknown
  prevention : CureCausation
  deriving Repr

def Exclusion.ground (x : Exclusion) (p : AffectedPart) (d : DefectCase) (b : Booking) (t : Trip) : Guard := .all [
  p.bound d b t omittedSource,x.window.duty d b t,
  .deny (x.history.promptNotice x.window d b t),
  fact omittedSource "Reisender hat die Anzeige gerade dieses Mangels schuldhaft unterlassen"
    x.culpablyFailedToNotifyInTime,
  x.prevention.prevented p x.window d b t]

def Exclusion.excludesReduction (x : Exclusion) (p : AffectedPart) (d : DefectCase) (b : Booking) (t : Trip) : Guard :=
  .all [x.ground p d b t,.fact "Die besondere Ausschlusswirkung erfasst den Anspruchsteil unter § 651m BGB" .yes [reductionSource]]

def Exclusion.excludesDamages (x : Exclusion) (p : AffectedPart) (d : DefectCase) (b : Booking) (t : Trip) : Guard :=
  .all [x.ground p d b t,.fact "Die besondere Ausschlusswirkung erfasst den Anspruchsteil unter § 651n BGB" .yes [damagesSource]]

end GermanLegalLean.BGB.PackageTravelDefectNotification
