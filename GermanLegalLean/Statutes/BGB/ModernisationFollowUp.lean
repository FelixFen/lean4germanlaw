import GermanLegalLean.Statutes.BGB.ModernisationNotice

namespace GermanLegalLean.BGB.ModernisationFollowUp

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef ProjectRef)
open MaintenanceAndModernisation (MaintenanceMeasure Modernisation MeasureRef issue)
open ModernisationNotice (Review Notice NoticeRef)
open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Occurrence)
open TenantImprovementsAndPenalty (contractAt leaseType observedEvent)
open Deadlines (Date dateText)
open Std.Time

abbrev specialTerminationSource := "bgb.555e.1.1.special-termination-after-notice"
abbrev terminationDateSource := "bgb.555e.1.1.end-of-second-following-month"
abbrev declarationDeadlineSource := "bgb.555e.1.2.declaration-by-end-of-following-month"
abbrev minorTerminationSource := "bgb.555e.2.1.corresponding-minor-modernisation-exception"
abbrev protectionSource := "bgb.555e.3.1.adverse-termination-agreement-ineffective"

abbrev agreementSource := "bgb.555f.1.post-contractual-measure-agreements"
abbrev timingSource := "bgb.555f.1.1.timing-of-the-works"
abbrev methodSource := "bgb.555f.1.1.technical-execution"
abbrev defectRightsSource := "bgb.555f.1.2.tenant-warranty-rights"
abbrev expensesSource := "bgb.555f.1.2.tenant-expense-reimbursement"
abbrev futureRentSource := "bgb.555f.1.3.future-rent"

private def premise (source label : String) (evidence : Evidence) : Guard := .fact label evidence [source]
private def gap (source label : String) : Guard := premise source label .unknown

/-- A later assessment can reuse the notice as originally received. Whether
    the landlord's communication legally counts as a modernisation notice
    and whether it meets every requirement of § 555c are separate questions. -/
structure Announcement where
  notice : Notice
  original : Review
  legallyRecognizableAsAnAnnouncement : Evidence := .unknown
  originalPlansRelateToThisReceipt : Evidence := .unknown
  deriving Repr

def Announcement.received (a : Announcement) (later : Review) (lease : LeaseContext) (source : String) : Guard := .all [
  later.inScope lease,
  .check "Die bezeichnete Ankündigung und die aktuelle Prüfung verwenden denselben historischen Maßnahmebezug"
    (a.original.measure.ref == later.measure.ref),
  .check "Der dokumentierte frühere Prüfstand liegt bis zum aktuellen Prüfzeitpunkt vor"
    (a.original.assessment.noLaterThan later.assessment),
  a.notice.received a.original lease,
  premise source "Die konkrete Mitteilung ist rechtlich als Modernisierungsankündigung dieser Maßnahme erkennbar"
    a.legallyRecognizableAsAnAnnouncement]

def Announcement.compliedAtReceipt (a : Announcement) (later : Review) (lease : LeaseContext) (source : String) : Guard := .all [
  a.received later lease source,
  premise source "Die früheren Planangaben und Tatsachen sind für die Normprüfung beim Zugang dieses Schreibens maßgeblich"
    a.originalPlansRelateToThisReceipt,
  a.notice.complies a.original lease]

/-- The unadjusted statutory month-end and the adjusted declaration deadline
    have different consequences. The chosen § 193 office and holiday record
    are provided for the particular legal communication. -/
inductive CalendarPolicy where
  | section193 (place : Option String) (holidays : Deadlines.Holidays) (searchDays : Nat := 7)
  | unadjusted (legallyNoExtension : Evidence)
  | unknown | disputed
  deriving Repr

def closeOfFollowingMonth (anchor : Date) (monthsAfter : Nat) : Deadlines.CalendarEnd :=
  let relevantMonth := anchor.addMonthsClip (Month.Offset.ofNat monthsAfter)
  Deadlines.interpretMonthTerm relevantMonth.year relevantMonth.month .last

structure DeadlineWindow where
  raw : Deadlines.CalendarEnd
  policy : CalendarPolicy
  deriving Repr

def DeadlineWindow.rawEvidence (w : DeadlineWindow) (source : String) : Guard :=
  .atom ⟨s!"Unverschobener Monatsablauf am {dateText w.raw.lastDay}", .yes, .comparison,
    source :: Deadlines.scopeSource :: w.raw.sources⟩

private def DeadlineWindow.withAdjustedEnd (w : DeadlineWindow) (source : String)
    (determination : Date → Guard) : Guard :=
  match w.policy with
  | .section193 place holidays searchDays =>
    let result := Deadlines.adjustEnd .period w.raw (.declaration place) holidays searchDays
    match result.adjusted.final with
    | .ok day => .all [
        .atom ⟨s!"Letzter Tag unter Berücksichtigung von § 193 am {dateText day}", .yes, .comparison,
          [source, Deadlines.workingSource]⟩,
        determination day]
    | .error problem => gap source s!"Werktagsbestimmung nach § 193 bleibt offen ({repr problem})"
  | .unadjusted lawful =>
    match lawful with
    | .yes => .all [
        premise source "Für diese Mitteilung verändert § 193 den Ablauf des maßgeblichen Tages rechtlich nicht" .yes,
        determination w.raw.lastDay]
    | .disputed => premise source "Anwendbarkeit einer Werktagsverschiebung ist streitig" .disputed
    | .unknown | .no => gap source "Geeignete Werktagsregel für die Frist ist belegt"
  | .unknown => gap source "Anwendbarkeit und Ergebnis einer etwaigen Werktagsverschiebung sind geklärt"
  | .disputed => premise source "Werktagsverschiebung ist streitig" .disputed

def DeadlineWindow.timely (w : DeadlineWindow) (time : Moment) (source : String) : Guard := .all [
  w.rawEvidence source,
  if (compare time.day w.raw.lastDay).isLE then .check s!"Zugang am {time.display} liegt bis zum unverschobenen Monatsablauf" true
  else w.withAdjustedEnd source (fun last =>
    .check s!"Zugang am {time.display} liegt bis zum maßgeblichen Monatsablauf" (compare time.day last).isLE)]

def DeadlineWindow.elapsed (w : DeadlineWindow) (time : Moment) (source : String) : Guard := .all [
  w.rawEvidence source,
  if (compare time.day w.raw.lastDay).isLE then .check "Der unverschobene Monatsablauf ist noch nicht überschritten" false
  else w.withAdjustedEnd source (fun last => .check "Der maßgebliche Monatsablauf ist überschritten" (compare last time.day).isLT)]

private def withReceipt (receipt : Observation) (source : String) (check : Moment → Guard) : Guard :=
  match receipt with
  | .occurred event => check event
  | .absent => premise source "Der für die Frist benötigte Zugang ist erfolgt" .no
  | .unknown => gap source "Der für die Frist benötigte Zugang ist zeitlich belegt"
  | .disputed => premise source "Der für die Frist benötigte Zugang ist streitig" .disputed

def observationOrder (first second : Observation) (source label : String) : Guard :=
  withReceipt first source fun firstTime => withReceipt second source fun secondTime =>
    .check label (firstTime.noLaterThan secondTime)

def observationStrictOrder (first second : Observation) (source label : String) : Guard :=
  withReceipt first source fun firstTime => withReceipt second source fun secondTime =>
    if firstTime.noLaterThan secondTime && secondTime.noLaterThan firstTime then
      gap source (label ++ ". Die Reihenfolge am selben erfassten Zeitpunkt bleibt offen.")
    else .check label (firstTime.noLaterThan secondTime)

structure TerminationReview where
  modernisation : Review
  announcement : Announcement
  calendar : CalendarPolicy := .unknown
  deriving Repr

def TerminationReview.minorException (r : TerminationReview) (lease : LeaseContext) : Guard :=
  r.modernisation.minorException lease

def TerminationReview.rightOpened (r : TerminationReview) (lease : LeaseContext) : Guard := .all [
  r.announcement.received r.modernisation lease specialTerminationSource,
  .deny r.modernisation.minorTest]

def TerminationReview.rawExerciseDeadline (r : TerminationReview) : Option Deadlines.CalendarEnd :=
  r.announcement.notice.receipt.when?.map (fun event => closeOfFollowingMonth event.day 1)

def TerminationReview.rawTerminationDate (r : TerminationReview) : Option Deadlines.CalendarEnd :=
  r.announcement.notice.receipt.when?.map (fun event => closeOfFollowingMonth event.day 2)

def TerminationReview.lastDay (r : TerminationReview) (time : Observation) : Guard :=
  withReceipt r.announcement.notice.receipt declarationDeadlineSource fun noticeTime =>
    withReceipt time declarationDeadlineSource fun receivedTime =>
      (DeadlineWindow.mk (closeOfFollowingMonth noticeTime.day 1) r.calendar).timely receivedTime declarationDeadlineSource

def TerminationReview.mayTerminate (r : TerminationReview) (lease : LeaseContext) : Guard := .all [
  r.rightOpened lease, r.lastDay (.occurred r.modernisation.assessment),
  match r.modernisation.assessment.tick? with
  | some time => ModernisationNotice.tenancyAtReceipt lease time
  | none => gap specialTerminationSource "Der das Kündigungsrecht betreffende Bewertungszeitpunkt ist bestimmt"]

structure TerminationDeclaration where
  notice : NoticeRef
  id : String
  tenant : String
  landlord : String
  issued : Observation := .unknown
  received : Observation := .unknown
  declaredThisRightForTheStatutoryEnd : Evidence := .unknown
  legallyReceivedAsThisDeclaration : Evidence := .unknown
  statutoryForm : Form.Facts := {}
  nonResidentialApplicableFormMet : Evidence := .unknown
  deriving Repr

def TerminationReview.statutoryWrittenFormApplies (r : TerminationReview) (lease : LeaseContext) : Guard := .any [
  leaseType lease .housingOnly specialTerminationSource,
  premise specialTerminationSource "Die Anmietung fällt unter die entsprechende Anwendung von § 568 Abs. 1 nach § 578 Abs. 3"
    r.modernisation.institutionalTenancyUnder578III]

def TerminationDeclaration.formMet (exit : TerminationDeclaration) (r : TerminationReview) (lease : LeaseContext) : Guard :=
  let statute := r.statutoryWrittenFormApplies lease
  let writing := if exit.statutoryForm.declarations.isContract then
    gap specialTerminationSource "Die Schriftformprüfung betrifft die einseitige Kündigungserklärung des Mieters"
    else Form.writtenForm exit.statutoryForm
  .any [.all [statute, writing],
    .all [.deny statute, premise specialTerminationSource "Für die Kündigung im Nichtwohnraum sind die weiteren im Fall einschlägigen Formerfordernisse erfüllt"
      exit.nonResidentialApplicableFormMet]]

def TerminationDeclaration.effective (exit : TerminationDeclaration) (r : TerminationReview) (lease : LeaseContext) : Guard := .all [
  r.rightOpened lease,
  .check "Die Kündigung bezieht sich auf diese Ankündigung und beide Parteien des Mietverhältnisses"
    (exit.notice == r.announcement.notice.ref && !exit.id.isEmpty && exit.tenant == lease.key.tenant &&
      exit.landlord == lease.key.landlord),
  exit.issued.seen r.modernisation.assessment "Mieter hat die bezeichnete Kündigungserklärung abgegeben" [specialTerminationSource],
  exit.received.seen r.modernisation.assessment "Die Kündigung ist dem zugeordneten Vermieter zugegangen" [declarationDeadlineSource],
  premise declarationDeadlineSource "Der Zugang betrifft genau diese Kündigungserklärung des Mieters" exit.legallyReceivedAsThisDeclaration,
  premise specialTerminationSource "Die Kündigung übt das bezeichnete Sonderkündigungsrecht auf den gesetzlich zulässigen Termin aus"
    exit.declaredThisRightForTheStatutoryEnd,
  observationStrictOrder r.announcement.notice.receipt exit.issued specialTerminationSource
    "Die Kündigung wurde nach dem Zugang der Ankündigung abgegeben",
  observationOrder exit.issued exit.received declarationDeadlineSource "Kündigungszugang liegt seit Abgabe dieser Kündigung",
  withReceipt exit.received specialTerminationSource fun event =>
    match event.tick? with
    | some time => ModernisationNotice.tenancyAtReceipt lease time
    | none => gap specialTerminationSource "Zeitliche Zuordnung der Kündigung zum Mietverhältnis ist belegt",
  r.lastDay exit.received,
  exit.formMet r lease]

def TerminationReview.findings (r : TerminationReview) (lease : LeaseContext)
    (exit : Option TerminationDeclaration := none) : List (Branch String) :=
  let subject := r.modernisation.measure.ref.subject
  let atTime := r.modernisation.assessment.tick?.getD r.modernisation.measure.ref.assessedAt
  let right := r.rightOpened lease
  let base : List (Branch String) := [
    issue "555e-tenant-may-terminate-after-announcement" [specialTerminationSource] subject
      "Der Zugang der Modernisierungsankündigung eröffnet das Sonderkündigungsrecht des Mieters." right atTime,
    issue "555e-special-right-can-still-be-exercised" [specialTerminationSource, declarationDeadlineSource] subject
      "Das Sonderkündigungsrecht kann zum Prüfzeitpunkt noch ausgeübt werden." (r.mayTerminate lease) atTime,
    issue "555e-minor-modernisation-excludes-special-termination" [minorTerminationSource] subject
      "Wegen der geringfügigen Modernisierung gilt das Sonderkündigungsrecht nach § 555e Abs. 1 nicht."
      (r.minorException lease) atTime]
  let dates := match r.rawExerciseDeadline, r.rawTerminationDate with
    | some deadline, some endDay => [
      issue "555e-unadjusted-exercise-month-end" [declarationDeadlineSource] subject
        s!"Der Folgemonat seit Zugang endet am {dateText deadline.lastDay}. Eine Verschiebung der Erklärungsfrist wird gesondert geprüft." right atTime,
      issue "555e-statutory-termination-month-end" [terminationDateSource] subject
        s!"Eine wirksame Sonderkündigung beendet das Mietverhältnis mit Ablauf des {dateText endDay.lastDay}." right atTime]
    | _, _ => []
  let exercised := match exit with
    | none => []
    | some declaration =>
      let g := declaration.effective r lease
      let effect := r.rawTerminationDate.bind fun date => (Moment.mk (date.lastDay.addDays 1) 0).tick?
      let description := r.rawTerminationDate.map fun date =>
        s!"Die Sonderkündigung wirkt mit Ablauf des {dateText date.lastDay}."
      [⟨"555e-special-termination-validly-exercised", [specialTerminationSource, declarationDeadlineSource, terminationDateSource],
        subject ++ " · " ++ declaration.id, description.getD "Die Sonderkündigung wurde zum gesetzlichen Termin erklärt.",
        g, if g.established then effect else none⟩]
  base ++ dates ++ exercised

structure RestrictiveTerminationClause where
  lease : LeaseRef
  id : String
  concluded : Occurrence
  legallyAgreed : Evidence := .unknown
  changesThisSectionToTenantDisadvantage : Evidence := .unknown
  deriving Repr

def RestrictiveTerminationClause.ineffective (c : RestrictiveTerminationClause) (lease : LeaseContext) (asOf : Tick) : Guard := .all [
  contractAt lease asOf protectionSource,
  leaseType lease .housingOnly protectionSource,
  .check "Die Abrede ist konkret und gehört demselben Mietverhältnis an" (c.lease == lease.key && !c.id.isEmpty),
  observedEvent c.concluded asOf protectionSource "Zeitpunkt der betroffenen Vereinbarung",
  premise protectionSource "Die bezeichnete Abrede wurde zwischen diesen Vertragsparteien getroffen" c.legallyAgreed,
  premise protectionSource "Die Abrede weicht gerade von § 555e zum Nachteil des Mieters ab"
    c.changesThisSectionToTenantDisadvantage]

def RestrictiveTerminationClause.finding (c : RestrictiveTerminationClause) (lease : LeaseContext) (asOf : Tick) : Branch String :=
  issue "555e-adverse-agreement-is-ineffective" [protectionSource] (c.lease.subject ++ " · " ++ c.id)
    "Die den Mieter benachteiligende Abrede über das Sonderkündigungsrecht ist nach § 555e Abs. 3 unwirksam."
    (c.ineffective lease asOf) asOf

inductive AgreementWorks where
  | maintenance (works : MaintenanceMeasure)
  | modernisation (works : Modernisation)
  deriving Repr

def AgreementWorks.ref : AgreementWorks → MeasureRef
  | .maintenance works => works.ref
  | .modernisation works => works.ref

def AgreementWorks.hasStatutoryOccasion (works : AgreementWorks) (lease : LeaseContext) : Guard :=
  match works with
  | .maintenance m => m.tolerance lease
  | .modernisation m => m.qualifies lease

inductive AgreementSubject where
  | timing | technicalExecution | tenantWarranty | tenantExpenses | futureRent
  deriving BEq, Repr

def AgreementSubject.source : AgreementSubject → String
  | .timing => timingSource
  | .technicalExecution => methodSource
  | .tenantWarranty => defectRightsSource
  | .tenantExpenses => expensesSource
  | .futureRent => futureRentSource

inductive EqualMarkOrder where
  | leaseFirst | simultaneous | agreementFirst | unknown | disputed
  deriving Repr

structure MeasureAgreement where
  project : ProjectRef
  id : String
  tenant : String
  landlord : String
  concluded : Occurrence
  thisMeasureCausedAgreement : Evidence := .unknown
  bothPartiesAgreed : Evidence := .unknown
  addressed : AgreementSubject → Evidence := fun _ => .unknown
  orderingAtEqualMark : EqualMarkOrder := .unknown

def MeasureAgreement.postdatesLease (a : MeasureAgreement) (lease : LeaseContext) : Guard :=
  match lease.formation.established, a.concluded.established with
  | .yes, .yes =>
    if lease.formation.atTime == a.concluded.atTime then
      match a.orderingAtEqualMark with
      | .leaseFirst => premise agreementSource "Bei derselben Zeitmarke ist der frühere Mietvertragsschluss gesondert belegt" .yes
      | .simultaneous => premise agreementSource "Die Anlassvereinbarung war beim selben Abschluss des Mietvertrags getroffen" .no
      | .agreementFirst => premise agreementSource "Die Anlassvereinbarung war bereits vor Abschluss des Mietvertrags getroffen" .no
      | .unknown => gap agreementSource "Reihenfolge der Abschlüsse bei gleicher erfasster Zeitmarke"
      | .disputed => premise agreementSource "Die Reihenfolge bei gleicher erfasster Zeitmarke ist streitig" .disputed
    else .check "Die Anlassvereinbarung wurde erst nach Abschluss des Mietvertrags getroffen"
      (lease.formation.atTime < a.concluded.atTime)
  | .disputed, _ | _, .disputed => premise agreementSource "Reihenfolge der Abschlüsse ist streitig" .disputed
  | _, _ => gap agreementSource "Abschlussreihenfolge ist anhand beider belegter Zeitpunkte geprüft"

/-- The result concerns agreement competence under § 555f, independently of
    the content review of a given clause under other statutory rules. -/
def MeasureAgreement.permitted (a : MeasureAgreement) (works : AgreementWorks) (lease : LeaseContext) (asOf : Tick) : Guard := .all [
  works.hasStatutoryOccasion lease,
  works.ref.reviewWithinArchive lease asOf agreementSource,
  .check "Vereinbarung, Maßnahme, Mietvertrag und beide Parteien stimmen überein"
    (a.project == works.ref.project && a.tenant == lease.key.tenant && a.landlord == lease.key.landlord && !a.id.isEmpty),
  contractAt lease asOf agreementSource,
  observedEvent a.concluded asOf agreementSource "Abschluss der bestimmten Vereinbarung ist belegt",
  a.postdatesLease lease,
  premise agreementSource "Genau diese Maßnahme ist der rechtlich festgestellte Anlass der späteren Vereinbarung"
    a.thisMeasureCausedAgreement,
  premise agreementSource "Vermieter und Mieter haben sich über die konkret zugeordnete Vereinbarung geeinigt"
    a.bothPartiesAgreed]

def MeasureAgreement.covers (a : MeasureAgreement) (works : AgreementWorks) (lease : LeaseContext) (asOf : Tick)
    (subject : AgreementSubject) : Guard := .all [
  a.permitted works lease asOf,
  premise subject.source "Die konkrete Vereinbarung regelt den geprüften Gegenstand" (a.addressed subject)]

def MeasureAgreement.findings (a : MeasureAgreement) (works : AgreementWorks) (lease : LeaseContext) (asOf : Tick) : List (Branch String) :=
  let subject := works.ref.subject ++ " · " ++ a.id
  issue "555f-post-contractual-agreement-on-a-measure" [agreementSource] subject
    "Die Parteien können die bezeichnete Anlassvereinbarung nach § 555f treffen."
    (a.permitted works lease asOf) asOf ::
  [AgreementSubject.timing, .technicalExecution, .tenantWarranty, .tenantExpenses, .futureRent].map fun topic =>
    let (id, description) := match topic with
      | .timing => ("555f-agreement-on-timing", "Die Anlassvereinbarung betrifft die zeitliche Durchführung der Maßnahme.")
      | .technicalExecution => ("555f-agreement-on-execution", "Die Anlassvereinbarung betrifft die technische Durchführung der Maßnahme.")
      | .tenantWarranty => ("555f-agreement-on-warranty", "Die Anlassvereinbarung betrifft Gewährleistungsrechte des Mieters.")
      | .tenantExpenses => ("555f-agreement-on-expenses", "Die Anlassvereinbarung betrifft Aufwendungsersatzansprüche des Mieters.")
      | .futureRent => ("555f-agreement-on-future-rent", "Die Anlassvereinbarung betrifft die künftige Miethöhe.")
    issue id [topic.source] subject description (a.covers works lease asOf topic) asOf

namespace Examples

private def day (year : Year.Offset) (month : Month.Ordinal) (date : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month date
private def moment (month : Month.Ordinal) (date : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨day 2027 month date, sec⟩
private def key : LeaseRef := ⟨"Vertrag E12", "Wohnung F52", "Lotte", "Mona"⟩
private def epoch := (Moment.mk (day 2026 10 5) 0).tick?.getD 0
private def horizon := (moment 8 1).tick?.getD 0
private def lease : LeaseContext := ⟨key, ⟨"Mietvertrag E12 geschlossen", epoch, .yes⟩, ⟨epoch, none, horizon, .yes⟩,
  horizon, .residential, .yes, .yes, .yes⟩
private def business := {lease with kind := .nonResidentialRooms}
private def alreadyEnded := {lease with period := {lease.period with endsBefore := (moment 3 1).tick?}}
private def project : ProjectRef := ⟨key, "Wasseranschluss W8 umbauen"⟩
private def measureRef : MeasureRef := ⟨project, (moment 1 11).tick?.getD 0⟩
private def modernisation : Modernisation := {ref := measureRef, structuralAlteration := .yes, sustainablyReducesWaterUse := .yes}
private def initial : Review := ⟨modernisation,moment 2 3,.projected (.found (day 2027 5 1)) .yes,.no,.no,.ordinary559,.no⟩
private def current := {initial with assessment := moment 3 2 600}
private def zone := "Sonnenfels"
private def calendar : CalendarPolicy := .section193 (some zone) [⟨day 2027 3 1, zone, .no⟩]
private def letterRef : NoticeRef := ⟨project, "Brief R10", key.landlord, key.tenant⟩
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }
private def content : ModernisationNotice.RequiredContent :=
  ⟨.yes,.yes,.day (day 2027 5 1),.yes,.yes,.found 4500,.yes,.yes,.no⟩
private def notice : Notice := ⟨letterRef, .occurred (moment 1 31 20000), .yes, text, content, ⟨.yes,.yes⟩⟩
private def term : TerminationReview := ⟨current, ⟨notice, initial, .yes, .yes⟩, calendar⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes, handwrittenNameSignature := .yes}}
private def emailOnly : Form.Facts := {
  declarations := .single {text with
    actualDocument := .no
    actualElectronicDocument := .yes
    ownQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no}
  jointNotarialRecording := .no
  judicialSettlement := .no }
private def exit : TerminationDeclaration := ⟨letterRef,"Kündigung K10",key.tenant,key.landlord,.occurred (moment 2 26 40000),
  .occurred (moment 3 1 55000),.yes,.yes,signed,.yes⟩
private def minor := {term with modernisation := {current with
  negligibleInterferenceWithThisProperty := .yes, leadsOnlyToNegligibleRentIncrease := .yes}}
private def clause : RestrictiveTerminationClause := ⟨key,"Ausschluss der Modernisierungskündigung",lease.formation,.yes,.yes⟩
private def maintenance : MaintenanceMeasure := {ref := measureRef, neededToMaintainCondition := .yes}
private def postAgreement : MeasureAgreement :=
  ⟨project,"Vereinbarung G22",key.tenant,key.landlord,⟨"Vereinbarung geschlossen", (moment 2 7).tick?.getD 0,.yes⟩,
    .yes,.yes,(fun _ => .yes),.unknown⟩
private def simultaneous := {postAgreement with concluded := lease.formation, orderingAtEqualMark := .simultaneous}
private def sameMark := {postAgreement with concluded := {postAgreement.concluded with atTime := lease.formation.atTime}}
private def scopeTime := current.assessment.tick?.getD 0
private def undecided (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem the_declaration_cutoff_and_the_end_of_the_lease_are_distinct :
    (term.rawExerciseDeadline.map (fun d => dateText d.lastDay) == some "2027-02-28") &&
    (term.rawTerminationDate.map (fun d => dateText d.lastDay) == some "2027-03-31") &&
    ((closeOfFollowingMonth (day 2028 1 31) 1).lastDay.day.val == 29) &&
    (exit.effective term lease).established && (term.mayTerminate lease).established false &&
    ({exit with received := .occurred current.assessment}.effective term lease).established false &&
    undecided (exit.effective {term with calendar := .unknown} lease) &&
    ({exit with received := .occurred (moment 2 28 80000)}.effective {term with calendar := .unknown} lease).established := by decide

theorem right_opens_with_identified_announcement_and_carries_separate_form_and_access_limits :
    (term.rightOpened lease).established && (exit.effective term lease).established &&
    (exit.effective term alreadyEnded).established false &&
    ({exit with issued := .occurred (moment 1 22)}.effective term lease).established false &&
    undecided ({exit with issued := notice.receipt}.effective term lease) &&
    ({exit with statutoryForm := emailOnly}.effective term lease).established false &&
    ({exit with statutoryForm := emailOnly}.effective term business).established &&
    ({exit with statutoryForm := emailOnly}.effective {term with modernisation := {current with institutionalTenancyUnder578III := .yes}} business).established false &&
    undecided ({term with announcement := {term.announcement with legallyRecognizableAsAnAnnouncement := .unknown}}.rightOpened lease) := by decide

theorem minor_exception_requires_both_small_effects_and_avoidance_clause_has_its_own_scope :
    (minor.minorException lease).established && (minor.rightOpened lease).established false &&
    ({minor with modernisation := {minor.modernisation with leadsOnlyToNegligibleRentIncrease := .no}}.rightOpened lease).established &&
    (clause.ineffective lease scopeTime).established && (clause.ineffective business scopeTime).established false := by decide

theorem statutory_trigger_and_document_compliance_have_distinct_grounds :
    let incomplete := {term.announcement with notice := {notice with content := {content with natureOfThisWorkDescribed := .no}}}
    (incomplete.received current lease specialTerminationSource).established &&
    (incomplete.compliedAtReceipt current lease specialTerminationSource).established false &&
    ({term with announcement := incomplete}.rightOpened lease).established := by decide

theorem both_types_of_works_can_ground_a_later_agreement :
    (postAgreement.permitted (.maintenance maintenance) lease scopeTime).established &&
    (postAgreement.permitted (.modernisation modernisation) business scopeTime).established &&
    (simultaneous.permitted (.maintenance maintenance) lease scopeTime).established false &&
    undecided (sameMark.permitted (.maintenance maintenance) lease scopeTime) &&
    ({sameMark with orderingAtEqualMark := .leaseFirst}.permitted (.maintenance maintenance) lease scopeTime).established &&
    ({postAgreement with thisMeasureCausedAgreement := .no}.permitted (.maintenance maintenance) lease scopeTime).established false &&
    ({postAgreement with tenant := "Fremder Beteiligter"}.permitted (.maintenance maintenance) lease scopeTime).established false &&
    undecided ({postAgreement with bothPartiesAgreed := .unknown}.permitted (.maintenance maintenance) lease scopeTime) := by decide

theorem agreement_subjects_are_independent_and_the_list_is_not_exhaustive :
    (postAgreement.covers (.modernisation modernisation) lease scopeTime .timing).established &&
    (postAgreement.covers (.modernisation modernisation) lease scopeTime .technicalExecution).established &&
    (postAgreement.covers (.modernisation modernisation) lease scopeTime .tenantWarranty).established &&
    (postAgreement.covers (.modernisation modernisation) lease scopeTime .tenantExpenses).established &&
    (postAgreement.covers (.modernisation modernisation) lease scopeTime .futureRent).established &&
    let other := {postAgreement with addressed := fun _ => .no}
    (other.permitted (.maintenance maintenance) lease scopeTime).established &&
    (other.covers (.maintenance maintenance) lease scopeTime .futureRent).established false := by decide

private def caseOf (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id, description, asOf := some scopeTime, findings,
   issues := ["Geprüft sind die Sonderkündigung und die gesetzliche Befugnis zur Anlassvereinbarung. Weitere Kündigungsrechte, Inhaltskontrolle und Wirksamkeit einzelner Klauseln nach anderen Vorschriften bleiben gesonderte Fragen."]}

def cases : List PackageCase := [
  caseOf "MFO-555E-WERKTAGSENDE" "Zugang der Ankündigung am 31. Januar. Der 28. Februar fällt auf einen Sonntag. Der Kündigungszugang am 1. März ist nach der belegten Feiertagslage rechtzeitig. Die Wirkung bleibt beim Ablauf des 31. März."
    (term.findings lease (some exit)),
  caseOf "MFO-555E-VERSPAETETE-KUENDIGUNG" "Die Kündigung geht erst am 2. März zu. Der 1. März war am maßgeblichen Ort ein Werktag."
    (term.findings lease (some {exit with received := .occurred current.assessment})),
  caseOf "MFO-555E-WERKTAG-OFFEN" "Der Kündigungszugang liegt im März. Die Werktagslage ist offen."
    ({term with calendar := .unknown}.findings lease (some exit)),
  caseOf "MFO-555E-WAEHREND-FRIST-OHNE-KALENDER" "Der Kündigungszugang ist am letzten Tag des unverschobenen Folgemonats belegt. Eine spätere Verschiebung bleibt offen."
    ({term with calendar := .unknown}.findings lease (some {exit with received := .occurred (moment 2 28 80000)})),
  caseOf "MFO-555E-MIETE-SCHON-BEENDET" "Das Mietverhältnis bestand beim Zugang der Ankündigung. Beim Zugang der Kündigung war es bereits beendet."
    (term.findings alreadyEnded (some exit)),
  caseOf "MFO-555E-NUR-TEXTFORM" "Der Mieter kündigt per einfacher E-Mail. Die nach § 568 Abs. 1 anwendbare Schriftform ist ausdrücklich widerlegt."
    (term.findings lease (some {exit with statutoryForm := emailOnly})),
  caseOf "MFO-555E-ANKUENDIGUNG-MANGELHAFT" "Der Brief ist als Modernisierungsankündigung erkennbar. Die nach § 555c erforderliche Angabe zur Art der Maßnahme fehlt."
    ({term with announcement := {term.announcement with notice := {notice with content := {content with natureOfThisWorkDescribed := .no}}}}.findings lease (some exit)),
  caseOf "MFO-555E-BEIDE-AUSWIRKUNGEN-GERING" "Einwirkung auf die Mietsache und Mieterhöhung sind beide unerheblich."
    (minor.findings lease (some exit)),
  caseOf "MFO-555E-EINE-AUSWIRKUNG-GERING" "Die Einwirkung ist gering. Eine unerhebliche Mieterhöhung ist widerlegt."
    ({minor with modernisation := {minor.modernisation with leadsOnlyToNegligibleRentIncrease := .no}}.findings lease (some exit)),
  caseOf "MFO-555E-WOHNRAUMKLAUSEL" "Eine Wohnraumklausel schließt das Sonderkündigungsrecht zum Nachteil des Mieters aus."
    [clause.finding lease scopeTime],
  caseOf "MFO-555E-NICHTWOHNRAUMKLAUSEL" "Geprüft wird die nachteilige Abrede im Nichtwohnraum anhand des § 555e Abs. 3."
    [clause.finding business scopeTime],
  caseOf "MFO-555F-ERHALTUNGSVEREINBARUNG" "Nach Mietvertragsschluss einigen sich die Parteien aus Anlass der konkreten Wartung über Durchführung, Rechte und künftige Miethöhe."
    (postAgreement.findings (.maintenance maintenance) lease scopeTime),
  caseOf "MFO-555F-MODERNISIERUNGSVEREINBARUNG" "Bei Nichtwohnraum schließen dieselben Vertragsparteien nach Mietvertragsschluss eine konkrete Vereinbarung zum Umbau."
    (postAgreement.findings (.modernisation modernisation) business scopeTime),
  caseOf "MFO-555F-GLEICHZEITIG-MIT-MIETVERTRAG" "Die Klausel wurde gleichzeitig mit dem Mietvertrag getroffen."
    (simultaneous.findings (.maintenance maintenance) lease scopeTime),
  caseOf "MFO-555F-GLEICHE-ZEITMARKE-OFFEN" "Beide Vereinbarungen tragen dieselbe Zeitmarke. Ihre rechtlich maßgebliche Abschlussreihenfolge ist unbekannt."
    (sameMark.findings (.maintenance maintenance) lease scopeTime),
  caseOf "MFO-555F-KEIN-ANLASS" "Die später getroffene Abrede beruht nachweislich auf einem anderen Anlass."
    ({postAgreement with thisMeasureCausedAgreement := .no}.findings (.maintenance maintenance) lease scopeTime),
  caseOf "MFO-555F-VERTRAGSABSCHLUSS-OFFEN" "Die Zustimmung beider Parteien zur späteren Maßnahmevereinbarung bleibt offen."
    ({postAgreement with bothPartiesAgreed := .unknown}.findings (.maintenance maintenance) lease scopeTime),
  caseOf "MFO-555F-ANDERER-GEGENSTAND" "Die spätere Anlassvereinbarung bestimmt eine Kontaktperson für Rückfragen. Keines der ausdrücklich benannten Regelungsbeispiele ist betroffen."
    ({postAgreement with addressed := fun _ => .no}.findings (.maintenance maintenance) lease scopeTime)]

end Examples

def package : Package where
  id := "modernisation-follow-up"
  title := "Sonderkündigung und Vereinbarungen über Mietmaßnahmen (§§ 555e, 555f BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ModernisationFollowUp
