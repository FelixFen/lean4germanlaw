import GermanLegalLean.Statutes.HGB.AcquirerLiabilityOnFirmContinuation
import GermanLegalLean.Statutes.BGB.LimitationSuspension
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.HGB.FormerHolderAfterLiability

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date)
open CompanyRegister (Assessment)
open AcquirerLiabilityOnFirmContinuation (BusinessTakeover BusinessObligation AgreementEvidence)
open BGB.LimitationSuspension (Pursuit204 ProceduralEnd Resumption Episode)
open BGB.LimitationEffects (MinimumCause Cancellation)

abbrev deadlineSource := "hgb.26.1.1.five-year-maturity-and-protection"
abbrev publicSource := "hgb.26.1.1.public-law-administrative-act"
abbrev registerSource := "hgb.26.1.2.register-entry-of-new-holder-at-main-establishment"
abbrev noticeSource := "hgb.26.1.2.public-announcement-starts-term"
abbrev adjustmentSource := "hgb.26.1.3.corresponding-civil-limitation-provisions"
abbrev writtenSource := "hgb.26.2.1.written-acknowledgment-replaces-title"

structure ClaimReview where
  assessment : Assessment
  claimId : String
  formerHolder : String
  dueAt : Observation
  publicLaw : Evidence := .unknown
  deriving Repr

def ClaimReview.identified (c : ClaimReview) (source : String) : Guard := .all [
  c.assessment.scope source,
  .check "Forderung und früherer Geschäftsinhaber sind bezeichnet" (!c.claimId.isEmpty && !c.formerHolder.isEmpty)]

structure MainRegisterEntry where
  incomingHolder : String
  business : String
  court : String
  mainEstablishmentCourt : String
  entered : Observation
  sameFirm : Evidence := .unknown
  deriving Repr

def MainRegisterEntry.sameRegistration (r : MainRegisterEntry) (a : BusinessTakeover) : Guard := .all [
  .check "Eintragung betrifft den neuen Inhaber des übernommenen Handelsgeschäfts"
    (r.incomingHolder == a.newHolder && r.business == a.business),
  .check "Eintragung beim Registergericht der Hauptniederlassung"
    (!r.court.isEmpty && r.court == r.mainEstablishmentCourt),
  .fact "Eintragungsbefund betrifft die fortgeführte Firma" r.sameFirm [registerSource]]

def MainRegisterEntry.registrationOf (r : MainRegisterEntry) (a : BusinessTakeover) : Guard := .all [
  r.sameRegistration a,
  r.entered.seen a.assessment.asOf "Eintragung des neuen Inhabers" [registerSource]]

inductive LiabilityBasis where
  | firmContinuation (agreement : AgreementEvidence) (entry : MainRegisterEntry)
  | customaryAnnouncement (announcedBy obligationId : String) (tradeCustomary : Evidence) (published : Observation)
  deriving Repr

def LiabilityBasis.incomingLiability (basis : LiabilityBasis) (a : BusinessTakeover)
    (o : BusinessObligation) : Guard :=
  match basis with
  | .firmContinuation agreement _ => AcquirerLiabilityOnFirmContinuation.liableFor a o agreement
  | .customaryAnnouncement sender id customary time =>
    AcquirerLiabilityOnFirmContinuation.liableWithoutFirmContinuation a o
      (.announcedAssumption sender id customary time)

def LiabilityBasis.trigger (basis : LiabilityBasis) (a : BusinessTakeover) (o : BusinessObligation) : Observation :=
  match basis with
  | .firmContinuation _ entry =>
    if (entry.sameRegistration a).established then entry.entered else .unknown
  | .customaryAnnouncement _ _ _ published =>
    if (basis.incomingLiability a o).established then published else .unknown

def LiabilityBasis.startSource : LiabilityBasis → String
  | .firmContinuation .. => registerSource
  | .customaryAnnouncement .. => noticeSource

def firstRunningDay (event : Date) : Date := event.addDays 1

def unmodifiedBoundary (event : Date) : Option Date :=
  (BGB.Deadlines.periodEnd event .event (.years 5)).toOption.map (·.lastDay.addDays 1)

inductive Suspension where
  | pursuit (against claimId : String) (applicable : Evidence) (activity : Pursuit204)
      (ending : ProceduralEnd) (resumptions : List Resumption := [])
  | forceMajeure (fromDay untilDay lastSixBegin : BGB.LimitationSuspension.DayFact)
      (preventedByForce entersWindow : Evidence)
  deriving Repr

def Suspension.episodes (s : Suspension) (c : ClaimReview) : List Episode :=
  let scope : BGB.LimitationSuspension.Scope := ⟨c.claimId,c.claimId,.yes,c.assessment.pinnedVersionApplies⟩
  match s with
  | .pursuit debtor id applicable activity ending resumptions =>
    if debtor == c.formerHolder then
      BGB.LimitationSuspension.episodes204
        { scope with proceedingClaim := id, personalAndMaterialReach := applicable } activity ending resumptions
    else []
  | .forceMajeure fromDay untilDay lastSixBegin prevented entersWindow =>
    [BGB.LimitationSuspension.forceMajeure scope fromDay untilDay lastSixBegin prevented entersWindow]

structure DeadlineHistory where
  suspensions : List Suspension := []
  floors : List MinimumCause := []
  complete : Evidence := .unknown
  maxDays : Nat := 15000
  deriving Repr

def applyMinimum (c : ClaimReview) (cause : MinimumCause) (boundary : Date) : Option Date :=
  let result := BGB.LimitationEffects.minimumRule
    ⟨c.claimId,c.assessment.asOf.day,cause,.sixMonths .yes,.yes,.yes⟩
  if result.guard.established false then some boundary
  else if result.supported then
    match result.outcome with
    | .minimum (some lastDay) => some (BGB.Limitation.later boundary (lastDay.addDays 1))
    | _ => none
  else none

def DeadlineHistory.boundary (h : DeadlineHistory) (c : ClaimReview) (event : Date) : Option Date := do
  let proposed ← unmodifiedBoundary event
  let first := firstRunningDay event
  let calendar := h.suspensions.flatMap (·.episodes c)
  let afterSuspension ← if calendar.isEmpty && h.complete == .yes then some proposed
    else match BGB.LimitationSuspension.computeClock ⟨c.claimId,first,proposed,h.complete,h.maxDays⟩ calendar with
    | .closed _ adjusted => some adjusted
    | .openClock _ _ => none
  h.floors.foldlM (fun boundary cause => applyMinimum c cause boundary) afterSuspension

def DeadlineHistory.changedBoundary (h : DeadlineHistory) (c : ClaimReview) (event : Date) : Guard :=
  match unmodifiedBoundary event, h.boundary c event with
  | some original, some effective =>
    .check "Die entsprechend anwendbaren Vorschriften verschieben den Fristablauf"
      (compare original effective == .lt)
  | _, _ => .fact "Das Ende der angepassten Frist ist für denselben Anspruch geklärt" .unknown [adjustmentSource]

inductive ProtectionKind where
  | finalJudgment | enforceableSettlement | enforceableInstrument | enforceableInsolvencyDetermination
  | enforcementAct (cancellation : Option Cancellation) (cancellationComplete : Evidence)
  | enforcementApplication (cancellation : Option Cancellation) (cancellationComplete : Evidence)
  | administrativeAct | writtenAcknowledgment | other | unresolved
  deriving Repr

structure Protection where
  kind : ProtectionKind
  claimId : String
  concernsHolder : String
  atTime : Observation
  legalQualification : Evidence := .unknown
  deriving Repr

def Protection.linked (p : Protection) (c : ClaimReview) (source : String) : Guard := .all [
  .check "Maßnahme betrifft den konkreten Anspruch gegen den früheren Inhaber"
    (p.claimId == c.claimId && p.concernsHolder == c.formerHolder),
  .fact "Die bezeichnete Maßnahme erfüllt ihre rechtlichen Voraussetzungen" p.legalQualification [source],
  p.atTime.seen c.assessment.asOf "Maßnahme liegt zum Prüfungsstichtag bereits vor" [source]]

def Protection.enforcementNotReversed (p : Protection) (c : ClaimReview)
    (kind : BGB.LimitationEffects.RestartKind) (cancellation : Option Cancellation) (complete : Evidence) : Guard :=
  match p.atTime.when?.bind (·.tick?), c.assessment.asOf.tick? with
  | some happened, some asOf =>
    let facts : BGB.LimitationEffects.RestartFacts :=
      ⟨c.claimId,happened,asOf,kind,p.legalQualification,.yes,cancellation,complete⟩
    let evidence := if facts.excluded.established then Evidence.no
      else if facts.excluded.established false then .yes else .unknown
    .fact "Die Vollstreckungsmaßnahme ist nicht nach § 212 Abs. 2 oder 3 BGB entfallen"
      evidence [adjustmentSource]
  | _, _ => .fact "Zeitliche Wirkung einer Aufhebung oder Erledigung der Vollstreckungsmaßnahme" .unknown [adjustmentSource]

def Protection.administrative (p : Protection) (c : ClaimReview) : Guard :=
  match p.kind with
  | .administrativeAct => .all [
    p.linked c publicSource,
    .fact "Die Verbindlichkeit ist öffentlich-rechtlich" c.publicLaw [publicSource]]
  | .unresolved => .fact "Erlass eines einschlägigen Verwaltungsakts" .unknown [publicSource]
  | _ => .bottom

def Protection.acknowledgment (p : Protection) (c : ClaimReview) : Guard :=
  match p.kind with
  | .writtenAcknowledgment => p.linked c writtenSource
  | .unresolved => .fact "Schriftliches Anerkenntnis des früheren Inhabers" .unknown [writtenSource]
  | _ => .bottom

def Protection.qualifies (p : Protection) (c : ClaimReview) : Guard :=
  match p.kind with
  | .finalJudgment | .enforceableSettlement | .enforceableInstrument | .enforceableInsolvencyDetermination =>
    p.linked c deadlineSource
  | .enforcementAct cancellation complete =>
    .all [p.linked c deadlineSource, p.enforcementNotReversed c .enforcementAct cancellation complete]
  | .enforcementApplication cancellation complete =>
    .all [p.linked c deadlineSource, p.enforcementNotReversed c .application cancellation complete]
  | .administrativeAct => p.administrative c
  | .writtenAcknowledgment => p.acknowledgment c
  | .unresolved => .fact "Welche Maßnahme die Nachhaftung erhält, ist noch offen" .unknown [deadlineSource]
  | .other => .bottom

structure RetentionWindow where
  claim : ClaimReview
  trigger : Observation
  history : DeadlineHistory
  steps : List Protection
  stepsComplete : Evidence := .unknown
  deriving Repr

def RetentionWindow.exclusiveBoundary (w : RetentionWindow) : Option Date := do
  let start ← w.trigger.when?
  if !start.noLaterThan w.claim.assessment.asOf then none
  else w.history.boundary w.claim start.day

def RetentionWindow.expired (w : RetentionWindow) : Guard :=
  match w.exclusiveBoundary with
  | some boundary => .check "Die angepasste Fünfjahresfrist ist abgelaufen"
      (compare boundary w.claim.assessment.asOf.day |>.isLE)
  | none => match w.trigger with
    | .absent => .fact "Die maßgebliche Frist hat begonnen und ist abgelaufen" .no [deadlineSource]
    | .occurred start =>
      if w.claim.assessment.asOf.noLaterThan start then .bottom
      else .fact "Ablauf der angepassten Fünfjahresfrist liegt fest" .unknown [adjustmentSource]
    | _ => .fact "Ablauf der Frist hängt von einem ungeklärten Beginn ab" .unknown [deadlineSource]

def occurredBeforeDay (event : Observation) (asOf : Moment) (boundary : Date)
    (label source : String) : Guard := .all [
  event.seen asOf label [source],
  match event.when? with
  | some happened => .check (label ++ " und liegt vor dem Fristablauf") (compare happened.day boundary == .lt)
  | none => .fact (label ++ " und ist der Frist zeitlich zugeordnet") .unknown [source]]

def RetentionWindow.withinTerm (w : RetentionWindow) (event : Observation) (label source : String) : Guard :=
  match w.exclusiveBoundary with
  | some boundary => occurredBeforeDay event w.claim.assessment.asOf boundary label source
  | none => .fact (label ++ " und liegt vor dem Fristablauf") .unknown [source]

def RetentionWindow.maturityInTime (w : RetentionWindow) : Guard :=
  w.withinTerm w.claim.dueAt "Die Verbindlichkeit wurde fällig" deadlineSource

def RetentionWindow.hasTimelyProtection (w : RetentionWindow)
    (qualifies : Protection → ClaimReview → Guard) (source : String) : Guard :=
  .any (w.steps.map (fun p => .all [
    qualifies p w.claim, w.withinTerm p.atTime "Erhaltungshandlung liegt vor" source]) ++
    [match w.stepsComplete with
    | .yes => .bottom
    | .disputed => .fact "Vollständigkeit der maßgeblichen Maßnahmen ist streitig" .disputed [source]
    | _ => .fact "Weitere rechtzeitige Erhaltungshandlungen sind noch nicht geklärt" .unknown [source]])

def RetentionWindow.preserved (w : RetentionWindow) : Guard := .all [
  w.maturityInTime, w.hasTimelyProtection Protection.qualifies deadlineSource]

def RetentionWindow.released (w : RetentionWindow) : Guard := .all [
  w.claim.identified deadlineSource, w.expired, .deny w.preserved]

structure FormerHolderReview where
  takeover : BusinessTakeover
  obligation : BusinessObligation
  basis : LiabilityBasis
  claim : ClaimReview
  history : DeadlineHistory
  protection : List Protection
  protectionComplete : Evidence := .unknown
  deriving Repr

def FormerHolderReview.inScope (r : FormerHolderReview) : Guard := .all [
  r.claim.identified deadlineSource,
  .check "Rechtsträger, Forderung und Zeitpunkt gehören zur Erwerberhaftung für dieselbe Altverbindlichkeit"
    (r.claim.claimId == r.obligation.id && r.claim.formerHolder == r.takeover.oldHolder &&
      r.takeover.assessment.asOf.noLaterThan r.claim.assessment.asOf &&
      r.claim.assessment.asOf.noLaterThan r.takeover.assessment.asOf),
  r.basis.incomingLiability r.takeover r.obligation]

def FormerHolderReview.window (r : FormerHolderReview) : RetentionWindow :=
  ⟨r.claim,r.basis.trigger r.takeover r.obligation,r.history,r.protection,r.protectionComplete⟩

def FormerHolderReview.starts (r : FormerHolderReview) : Guard := .all [
  r.inScope,
  match r.basis with
  | .firmContinuation _ entry => entry.registrationOf r.takeover
  | .customaryAnnouncement _ _ _ announcement =>
    announcement.seen r.claim.assessment.asOf "Übernahme der Schuld wurde kundgemacht" [noticeSource]]

def FormerHolderReview.limitReleases (r : FormerHolderReview) : Guard := .all [
  r.inScope, r.window.released]

def FormerHolderReview.liabilityPreserved (r : FormerHolderReview) : Guard := .all [
  r.inScope, r.window.preserved]

end GermanLegalLean.HGB.FormerHolderAfterLiability
