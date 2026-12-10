import GermanLegalLean.Statutes.BGB.InterestCouponRights
import GermanLegalLean.Statutes.BGB.BearerPresentationPeriods

namespace GermanLegalLean.BGB.MissingCouponClaims

open BearerDebtInstruments
open BearerPaperCancellation (Loss PaperKind)
open BearerPresentationPeriods (CalendarBase Review)
open BearerPaymentStay (CalendarEvent)
open InterestCouponRights (Coupon)
open SuretyAgreement (fact gap followedBy)
open PerformanceBreach (Occurrence)
open LimitationSuspension (ClockInput Episode computeClock)
open Deadlines (Date)

abbrev claimSource := "bgb.804.1.1.former-holder-may-claim-after-timely-notice-and-presentation-end"
abbrev timelyPathSource := "bgb.804.1.2.timely-presentation-or-judicial-assertion-bars-the-former-holder"
abbrev latePathSource := "bgb.804.1.2.late-presentation-or-judicial-assertion-does-not-bar-the-former-holder"
abbrev limitSource := "bgb.804.1.3.special-claim-limits-after-four-years"
abbrev excludedSource := "bgb.804.2.1.coupon-may-exclude-the-former-holders-special-claim"

structure LossNotice where
  paper : Key
  fromFormerHolder : String
  toIssuer : String
  received : Occurrence
  legallyRelevantDate : CalendarEvent
  identifiesTheReportedLoss : Evidence := .unknown
  wasEffectivelyReportedToIssuer : Evidence := .unknown
  afterLossIfAtSameTime : Evidence := .unknown
  deriving Repr

def LossNotice.timely (notice : LossNotice) (coupon : Coupon) (loss : Loss)
    (asOfTick : Tick) (asOf afterPresentation : Date) (lossDate : Option CalendarEvent := none) : Guard :=
  if notice.paper != coupon.paper.key || notice.fromFormerHolder != loss.priorHolder.holder ||
     notice.toIssuer != coupon.paper.key.issuer then
    gap claimSource "Verlustanzeige des bisherigen Inhabers genau dieses Scheins gegenüber dessen Aussteller"
  else
    let dated := notice.legallyRelevantDate.establishedFor notice.received asOfTick claimSource
    let consistent := match lossDate with
      | none => Guard.top
      | some date =>
        let verified := date.establishedFor loss.act asOfTick claimSource
        if dated.established && verified.established && compare date.day notice.legallyRelevantDate.day == .gt then
          fact claimSource "Der bestätigte Anzeigetag liegt vor dem bestätigten Verlusttag derselben Urkunde" .disputed
        else verified
    .all [dated,consistent,followedBy loss.act notice.received notice.afterLossIfAtSameTime claimSource,
      .check "Die wirksame Anzeige liegt im betrachteten Kalenderhorizont" (compare notice.legallyRelevantDate.day asOf != .gt),
      .check "Die Anzeige liegt vor der Grenze nach Ablauf der Vorlegungsfrist"
        (compare notice.legallyRelevantDate.day afterPresentation == .lt),
      fact claimSource "Die bezeichnete Anzeige betrifft den tatsächlichen Verlust der konkreten Urkunde" notice.identifiesTheReportedLoss,
      fact claimSource "Die Verlustanzeige wurde gegenüber dem Aussteller rechtlich wirksam" notice.wasEffectivelyReportedToIssuer]

inductive SpecialClaimTerms where
  | statutory (allCouponTermsConsidered : Evidence)
  | excludedByCoupon (paper : Key) (clause : String) (effectivelyExcludesThisSpecialClaim : Evidence)
  | unknown | disputed
  deriving Repr

def SpecialClaimTerms.excludes (terms : SpecialClaimTerms) (coupon : Coupon) : Guard :=
  match terms with
  | .statutory complete => fact excludedSource "Im konkreten Schein ist der §-804-Anspruch abweichend ausgeschlossen"
      (if complete == .no then .unknown else absentEvidence complete)
  | .excludedByCoupon key clause supported =>
    if key != coupon.paper.key || clause.isEmpty then gap excludedSource "Wirksamer Ausschluss im konkret betroffenen Schein"
    else fact excludedSource "Der bezeichnete Schein schließt den besonderen Anspruch des bisherigen Inhabers wirksam aus" supported
  | .unknown => gap excludedSource "Inhalt des geprüften Scheins zum Ausschluss des besonderen Anspruchs"
  | .disputed => fact excludedSource "Ein möglicher Ausschluss im betroffenen Schein ist streitig" .disputed

structure SpecialClaimKey where
  paper : Key
  formerHolder : String
  claim : String
  deriving BEq, Repr

structure SpecialClaimClock where
  key : SpecialClaimKey
  events : List Episode := []
  relevantHistoryIsComplete : Evidence := .unknown
  remainingCalendarQuestionsResolved : Evidence := .unknown
  noEffectiveRestartAtAssessment : Evidence := .unknown
  maxDays : Nat := 6000
  deriving Repr

def SpecialClaimClock.expiry (clock : SpecialClaimClock) (key : SpecialClaimKey) (startDate : Date) :
    Guard × Option Date :=
  if clock.key != key || key.claim.isEmpty || key.claim == key.paper.promise ||
      clock.events.any (fun episode => episode.start.subject != key.claim) then
    (gap limitSource "Verjährungsverlauf des besonderen Anspruchs aus § 804 gegenüber dem Aussteller",none)
  else
    let evidence := Guard.all [
      fact limitSource "Die Hemmungsgeschichte ist für diesen besonderen Anspruch vollständig geprüft"
        (if clock.relevantHistoryIsComplete == .no then .unknown else clock.relevantHistoryIsComplete),
      fact limitSource "Rechtlich maßgeblicher Fristbeginn und weitere Kalenderannahmen sind geklärt"
        (if clock.remainingCalendarQuestionsResolved == .no then .unknown else clock.remainingCalendarQuestionsResolved),
      fact limitSource "Ein wirksamer Neubeginn der Verjährung ist für die berechnete Ursprungsfrist ausgeschlossen"
        (if clock.noEffectiveRestartAtAssessment == .no then .unknown else clock.noEffectiveRestartAtAssessment)]
    match CalendarBase.create ⟨startDate,.dayStart⟩ (.years 4) with
    | none => (.all [evidence,gap limitSource "Kalendarisch bestimmte vierjährige Frist"],none)
    | some base =>
      if !evidence.established then (evidence,none)
      else if clock.events.isEmpty then (evidence,some base.afterLast)
      else
        let input : ClockInput := ⟨key.claim,startDate,base.afterLast,.yes,clock.maxDays⟩
        match computeClock input clock.events with
        | .closed _ effective => (evidence,some effective)
        | .openClock issue _ => (gap limitSource s!"Verjährungszeitpunkt offen: {reprStr issue}",none)

structure RecoveryReview where
  coupon : Coupon
  loss : Loss
  notice : LossNotice
  presentation : Review
  terms : SpecialClaimTerms
  limitation : SpecialClaimClock
  lossCalendar : Option CalendarEvent := none
  physicalPresentationBeforeDestructionIfSameDay : Evidence := .unknown
  deriving Repr

private def agreesOnKind : PaperKind → PaperKind → Bool
  | .interestCoupon,.interestCoupon | .annuityCoupon,.annuityCoupon | .profitShareCoupon,.profitShareCoupon => true
  | _,_ => false

def RecoveryReview.periodForCoupon (r : RecoveryReview) : Review := {r.presentation with
  terms.kind := r.coupon.kind
  terms.kindAppliesToTheExactPaper := r.coupon.classificationAppliesToThisPaper}

private def RecoveryReview.kindConsistent (r : RecoveryReview) : Guard :=
  let terms := r.presentation.terms
  let agree := agreesOnKind r.coupon.kind terms.kind
  let problem := fact claimSource "Die belegte Scheinart widerspricht der Einordnung in den Fristunterlagen" .disputed
  match terms.kind with
  | .disputed => problem
  | .unknown => .top
  | _ => match terms.kindAppliesToTheExactPaper with
    | .disputed => problem
    | .yes => if agree then .top else problem
    | .no => if agree then problem else .top
    | .unknown => .top

private def RecoveryReview.physicalRecordConsistent (r : RecoveryReview) : Guard :=
  match r.loss.kind,r.presentation.presentations.candidate with
  | .destroyed,some submitted =>
    match submitted.kind with
    | .judicial .. => .top
    | .toIssuer _ =>
      if !(submitted.qualifies r.coupon.paper r.presentation.asOf).established then .top else
      match r.lossCalendar with
      | none => gap timelyPathSource "Kalendertag der Vernichtung im Verhältnis zur belegten Vorlage des Originals"
      | some destruction =>
        let calendar := destruction.establishedFor r.loss.act r.presentation.ticksAtAssessment timelyPathSource
        let problem := fact timelyPathSource "Vernichtung und danach belegte Vorlage desselben Originals widersprechen sich" .disputed
        if !calendar.established then calendar else
        match compare destruction.day submitted.date with
        | .lt => problem
        | .eq =>
          if r.physicalPresentationBeforeDestructionIfSameDay == .no then problem
          else fact timelyPathSource "Bei demselben Kalendertag ist die Vorlage vor der Vernichtung belegt"
            r.physicalPresentationBeforeDestructionIfSameDay
        | .gt => calendar
  | _,_ => .top

def RecoveryReview.examines (r : RecoveryReview) : Guard := .all [
  r.coupon.issued r.presentation.ticksAtAssessment false claimSource,
  r.loss.verified r.coupon.paper r.coupon.circulation r.presentation.ticksAtAssessment claimSource,
  r.kindConsistent,r.physicalRecordConsistent,
  .check "Die Bewertungsakte bezeichnet die richtige frühere Inhaberperson und dieselbe Ausgabe des Scheins"
    (r.presentation.claimant == r.loss.priorHolder.holder &&
      r.presentation.circulation.act.name == r.coupon.circulation.act.name &&
      r.presentation.circulation.act.atTime == r.coupon.circulation.act.atTime)]

def RecoveryReview.barred (r : RecoveryReview) : Guard :=
  let (calendar,boundary) := r.periodForCoupon.presentationEnd r.coupon.paper
  .all [r.examines,calendar,match boundary with
    | some afterPresentation =>
      r.presentation.presentations.saved r.coupon.paper r.presentation.asOf afterPresentation
    | none => gap timelyPathSource "Rechtlich bestimmte Vorlegungsgrenze für die mit dem Anspruch konkurrierende Geltendmachung"]

def RecoveryReview.lateAssertionDoesNotBar (r : RecoveryReview) : Guard :=
  let (calendar,boundary) := r.periodForCoupon.presentationEnd r.coupon.paper
  .all [r.examines,calendar,match boundary,r.presentation.presentations.candidate with
    | some afterPresentation,some assertion => .all [
      assertion.qualifies r.coupon.paper r.presentation.asOf,
      .check "Die nachgewiesene Geltendmachung fand nach dem letzten Vorlegungstag statt"
        (compare assertion.date afterPresentation != .lt)]
    | _,_ => gap latePathSource "Zeitlich bestimmbare nachträgliche Geltendmachung desselben Scheinanspruchs"]

def RecoveryReview.entitledSince (r : RecoveryReview) : Guard × Option Date :=
  let (calendar,boundary) := r.periodForCoupon.presentationEnd r.coupon.paper
  let entitlement := Guard.all [r.examines,calendar,
    .deny (r.terms.excludes r.coupon),.deny r.barred,
    match boundary with
    | some afterPresentation => .all [
      r.notice.timely r.coupon r.loss r.presentation.ticksAtAssessment r.presentation.asOf afterPresentation r.lossCalendar,
      .check "Die Vorlegungsfrist ist für diesen Anspruch bereits abgelaufen"
        (compare r.presentation.asOf afterPresentation != .lt)]
    | none => gap claimSource "Wartezeit bis zum Ablauf der Vorlegungsfrist für genau diesen Schein"]
  (entitlement,if entitlement.established then boundary else none)

def RecoveryReview.limit (r : RecoveryReview) : Guard × Option Date :=
  let (claim,created) := r.entitledSince
  match created with
  | none => (claim,none)
  | some since =>
    let expected : SpecialClaimKey := ⟨r.coupon.paper.key,r.loss.priorHolder.holder,r.limitation.key.claim⟩
    let (calculated,boundary) := r.limitation.expiry expected since
    let reached := match boundary with
      | some date => .check "Die Verjährung aus dem besonderen Anspruch ist am Stichtag eingetreten"
          (compare r.presentation.asOf date != .lt)
      | none => gap limitSource "Festgestelltes Ende der vierjährigen Verjährungsfrist dieses Anspruchs"
    (.all [claim,calculated,reached],boundary)

end GermanLegalLean.BGB.MissingCouponClaims
