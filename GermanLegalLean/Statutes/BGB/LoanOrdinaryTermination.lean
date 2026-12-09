import GermanLegalLean.Statutes.BGB.LoanObligations

namespace GermanLegalLean.BGB.LoanOrdinaryTermination

open LoanObligations (Loan LoanRef Money TerminationNotice firstAfterPeriod)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)
open AvoidanceGrounds (Moment)

abbrev fixedTerminationSource := "bgb.489.1.1.ordinary-termination-of-fixed-rate-loan"
abbrev bindingEndSource := "bgb.489.1.1.1.binding-ends-before-repayment"
abbrev scheduledRateAdjustmentSource := "bgb.489.1.1.1.regular-rate-adjustment-restricts-effective-date"
abbrev tenYearSource := "bgb.489.1.1.2.ten-years-and-six-months"
abbrev replacedAnchorSource := "bgb.489.1.1.2.later-rate-or-repayment-agreement-resets-reference"
abbrev variableTerminationSource := "bgb.489.2.1.variable-rate-three-month-notice"
abbrev missingRepaymentSource := "bgb.489.3.1.termination-deemed-not-made-without-timely-repayment"
abbrev mandatorySource := "bgb.489.4.1.termination-right-may-not-be-excluded-or-burdened"
abbrev publicBorrowerSource := "bgb.489.4.2.exception-for-enumerated-public-borrowers"
abbrev annualPercentSource := "bgb.489.5.1.annual-rate-on-drawn-principal"
abbrev fixedThroughoutSource := "bgb.489.5.2.fixed-percentages-for-entire-term"
abbrev fixedIntervalsSource := "bgb.489.5.3.fixed-only-for-agreed-periods"

private def branch (id src subject outcome : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"loan-ordinary-termination-" ++ id, [src], subject, outcome, guard, if guard.established then t else none⟩

structure AnnualPercent where
  scaledPercentage : Int
  decimalPlaces : Nat
  deriving Repr

structure RateFact where
  reference : LoanRef
  id : String
  percentage : AnnualPercent
  isTheLegallyRelevantPeriodicPercentPerYearOnDrawnPrincipal : Evidence := .unknown
  deriving Repr

def RateFact.scope (r : RateFact) (l : Loan) (src : String) : Guard := .all [
  r.reference.scope l, .check "Vereinbarter periodischer Prozentsatz ist konkret bezeichnet" !r.id.isEmpty,
  .fact "Prozentsatz wird pro Jahr auf das in Anspruch genommene Darlehen angewandt"
    r.isTheLegallyRelevantPeriodicPercentPerYearOnDrawnPrincipal [src]]

def annualRateDefinitionRule (l : Loan) (r : RateFact) : Branch String :=
  branch "annual-percentage-on-the-amount-drawn-is-the-borrowing-rate" annualPercentSource l.subject
    "Der konkret bezeichnete jährliche Prozentsatz für das in Anspruch genommene Darlehen ist der gesetzliche Sollzinssatz im geprüften Sinne."
    (.all [l.scope annualPercentSource, r.scope l annualPercentSource])

structure FixedRatePeriod where
  rate : RateFact
  starts : Moment
  firstUnbound : Moment
  fixedPercentageExpresslyAgreed : Evidence := .unknown
  deriving Repr

def FixedRatePeriod.scope (r : FixedRatePeriod) (l : Loan) (src : String) : Guard := .all [
  r.rate.scope l src, .fact "Für diesen Zeitraum ist ein als feste Prozentzahl bestimmter Sollzinssatz vereinbart"
    r.fixedPercentageExpresslyAgreed [src],
  match r.starts.tick?, r.firstUnbound.tick? with
  | some beginning, some ending => .check "Beginn und erste ungebundene Zeitmarke des bezeichneten Zeitraums sind bestimmt"
      (l.concluded.occurrence.atTime ≤ beginning && beginning < ending)
  | _, _ => .fact "Rechtlich zugeordnete Anfangs- und Grenzzeit des Zinsbindungszeitraums" .unknown [src]]

def FixedRatePeriod.contains (r : FixedRatePeriod) (t : Tick) (src : String) : Guard :=
  match r.starts.tick?, r.firstUnbound.tick? with
  | some beginning, some ending => .check "Geprüfte Zeitmarke liegt innerhalb genau dieses Zinsbindungszeitraums"
      (beginning ≤ t && t < ending)
  | _, _ => .fact "Beginn und Ende der konkret bezeichneten Zinsbindung" .unknown [src]

inductive RateProfile where
  | fixedThroughout (periods : List FixedRatePeriod) (completeFixedCoverage : Evidence)
  | fixedOnlyForIntervals (periods : List FixedRatePeriod) (noOverallCommitment : Evidence)
  | variable (r : RateFact) (periodicRateVaries : Evidence)
  | unknown | disputed
  deriving Repr

def RateProfile.periods : RateProfile → List FixedRatePeriod
  | .fixedThroughout p _ | .fixedOnlyForIntervals p _ => p
  | _ => []

private def FixedRatePeriod.bounds (p : FixedRatePeriod) : Option (Tick × Tick) := do
  return (← p.starts.tick?, ← p.firstUnbound.tick?)

private def hasGapBetweenEstablishedPeriods (periods : List FixedRatePeriod) (l : Loan) : Bool :=
  let ranges := (periods.filter (fun period => (period.scope l fixedThroughoutSource).established)) |>.filterMap
    FixedRatePeriod.bounds
  ranges.any fun (_, right) =>
    -- Halb offene Bindung. Am rechten Rand besteht eine Lücke, wenn dort
    -- kein Intervall bindet und eine weitere belegte Bindung erst später eintritt.
    ranges.any (fun next => right < next.1) &&
      !(ranges.any (fun next => next.1 ≤ right && right < next.2))

def RateProfile.overall (p : RateProfile) (l : Loan) : Guard :=
  let src := fixedThroughoutSource
  match p with
  | .fixedThroughout periods complete => .all [
    .check "Mindestens ein vereinbarter fester Sollzinssatz ist bezeichnet" !periods.isEmpty,
    .fact "Fest vereinbarte Prozentzahlen sind rechtlich lückenlos für die gesamte Vertragslaufzeit bestimmt"
      (match complete with
        | .yes => if hasGapBetweenEstablishedPeriods periods l then .disputed else .yes
        | .no => .unknown | other => other) [src],
    .all (periods.map (·.scope l src))]
  | .fixedOnlyForIntervals _ noOverall | .variable _ noOverall =>
    .fact "Feste Sollzinssätze für die gesamte Vertragslaufzeit sind vereinbart"
      (if noOverall == .yes then .no else if noOverall == .disputed then .disputed else .unknown) [src]
  | .unknown => .fact "Für die gesamte Laufzeit gebundener Sollzinssatz" .unknown [src]
  | .disputed => .fact "Bindung des Sollzinssatzes für die gesamte Laufzeit ist streitig" .disputed [src]

def RateProfile.fixedAt (p : RateProfile) (l : Loan) (periodId : String) (t : Tick) : Guard :=
  let src := fixedIntervalsSource
  let selected := p.periods.filter (·.rate.id == periodId)
  let specific := match selected with
    | [period] => .all [period.scope l src, period.contains t src]
    | [] => .fact "Rechtlich zugeordnete Zinsbindung in diesem konkreten Zeitraum" .unknown [src]
    | _ => .fact "Mehrere widersprechende Zinsbindungsangaben zum identischen Zeitraum" .disputed [src]
  let horizon := Guard.check "Prüfzeitpunkt für diese Zinsbindung ist der Darlehensakte zugeordnet"
    (l.concluded.occurrence.atTime ≤ t && t ≤ l.asOf)
  .all [horizon, match p with
    | .fixedThroughout _ _ => .all [p.overall l, specific]
    | .fixedOnlyForIntervals _ noOverall => .all [
      .fact "Für diese zeitlich begrenzte Zinsbindung fehlt eine Sollzinsbindung der gesamten Laufzeit"
        noOverall [src], specific]
    | .variable r varies => .all [r.scope l src,
      .fact "Sollzins ist für diesen Zeitpunkt als fester Satz vereinbart"
        (if varies == .yes then .no else if varies == .disputed then .disputed else .unknown) [src]]
    | .unknown => .fact "Bindung des Sollzinssatzes ist ungeklärt" .unknown [src]
    | .disputed => .fact "Bindung des Sollzinssatzes ist streitig" .disputed [src]]

def RateProfile.isVariable (p : RateProfile) (l : Loan) : Guard :=
  let src := variableTerminationSource
  match p with
  | .variable r varies => .all [r.scope l src,
    .fact "Maßgeblicher jährlicher Sollzinssatz kann sich nach der konkreten Vereinbarung verändern" varies [src]]
  | .fixedThroughout _ _ =>
    let fixed := p.overall l
    if fixed.established then .deny fixed
    else .fact "Veränderlichkeit des Sollzinssatzes ergibt sich aus der vorgelegten Zinsvereinbarung noch nicht"
      .unknown [src]
  | .fixedOnlyForIntervals _ _ =>
    .fact "Konkrete variable Verzinsung zum für die Kündigung maßgeblichen Zeitpunkt ist gesondert zu prüfen" .unknown [src]
  | .unknown => .fact "Veränderlichkeit des Sollzinssatzes" .unknown [src]
  | .disputed => .fact "Veränderlichkeit des Sollzinssatzes ist streitig" .disputed [src]

def fixedThroughoutRule (l : Loan) (p : RateProfile) : Branch String :=
  branch "interest-rate-fixed-throughout-the-full-contract" fixedThroughoutSource l.subject
    "Der Sollzinssatz ist für die gesamte Vertragslaufzeit gebunden. Die vereinbarten Prozentsätze dürfen sich zwischen den bezeichneten Zeiträumen unterscheiden."
    (.all [l.scope fixedThroughoutSource, p.overall l])

def fixedOnlyForIntervalRule (l : Loan) (p : RateProfile) (part : String) (t : Tick) : Branch String :=
  branch "interest-rate-fixed-for-the-identified-period" fixedIntervalsSource (l.subject ++ ", " ++ part)
    "Für den geprüften Zeitraum gilt der Sollzinssatz als gebunden. Die Bindung erstreckt sich auf den konkret durch eine feste Prozentzahl bestimmten Zeitraum."
    (.all [l.scope fixedIntervalsSource, match p with
      | .fixedOnlyForIntervals _ _ => p.fixedAt l part t
      | .fixedThroughout _ _ => .bottom
      | .variable _ _ => .bottom
      | .unknown | .disputed => p.fixedAt l part t]) (some t)

inductive TerminationExtent where
  | all (wholeDeclarationLegallyDetermined : Evidence)
  | part (slice : String) (legallyIdentifiedAndAllowedInThisBranch : Evidence)
  | unknown | disputed
  deriving Repr

def TerminationExtent.scope (e : TerminationExtent) (src : String) : Guard :=
  match e with
  | .all legal => .fact "Erklärung betrifft das gesamte noch ausstehende konkret bezeichnete Darlehen" legal [src]
  | .part slice legal => .all [.check "Bezeichneter gekündigter Darlehensteil ist bestimmt" !slice.isEmpty,
    .fact "Kündigung dieses Darlehensteils ist für den geprüften Rechtsgrund und diese Erklärung rechtlich zugeordnet" legal [src]]
  | .unknown => .fact "Gesamtes Darlehen oder genau bestimmter Teil der Kündigung" .unknown [src]
  | .disputed => .fact "Erfasster Umfang der Kündigung ist streitig" .disputed [src]

structure BorrowerTermination where
  notice : TerminationNotice
  extent : TerminationExtent
  effectiveAt : Moment
  electedDateHasLegalEffectIfPermitted : Evidence := .unknown
  statutoryClockDetermined : Evidence := .unknown
  deriving Repr

def BorrowerTermination.scope (b : BorrowerTermination) (l : Loan) (src : String) : Guard := .all [
  l.scope src, b.notice.scope l src, b.extent.scope src,
  .check "Ordentliches Kündigungsrecht nach § 489 wird vom Darlehensnehmer ausgeübt" (b.notice.emitter == l.borrower),
  .fact "Erklärung ist nach rechtlicher Prüfung auf diesen Wirksamkeitstermin gerichtet"
    b.electedDateHasLegalEffectIfPermitted [src],
  .fact "Für diesen Fall ist die Berechnung als gesetzliche Ereignisfrist rechtlich zugeordnet"
    b.statutoryClockDetermined [src]]

def BorrowerTermination.noticePeriod (b : BorrowerTermination) (months : Nat) (src : String) : Guard :=
  match firstAfterPeriod b.notice.received.calendar (.months months), b.effectiveAt.tick? with
  | some earliest, some _ => .check s!"Kündigungstermin wahrt die gesetzliche Mindestkündigungsfrist ({earliest.display})"
      (earliest.noLaterThan b.effectiveAt)
  | _, _ => .fact "Konkrete Mindestfrist ab Kündigungszugang" .unknown [src]

inductive RegularRateAdjustment where
  | none (noSuchScheduleApplies : Evidence)
  | atMostOneYear (thisScheduleApplies : Evidence)
  | unknown | disputed
  deriving Repr

structure EndOfBinding where
  periodId : String
  lapsedBinding : FixedRatePeriod
  rateAssessedAt : Tick
  plannedRepayment : Moment
  repaymentDateLegallyDetermined : Evidence := .unknown
  legalBindingActuallyEndsAtThisBoundary : Evidence := .unknown
  noNewRateAgreementAtRelevantTime : Evidence := .unknown
  periodicAdjustment : RegularRateAdjustment
  deriving Repr

def EndOfBinding.window (x : EndOfBinding) (l : Loan) (profile : RateProfile) (b : BorrowerTermination)
    (src : String) : Guard := .all [b.scope l src, x.lapsedBinding.scope l src,
  profile.fixedAt l x.periodId x.rateAssessedAt,
  .check "Die bezeichnete Zinsbindung ist in beiden Akten dieselbe"
    (x.lapsedBinding.rate.id == x.periodId &&
      (profile.periods.filter (·.rate.id == x.periodId)).any (fun p =>
        p.starts.tick? == x.lapsedBinding.starts.tick? && p.firstUnbound.tick? == x.lapsedBinding.firstUnbound.tick?)),
  .check "Der für diese Bindung bezeichnete Prüfzeitpunkt liegt spätestens beim Kündigungszugang"
    (x.rateAssessedAt ≤ b.notice.received.occurrence.atTime),
  .fact "Rückzahlungszeit ist für gerade den gekündigten Umfang rechtlich bestimmt"
    x.repaymentDateLegallyDetermined [src],
  .fact "Die rechtlich wirksame Sollzinsbindung endet an genau dieser Grenze für den gekündigten Umfang"
    x.legalBindingActuallyEndsAtThisBoundary [src],
  .fact "Eine neue Vereinbarung über den Sollzinssatz fehlt nach vollständiger Prüfung für diese Kündigung"
    x.noNewRateAgreementAtRelevantTime [src],
  (match x.lapsedBinding.firstUnbound.tick?, x.plannedRepayment.tick?, b.effectiveAt.tick? with
  | some endAt, some due, some ends =>
    .all [.check "Sollzinsbindung endet vor der rechtlich bestimmten Rückzahlung" (endAt < due),
      .check "Kündigungstermin ist frühestens der Ablauf des Tages mit Ende der Sollzinsbindung"
        (endAt ≤ ends)]
  | _, _, _ => .fact "Rechtlich festgelegte Zeitmarken von Ende der Bindung, Rückzahlung und Kündigung" .unknown [src]),
  b.noticePeriod 1 src]

def EndOfBinding.adjustmentGuard (x : EndOfBinding) (b : BorrowerTermination) : Guard :=
  let src := scheduledRateAdjustmentSource
  match x.periodicAdjustment with
  | .none e => .fact "Keine rechtlich einschlägige regelmäßige Sollzinsanpassung bis zu einem Jahr" e [src]
  | .atMostOneYear e => .all [
    .fact "Rechtlich bestimmte Anpassungen des Sollzinssatzes in Zeiträumen bis zu einem Jahr" e [src],
    .check "Die Kündigung ist auf genau den Ablauf des maßgeblichen Bindungstags gerichtet"
      (x.lapsedBinding.firstUnbound.tick? == b.effectiveAt.tick?)]
  | .unknown => .fact "Maßgebliche besondere Vereinbarung regelmäßiger Sollzinsanpassungen" .unknown [src]
  | .disputed => .fact "Regelmäßige Sollzinsanpassungen bis zu einem Jahr sind streitig" .disputed [src]

def endOfFixedRateTerminationRule (l : Loan) (profile : RateProfile) (b : BorrowerTermination) (x : EndOfBinding) : Branch String :=
  branch "borrower-may-terminate-when-binding-ends-before-repayment" bindingEndSource l.subject
    "Der Darlehensnehmer wahrt für die konkret bezeichnete Kündigung bei auslaufender Sollzinsbindung die Monatsfrist und den maßgeblichen Termin."
    (.all [x.window l profile b bindingEndSource, x.adjustmentGuard b]) b.effectiveAt.tick?

def regularAdjustmentCutoffRule (l : Loan) (profile : RateProfile) (b : BorrowerTermination) (x : EndOfBinding) : Branch String :=
  let src := scheduledRateAdjustmentSource
  branch "regular-adjustment-permits-only-the-day-of-binding-end" src l.subject
    "Bei der konkret vereinbarten regelmäßigen Sollzinsanpassung ist der Termin auf den Ablauf des Tages mit Ende der Bindung beschränkt. Genau dieser Termin ist bei der Kündigung eingehalten."
    (.all [x.window l profile b src, match x.periodicAdjustment with
      | .atMostOneYear _ => x.adjustmentGuard b
      | .none _ => .bottom
      | _ => x.adjustmentGuard b]) b.effectiveAt.tick?

structure FullReceipt where
  reference : LoanRef
  occurred : DatedOccurrence
  allLegallyRelevantFundsAvailable : Evidence := .unknown
  deriving Repr

def FullReceipt.scope (r : FullReceipt) (l : Loan) (src : String) : Guard := .all [
  r.reference.scope l, .check "Vollständiger Empfang liegt frühestens beim Vertragsabschluss"
    (l.concluded.occurrence.atTime ≤ r.occurred.occurrence.atTime),
  r.occurred.scope l.asOf "Vollständiger Empfang des konkreten Darlehens" src,
  .fact "Das bei dieser Berechnung maßgebliche Darlehen wurde vollständig empfangen"
    r.allLegallyRelevantFundsAvailable [src]]

structure Reagreement where
  reference : LoanRef
  id : String
  concluded : DatedOccurrence
  redefinesLoanRepaymentTime : Evidence := .unknown
  redefinesBorrowingRate : Evidence := .unknown
  isLatestRelevantAgreement : Evidence := .unknown
  deriving Repr

def Reagreement.scope (a : Reagreement) (l : Loan) (f : FullReceipt) (b : BorrowerTermination) : Guard :=
  let src := replacedAnchorSource
  .all [a.reference.scope l, .check "Neue Vereinbarung ist bezeichnet und folgt auf vollständigen Darlehensempfang"
    (!a.id.isEmpty && f.occurred.occurrence.atTime < a.concluded.occurrence.atTime),
    a.concluded.scope b.notice.received.occurrence.atTime
      "Abschluss der vor dieser Kündigung maßgeblichen neuen Darlehensvereinbarung" src,
    .any [.fact "Neue Vereinbarung bestimmt die Zeit der Rückzahlung neu" a.redefinesLoanRepaymentTime [src],
      .fact "Neue Vereinbarung bestimmt den Sollzinssatz neu" a.redefinesBorrowingRate [src]],
    .fact "Rechtlich jüngste für diese Kündigung maßgebliche Vereinbarung ist vollständig geprüft"
      a.isLatestRelevantAgreement [src]]

inductive AnchorHistory where
  | receiptStillControls (allQualifyingReagreementsExcluded : Evidence)
  | replaced (agreement : Reagreement)
  | unknown | disputed
  deriving Repr

def AnchorHistory.anchor (h : AnchorHistory) (f : FullReceipt) : Option Moment :=
  match h with
  | .receiptStillControls _ => some f.occurred.calendar
  | .replaced a => some a.concluded.calendar
  | _ => none

def AnchorHistory.scope (h : AnchorHistory) (l : Loan) (f : FullReceipt) (b : BorrowerTermination) : Guard := .all [
  f.scope l tenYearSource,
  match h with
  | .receiptStillControls e => .fact "Nach vollständigem Darlehensempfang ist für diese Kündigung keine ersetzende Vereinbarung festgestellt"
      (if e == .no then .unknown else e) [replacedAnchorSource]
  | .replaced a => a.scope l f b
  | .unknown => .fact "Mögliche neue Vereinbarung über Sollzinssatz oder Rückzahlungszeit nach Empfang" .unknown [replacedAnchorSource]
  | .disputed => .fact "Nachträgliche relevante Darlehensvereinbarungen sind streitig" .disputed [replacedAnchorSource]]

structure TenYearTermination where
  profile : RateProfile
  bindingPeriodId : String
  assessedFixedAt : Tick
  borrower : BorrowerTermination
  receipt : FullReceipt
  history : AnchorHistory
  actualNoticeTimingLegallyAdmissible : Evidence := .unknown
  deriving Repr

def TenYearTermination.eligibilityDate (e : TenYearTermination) : Option Moment := do
  let start ← e.history.anchor e.receipt
  firstAfterPeriod start (.years 10)

def TenYearTermination.scope (e : TenYearTermination) (l : Loan) : Guard :=
  let src := tenYearSource
  .all [e.borrower.scope l src, e.profile.fixedAt l e.bindingPeriodId e.assessedFixedAt, e.history.scope l e.receipt e.borrower,
    .check "Bindungsprüfung bezieht sich auf den rechtlich zugeordneten Zeitpunkt des Kündigungszugangs"
      (e.assessedFixedAt == e.borrower.notice.received.occurrence.atTime),
    .fact "Die Kündigung ist zeitlich nach der rechtlichen Einordnung für diesen Zehnjahrestatbestand zulässig erklärt"
      e.actualNoticeTimingLegallyAdmissible [src],
    e.borrower.noticePeriod 6 src,
    (match e.eligibilityDate with
      | some eligibility =>
        .check s!"Die Kündigung geht nach Ablauf der ab dem maßgeblichen Ereignis laufenden zehn Jahre zu ({eligibility.display})"
          (eligibility.noLaterThan e.borrower.notice.received.calendar)
      | none => .fact "Erste rechtlich maßgebliche Zeitmarke nach zehn Jahren" .unknown [src])]

def tenYearTerminationRule (l : Loan) (e : TenYearTermination) : Branch String :=
  branch "ordinary-fixed-rate-termination-after-ten-years-with-six-months-notice" tenYearSource l.subject
    "Die genau bezeichnete Kündigung wahrt die Zehnjahresgrenze ab rechtlich maßgeblichem Empfang oder neuer Vereinbarung und die gesetzliche Kündigungsfrist von sechs Monaten."
    (e.scope l) e.borrower.effectiveAt.tick?

def newAgreementResetsTenYearAnchorRule (l : Loan) (e : TenYearTermination) : Branch String :=
  let src := replacedAnchorSource
  branch "new-rate-or-repayment-agreement-defines-ten-year-reference" src l.subject
    "Die nach vollständigem Darlehensempfang konkret bewiesene neue Vereinbarung ersetzt für diese Zehnjahresprüfung den ursprünglichen Empfangszeitpunkt."
    (.all [e.borrower.scope l src, e.profile.fixedAt l e.bindingPeriodId e.assessedFixedAt, e.receipt.scope l src,
      match e.history with
      | .replaced a => a.scope l e.receipt e.borrower
      | .receiptStillControls _ => .bottom
      | _ => e.history.scope l e.receipt e.borrower])
    ((e.history.anchor e.receipt).bind Moment.tick?)

def variableLoanTerminationRule (l : Loan) (p : RateProfile) (b : BorrowerTermination) : Branch String :=
  let src := variableTerminationSource
  branch "variable-rate-termination-with-three-months-notice" src l.subject
    "Der Darlehensnehmer kann das konkret veränderlich verzinste Darlehen jederzeit unter Einhaltung der Dreimonatsfrist kündigen. Der bezeichnete Termin wahrt diese Frist."
    (.all [b.scope l src, p.isVariable l, b.noticePeriod 3 src]) b.effectiveAt.tick?

inductive OrdinaryRoute where
  | fixedBindingEnd (profile : RateProfile) (borrower : BorrowerTermination) (ending : EndOfBinding)
  | fixedTenYears (terms : TenYearTermination)
  | variable (profile : RateProfile) (borrower : BorrowerTermination)
  deriving Repr

def OrdinaryRoute.borrower : OrdinaryRoute → BorrowerTermination
  | .fixedBindingEnd _ b _ | .variable _ b => b
  | .fixedTenYears e => e.borrower

def OrdinaryRoute.initialRule (r : OrdinaryRoute) (l : Loan) : Branch String :=
  match r with
  | .fixedBindingEnd p b e => endOfFixedRateTerminationRule l p b e
  | .fixedTenYears e => tenYearTerminationRule l e
  | .variable p b => variableLoanTerminationRule l p b

def ordinaryFixedTerminationRule (l : Loan) (r : OrdinaryRoute) : Branch String :=
  branch "borrower-may-exercise-the-fixed-rate-termination-right-for-the-defined-extent" fixedTerminationSource l.subject
    "Der Darlehensnehmer kann das konkret gebunden verzinste Darlehen in dem geprüften ganzen oder teilweisen Umfang ordentlich kündigen. Die Wirkung der späteren Rückzahlung wird nach Absatz 3 gesondert beurteilt."
    (match r with | .variable _ _ => .bottom | _ => (r.initialRule l).guard) r.borrower.effectiveAt.tick?

structure PaymentPart where
  reference : LoanRef
  termination : String
  id : String
  received : DatedOccurrence
  value : Money
  legallyPaysTheTerminatedPortion : Evidence := .unknown
  deriving Repr

structure RepaymentCalendar where
  place : Option String := none
  placeEstablishedForThisPayment : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

structure RepaymentReview where
  reference : LoanRef
  termination : String
  legallyRequiredAmount : Money
  amountDeterminedForTerminatedPortion : Evidence := .unknown
  payments : List PaymentPart := []
  knownThrough : Tick
  paymentRecordsComplete : Evidence := .unknown
  calendar : RepaymentCalendar := {}
  deriving Repr

def RepaymentReview.scope (r : RepaymentReview) (l : Loan) (b : BorrowerTermination) : Guard := .all [
  r.reference.scope l,
  .check "Rückzahlungsprüfung gehört zur konkret bezeichneten ordentlichen Kündigung und zum geschuldeten Betrag"
    (r.termination == b.notice.id && r.legallyRequiredAmount.specified),
  .check "Bestätigte Kenntnis über die Rückzahlung reicht höchstens bis zum Bewertungszeitpunkt" (r.knownThrough ≤ l.asOf),
  .fact "Der für den konkret gekündigten Umfang geschuldete Rückzahlungsbetrag ist rechtlich bestimmt"
    r.amountDeterminedForTerminatedPortion [missingRepaymentSource]]

def PaymentPart.credited (p : PaymentPart) (l : Loan) (b : BorrowerTermination) (r : RepaymentReview)
    (lower upper : Tick) : Guard :=
  let src := missingRepaymentSource
  .all [p.reference.scope l,
    .check "Konkrete Zahlung gehört zu dieser Kündigung, Einheit und zweifelsfreien Buchung"
      (p.termination == b.notice.id && !p.id.isEmpty && p.value.specified &&
        r.legallyRequiredAmount.unit == p.value.unit),
    .check "Rückzahlung ist innerhalb der zwei Wochen nach Wirksamwerden erfolgt"
      (lower ≤ p.received.occurrence.atTime && p.received.occurrence.atTime < upper),
    p.received.scope l.asOf "Wirksame Rückzahlung an den zugeordneten Darlehensgeber" src,
    .fact "Zahlung ist auf den aus dieser Kündigung im geprüften Umfang geschuldeten Betrag anzurechnen"
      p.legallyPaysTheTerminatedPortion [src]]

def RepaymentReview.supportedPayments (r : RepaymentReview) (l : Loan) (b : BorrowerTermination)
    (lower upper : Tick) : List PaymentPart :=
  r.payments.filter (fun p => (r.payments.filter (·.id == p.id)).length == 1 &&
    (p.credited l b r lower upper).established)

def RepaymentReview.amountPaidWithinPeriod (r : RepaymentReview) (l : Loan) (b : BorrowerTermination)
    (lower upper : Tick) : Guard :=
  let src := missingRepaymentSource
  let payments := r.supportedPayments l b lower upper
  let sumPaid := (payments.map (·.value.quantity)).sum
  if r.legallyRequiredAmount.quantity ≤ sumPaid then
    .all [.check s!"Der rechnerisch mindestens erforderliche Betrag ist in dieser konkreten Frist belegt ({sumPaid} {r.legallyRequiredAmount.unit})" true,
      .all (payments.map (·.credited l b r lower upper))]
  else
    let duplicateOrDisputed := (r.payments.map (·.id)).eraseDups.length != r.payments.length ||
      r.payments.any (fun p => (p.credited l b r lower upper).gaps.any (·.evidence == .disputed))
    .fact "Vollständige fristgerechte Rückzahlung des geschuldeten Betrags"
      (if duplicateOrDisputed || r.paymentRecordsComplete == .disputed then .disputed
       else if r.paymentRecordsComplete == .yes && upper ≤ r.knownThrough &&
         r.payments.all (fun p => let g := p.credited l b r lower upper; g.established || g.established false) then .no
       else .unknown) [src]

def RepaymentCalendar.evaluate (c : RepaymentCalendar) (b : BorrowerTermination) : Deadlines.Result :=
  let place := c.place.filter (!·.isEmpty)
  let purpose : Deadlines.Purpose := match c.placeEstablishedForThisPayment with
    | .yes => .performance place
    | .disputed => .disputed
    | _ => .performance none
  Deadlines.evaluate .statute (.period b.effectiveAt.day .event (.weeks 2) purpose) c.holidays

def RepaymentReview.repaymentWindow (r : RepaymentReview) (b : BorrowerTermination) : Option (Tick × Tick) := do
  let lower ← b.effectiveAt.tick?
  let day ← (r.calendar.evaluate b).firstAfter?
  let upper ← Moment.tick? ⟨day, 0⟩
  return (lower, upper)

def RepaymentCalendar.deadlineGuard (c : RepaymentCalendar) (b : BorrowerTermination) : Guard :=
  let sources := [missingRepaymentSource, Deadlines.workingSource]
  match c.evaluate b with
  | .calendar result => match result.adjusted.final with
    | .ok last => .fact (s!"Letzter Tag der Rückzahlungsfrist am Leistungsort {c.place.getD ""}: " ++
        Deadlines.dateText last) .yes sources
    | .error issue => match issue with
      | .holidayUnknown place day =>
        .fact s!"Feiertagslage am Leistungsort {place} am {Deadlines.dateText day}" .unknown sources
      | .holidayDisputed place day =>
        .fact s!"Feiertagslage am Leistungsort {place} am {Deadlines.dateText day}" .disputed sources
      | .missingPlace => .fact "Rechtlich einschlägiger Leistungsort der Rückzahlung" .unknown sources
      | .purposeDisputed => .fact "Rechtlich einschlägiger Leistungsort der Rückzahlung" .disputed sources
      | .horizonReached _ => .fact "Werktag innerhalb des Suchhorizonts des Fristenmoduls" .unknown sources
      | .purposeUnknown => .fact "Rechtlich einschlägiger Zweck der Zweiwochenfrist" .unknown sources
  | _ => .fact "Kalendarische Zuordnung der gesetzlichen Zweiwochenfrist" .unknown sources

private def RepaymentReview.paymentByUnadjustedEnd (r : RepaymentReview) (l : Loan)
    (b : BorrowerTermination) : Guard :=
  match b.effectiveAt.tick?, (firstAfterPeriod b.effectiveAt (.weeks 2)).bind Moment.tick? with
  | some lower, some upper => r.amountPaidWithinPeriod l b lower upper
  | _, _ => .fact "Unverschobene Grundgrenze der Zweiwochenfrist" .unknown [missingRepaymentSource]

def RepaymentReview.paidByDeadline (r : RepaymentReview) (l : Loan) (b : BorrowerTermination) : Guard :=
  let paidEarly := r.paymentByUnadjustedEnd l b
  if paidEarly.established then paidEarly
  else .all [r.calendar.deadlineGuard b, match r.repaymentWindow b with
    | some (lower, upper) => r.amountPaidWithinPeriod l b lower upper
    | none => .fact "Zweiwochenfrist nach Wirksamwerden der Kündigung" .unknown [missingRepaymentSource]]

def repaymentAfterOrdinaryTerminationRule (l : Loan) (route : OrdinaryRoute) (r : RepaymentReview) : Branch String :=
  let src := missingRepaymentSource
  branch "owed-amount-returned-within-two-weeks" src l.subject
    "Der nach der konkret geprüften Kündigung geschuldete Rückzahlungsbetrag ist innerhalb der maßgeblichen Zweiwochenfrist vollständig geleistet."
    (.all [(route.initialRule l).guard, r.scope l route.borrower, r.paidByDeadline l route.borrower])

def ordinaryTerminationDeemedNotMadeRule (l : Loan) (route : OrdinaryRoute) (r : RepaymentReview) : Branch String :=
  let src := missingRepaymentSource
  branch "ordinary-termination-deemed-not-made-after-verified-nonpayment" src l.subject
    "Die konkret bezeichnete Kündigung gilt als nicht erfolgt, weil der Darlehensnehmer den geschuldeten Betrag nach nachgewiesenem Fristablauf nicht vollständig innerhalb von zwei Wochen zurückgezahlt hat."
    (.all [(route.initialRule l).guard, r.scope l route.borrower, .deny (r.paidByDeadline l route.borrower)])
    ((r.repaymentWindow route.borrower).map Prod.snd)

inductive PublicStatus where
  | federation | federalSpecialFund | federalState | municipality | associationOfMunicipalities
  | europeanCommunities | foreignTerritorialAuthority | other | unknown | disputed
  deriving Repr

structure BorrowerInstitution where
  reference : LoanRef
  status : PublicStatus
  legallyIdentifiedForThisBorrowing : Evidence := .unknown
  deriving Repr

def BorrowerInstitution.scope (institution : BorrowerInstitution) (l : Loan) : Guard := .all [
  institution.reference.scope l,
  .fact "Der konkrete Darlehensnehmer ist in der bezeichneten Stellung für dieses Darlehen rechtlich bestimmt"
    institution.legallyIdentifiedForThisBorrowing [publicBorrowerSource]]

def BorrowerInstitution.publicExemption (institution : BorrowerInstitution) : Guard :=
  let src := publicBorrowerSource
  .fact "Darlehensnehmer ist einer der in § 489 Abs. 4 Satz 2 bezeichneten Rechtsträger"
      (match institution.status with
      | .federation | .federalSpecialFund | .federalState | .municipality | .associationOfMunicipalities |
          .europeanCommunities | .foreignTerritorialAuthority => .yes
      | .other => .no | .unknown => .unknown | .disputed => .disputed) [src]

structure Restriction where
  reference : LoanRef
  id : String
  restrictsOrPrecludes489OrdinaryTermination : Evidence := .unknown
  deriving Repr

def mandatoryOrdinaryTerminationRule (l : Loan) (i : BorrowerInstitution) (restriction : Restriction) : Branch String :=
  branch "ordinary-termination-cannot-be-excluded-or-burdened-by-this-clause" mandatorySource (l.subject ++ ", " ++ restriction.id)
    "Die konkret bezeichnete Abrede kann nach § 489 Abs. 4 das gesetzliche ordentliche Kündigungsrecht des Darlehensnehmers weder ausschließen noch erschweren."
    (.all [l.scope mandatorySource, restriction.reference.scope l, i.scope l,
      .check "Vertragliche Einschränkung ist konkret bezeichnet" !restriction.id.isEmpty,
      .fact "Diese Abrede schließt das Recht nach Absatz 1 oder 2 aus oder erschwert es"
        restriction.restrictsOrPrecludes489OrdinaryTermination [mandatorySource],
      .deny i.publicExemption])

def publicBorrowerExceptionRule (l : Loan) (i : BorrowerInstitution) : Branch String :=
  branch "mandatory-rule-has-enumerated-public-borrower-exception" publicBorrowerSource l.subject
    "Bei diesem Darlehen an den konkret bezeichneten gesetzlichen Rechtsträger gilt die Unabdingbarkeitsanordnung aus § 489 Abs. 4 Satz 1 nicht. Die Wirksamkeit einer bestimmten Klausel ist gesondert zu prüfen."
    (.all [l.scope publicBorrowerSource, i.scope l, i.publicExemption])

private def dated (label : String) (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let time : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩
  ⟨⟨label, time.tick?.getD 0, .yes⟩, time, .yes⟩

private def concluded := dated "Darlehensabschluss" 2016 1 5
private def evaluation := dated "Bewertung" 2031 12 31
private def loan : Loan := ⟨"Gelddarlehen O", "G", "N", concluded, evaluation.occurrence.atTime,
  some ⟨200000, "Cent"⟩, .yes, .yes, .yes⟩
private def ref := LoanRef.from loan
private def earlyRate : RateFact := ⟨ref, "Fester Satz I", ⟨275, 2⟩, .yes⟩
private def laterRate : RateFact := ⟨ref, "Fester Satz II", ⟨320, 2⟩, .yes⟩
private def variableRate : RateFact := ⟨ref, "Veränderlicher Sollzinssatz V", ⟨380, 2⟩, .yes⟩
private def periodEnd := dated "Erste Zeitmarke nach Ende der Sollzinsbindung" 2029 7 1
private def firstPeriod : FixedRatePeriod := ⟨earlyRate, concluded.calendar, periodEnd.calendar, .yes⟩
private def secondPeriod : FixedRatePeriod := ⟨laterRate, periodEnd.calendar,
  (dated "Erste Zeitmarke nach der letzten Zinsbindung" 2035 1 1).calendar, .yes⟩
private def shortFixedPeriod := { firstPeriod with starts := (dated "Beginn eines Jahresintervalls" 2028 7 1).calendar }
private def fixedProfile : RateProfile := .fixedThroughout [firstPeriod, secondPeriod] .yes
private def gappedProfile : RateProfile :=
  .fixedThroughout [firstPeriod, { secondPeriod with starts := (dated "Beginn erst im August" 2029 8 1).calendar }] .yes
private def limitedProfile : RateProfile := .fixedOnlyForIntervals [firstPeriod] .yes
private def variableProfile : RateProfile := .variable variableRate .yes
private def notice (id : String) (arrived beforeEffect : DatedOccurrence) (whole : TerminationExtent := .all .yes) : BorrowerTermination :=
  ⟨⟨ref, id, loan.borrower, loan.lender, arrived, .yes⟩, whole, beforeEffect.calendar, .yes, .yes⟩

private def shortNotice := notice "Ordentliche Teilkündigung K1" (dated "Zugang Monatsfrist" 2029 5 30) periodEnd
  (.part "Rechtlich bestimmter Darlehensteil A" .yes)
private def arrangement : EndOfBinding :=
  ⟨earlyRate.id, firstPeriod, shortNotice.notice.received.occurrence.atTime,
    (dated "Vertraglich angegebene spätere Rückzahlung" 2030 10 1).calendar, .yes, .yes, .yes, .none .yes⟩
private def periodic : EndOfBinding := { arrangement with
  lapsedBinding := shortFixedPeriod
  periodicAdjustment := .atMostOneYear .yes }
private def periodicProfile : RateProfile := .fixedOnlyForIntervals [shortFixedPeriod] .yes
private def laterNotice := { shortNotice with effectiveAt := (dated "Später bezeichneter Wirksamkeitstermin" 2029 7 8).calendar }
private def wholeReceipt : FullReceipt := ⟨ref, dated "Vollständiger Empfang" 2016 3 1, .yes⟩
private def eligible := dated "Zehnjahresfrist vor Zugang abgelaufen" 2026 3 2
private def endAfterTen := dated "Sechs Monate nach Zugang sind abgelaufen" 2026 9 3
private def afterTenNotice := notice "Kündigung nach Zehnjahresfrist K2" eligible endAfterTen
private def tenYears : TenYearTermination := ⟨fixedProfile, earlyRate.id, eligible.occurrence.atTime,
  afterTenNotice, wholeReceipt, .receiptStillControls .yes, .yes⟩
private def previousDay := dated "Zugang am letzten Tag der Zehnjahresfrist" 2026 3 1
private def tooSoon : TenYearTermination := { tenYears with
  assessedFixedAt := previousDay.occurrence.atTime
  borrower := { afterTenNotice with notice := { afterTenNotice.notice with received := previousDay } } }
private def replaces : Reagreement :=
  ⟨ref, "Neuer Rückzahlungstermin R", dated "Neue Vereinbarung über die Rückzahlung geschlossen" 2020 1 10, .yes, .no, .yes⟩
private def afterReagreement := { tenYears with history := .replaced replaces }
private def rateReset : TenYearTermination := { afterReagreement with
  history := .replaced { replaces with redefinesLoanRepaymentTime := .no, redefinesBorrowingRate := .yes } }
private def unrelatedReset : TenYearTermination := { afterReagreement with
  history := .replaced { replaces with redefinesLoanRepaymentTime := .no, redefinesBorrowingRate := .no } }
private def renewedNotice := notice "Kündigung nach erneuter Zehnjahresfrist K3"
  (dated "Zugang nach zehn Jahren seit Neubestimmung" 2030 2 1) (dated "Wirksamkeit nach Kündigungsfrist" 2030 8 2)
private def renewedTenYears : TenYearTermination := { afterReagreement with
  bindingPeriodId := laterRate.id
  assessedFixedAt := renewedNotice.notice.received.occurrence.atTime
  borrower := renewedNotice }
private def variableNotice := notice "Ordentliche Kündigung K4"
  (dated "Kündigung bei variablem Sollzins zugegangen" 2027 2 10) (dated "Dreimonatige Kündigungsfrist abgelaufen" 2027 5 11)
private def variableRoute := OrdinaryRoute.variable variableProfile variableNotice
private def pay (id : String) (date : DatedOccurrence) (quantity : Nat) : PaymentPart :=
  ⟨ref, variableNotice.notice.id, id, date, ⟨quantity, "Cent"⟩, .yes⟩
private def firstPayment := pay "Überweisung A" (dated "Wirksame erste Rückzahlung" 2027 5 20) 7000
private def finalPayment := pay "Überweisung B" (dated "Letzter Tag der Zweiwochenfrist" 2027 5 25) 3000
private def latePayment := { finalPayment with received := dated "Rückzahlung einen Tag nach Fristgrenze" 2027 5 26 }
private def repaymentPlace := "Leistungsort der Rückzahlung"
private def fullReview : RepaymentReview := ⟨ref, variableNotice.notice.id, ⟨10000, "Cent"⟩, .yes,
  [firstPayment, finalPayment], loan.asOf, .yes,
  ⟨some repaymentPlace, .yes, [⟨finalPayment.received.calendar.day, repaymentPlace, .no⟩]⟩⟩
private def incompletePayment := { fullReview with payments := [firstPayment] }
private def weekendNotice := notice "Ordentliche Kündigung W" (dated "Zugang im Februar" 2030 2 10)
  (dated "Wirksamwerden der Kündigung" 2030 5 11)
private def weekendRoute := OrdinaryRoute.variable variableProfile weekendNotice
private def workdayMonday := dated "Erster Werktag am Leistungsort" 2030 5 27
private def weekendReview : RepaymentReview := { fullReview with
  termination := weekendNotice.notice.id
  payments := [{ finalPayment with
    termination := weekendNotice.notice.id
    received := workdayMonday
    value := ⟨10000, "Cent"⟩ }]
  calendar := ⟨some repaymentPlace, .yes, [⟨workdayMonday.calendar.day, repaymentPlace, .no⟩]⟩ }
private def uncertainWeekendReview : RepaymentReview := { weekendReview with
  calendar := { weekendReview.calendar with holidays := [] } }
private def borrower : BorrowerInstitution := ⟨ref, .other, .yes⟩
private def municipality := { borrower with status := .municipality }
private def waiver : Restriction := ⟨ref, "Erschwerende Klausel E", .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 8192 in
theorem agreedAnnualPercentagesAndEndOfAFixedPeriodAreDistinct :
    (annualRateDefinitionRule loan earlyRate).supported = true ∧
    (fixedThroughoutRule loan fixedProfile).supported = true ∧
    (fixedThroughoutRule loan limitedProfile).guard.established false = true ∧
    (fixedOnlyForIntervalRule loan limitedProfile earlyRate.id shortNotice.notice.received.occurrence.atTime).supported = true ∧
    (fixedOnlyForIntervalRule loan limitedProfile earlyRate.id periodEnd.occurrence.atTime).guard.established false = true ∧
    (ordinaryFixedTerminationRule loan (.fixedBindingEnd limitedProfile shortNotice arrangement)).supported = true ∧
    (endOfFixedRateTerminationRule loan limitedProfile shortNotice arrangement).eventAt = some periodEnd.occurrence.atTime ∧
    (endOfFixedRateTerminationRule loan limitedProfile shortNotice { arrangement with
      legalBindingActuallyEndsAtThisBoundary := .no }).guard.established false = true ∧
    (endOfFixedRateTerminationRule loan limitedProfile shortNotice { arrangement with
      noNewRateAgreementAtRelevantTime := .no }).guard.established false = true ∧
    (endOfFixedRateTerminationRule loan limitedProfile laterNotice arrangement).supported = true ∧
    (regularAdjustmentCutoffRule loan periodicProfile shortNotice periodic).supported = true ∧
    (endOfFixedRateTerminationRule loan periodicProfile laterNotice periodic).guard.established false = true := by decide

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem claimedFullRateCoverageIsDisputedIfItsEstablishedPeriodsHaveAGap :
    isOpen (fixedThroughoutRule loan gappedProfile) = true ∧
    (fixedThroughoutRule loan gappedProfile).guard.gaps.any (·.evidence == .disputed) = true ∧
    isOpen (fixedThroughoutRule loan (.fixedThroughout gappedProfile.periods .no)) = true ∧
    ((fixedThroughoutRule loan (.fixedThroughout gappedProfile.periods .no)).guard.gaps.any
      (·.evidence == .disputed)) = false ∧
    (fixedThroughoutRule loan (.fixedThroughout [secondPeriod, firstPeriod] .yes)).supported = true := by decide

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 8192 in
theorem tenYearClockUsesFullReceiptOrTheLaterLimitedAgreement :
    (tenYears.eligibilityDate.bind Moment.tick?) = some eligible.occurrence.atTime ∧
    (tenYearTerminationRule loan tenYears).eventAt = some endAfterTen.occurrence.atTime ∧
    (tenYearTerminationRule loan tooSoon).guard.established false = true ∧
    (tenYearTerminationRule loan { tenYears with receipt := { wholeReceipt with allLegallyRelevantFundsAvailable := .no } }).guard.established false = true ∧
    isOpen (tenYearTerminationRule loan { tenYears with history := .unknown }) = true ∧
    (newAgreementResetsTenYearAnchorRule loan afterReagreement).eventAt = some replaces.concluded.occurrence.atTime ∧
    (tenYearTerminationRule loan afterReagreement).guard.established false = true ∧
    (tenYearTerminationRule loan renewedTenYears).eventAt = renewedNotice.effectiveAt.tick? ∧
    (newAgreementResetsTenYearAnchorRule loan rateReset).supported = true ∧
    (newAgreementResetsTenYearAnchorRule loan unrelatedReset).guard.established false = true := by decide

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem variableLoanPeriodAndLaterPaymentHaveDistinctLegalEffect :
    (variableLoanTerminationRule loan variableProfile variableNotice).eventAt = variableNotice.effectiveAt.tick? ∧
    (variableLoanTerminationRule loan fixedProfile variableNotice).guard.established false = true ∧
    isOpen (variableLoanTerminationRule loan (.fixedThroughout [firstPeriod] .no) variableNotice) = true ∧
    (repaymentAfterOrdinaryTerminationRule loan variableRoute fullReview).supported = true ∧
    (ordinaryTerminationDeemedNotMadeRule loan variableRoute fullReview).guard.established false = true ∧
    (ordinaryTerminationDeemedNotMadeRule loan variableRoute incompletePayment).supported = true ∧
    (ordinaryTerminationDeemedNotMadeRule loan variableRoute { fullReview with payments := [firstPayment, latePayment] }).supported = true ∧
    isOpen (ordinaryTerminationDeemedNotMadeRule loan variableRoute { incompletePayment with paymentRecordsComplete := .unknown }) = true ∧
    isOpen (ordinaryTerminationDeemedNotMadeRule loan variableRoute { fullReview with payments := [firstPayment, firstPayment] }) = true ∧
    (ordinaryTerminationDeemedNotMadeRule loan variableRoute { fullReview with termination := "Andere Kündigung" }).guard.established false = true := by decide

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 8192 in
theorem repaymentDeadlineUsesTheWorkdayAtThePlaceOfPerformance :
    (weekendReview.repaymentWindow weekendNotice).map Prod.snd =
      (dated "Tag nach der verschobenen Grenze" 2030 5 28).calendar.tick? ∧
    (repaymentAfterOrdinaryTerminationRule loan weekendRoute weekendReview).supported = true ∧
    (ordinaryTerminationDeemedNotMadeRule loan weekendRoute weekendReview).guard.established false = true ∧
    isOpen (repaymentAfterOrdinaryTerminationRule loan weekendRoute uncertainWeekendReview) = true ∧
    isOpen (ordinaryTerminationDeemedNotMadeRule loan weekendRoute uncertainWeekendReview) = true ∧
    (repaymentAfterOrdinaryTerminationRule loan variableRoute { fullReview with calendar := {} }).supported = true := by decide

set_option maxHeartbeats 3200000 in
theorem mandatoryProtectionIsScopedToTheLoanAndTheEnumeratedBorrower :
    (mandatoryOrdinaryTerminationRule loan borrower waiver).supported = true ∧
    (mandatoryOrdinaryTerminationRule loan municipality waiver).guard.established false = true ∧
    (publicBorrowerExceptionRule loan municipality).supported = true ∧
    (publicBorrowerExceptionRule loan borrower).guard.established false = true ∧
    ([.federation, .federalSpecialFund, .federalState, .municipality, .associationOfMunicipalities,
      .europeanCommunities, .foreignTerritorialAuthority].all
      (fun status => (publicBorrowerExceptionRule loan { borrower with status := status }).supported)) = true ∧
    isOpen (mandatoryOrdinaryTerminationRule loan { borrower with status := .unknown } waiver) = true ∧
    (mandatoryOrdinaryTerminationRule loan { borrower with reference := { ref with loan := "Fremdes Darlehen" } }
      waiver).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"DK-" ++ id, description, findings, some loan.asOf, [], issues⟩

def package : Package := {
  id := "loan-ordinary-termination"
  title := "Ordentliches Kündigungsrecht des Darlehensnehmers (§ 489 BGB)"
  cases := [
    demo "JAEHRLICHER-SOLLZINS-AUF-DEN-IN-ANSPRUCH-GENOMMENEN-BETRAG" "Der genau bezeichnete Prozentsatz wird pro Jahr auf den in Anspruch genommenen Darlehensbetrag angewendet."
      [annualRateDefinitionRule loan earlyRate],
    demo "FESTE-SAETZE-FUER-DIE-GESAMTE-LAUFZEIT" "Zwei als feste Prozentzahlen ausgedrückte Sätze decken in aufeinanderfolgenden Zeiträumen nach rechtlicher Prüfung die gesamte Vertragslaufzeit ab."
      [fixedThroughoutRule loan fixedProfile],
    demo "VOLLSTAENDIGE-ZINSBINDUNG-WIDERSPRUECHLICH" "Zwei belegte Bindungszeiträume mit einer Lücke stehen der Feststellung einer lückenlosen Liste entgegen."
      [fixedThroughoutRule loan gappedProfile],
    demo "FESTER-SATZ-NUR-EIN-ZEITRAUM" "Die feste Prozentzahl deckt nur den konkret bezeichneten Zeitraum ab. Für die gesamte Vertragslaufzeit gibt es keine Bindung."
      [fixedOnlyForIntervalRule loan limitedProfile earlyRate.id shortNotice.notice.received.occurrence.atTime,
        fixedThroughoutRule loan limitedProfile],
    demo "TEILKUENDIGUNG-AM-ENDE-DER-BINDUNG" "Die Sollzinsbindung endet für den genau bezeichneten Darlehensteil vor dem Rückzahlungstermin. Es gibt keine neue Sollzinsvereinbarung, und die wirksame Teilkündigung hält die Monatsfrist ein."
      [ordinaryFixedTerminationRule loan (.fixedBindingEnd limitedProfile shortNotice arrangement),
        endOfFixedRateTerminationRule loan limitedProfile shortNotice arrangement],
    demo "WECHSEL-DES-PROZENTSATZES-ABER-BINDUNG-LAEUFT-WEITER" "Die Höhe des vertraglich gebundenen Sollzinses verändert sich. Die rechtlich maßgebliche Bindung endet am überprüften Datum ausdrücklich nicht."
      [endOfFixedRateTerminationRule loan limitedProfile shortNotice { arrangement with
        legalBindingActuallyEndsAtThisBoundary := .no }],
    demo "NEUE-SOLLZINSVEREINBARUNG-SPERRT-ENDPFAD" "Vor der geprüften Kündigung haben die Parteien eine neue Sollzinsvereinbarung getroffen."
      [endOfFixedRateTerminationRule loan limitedProfile shortNotice { arrangement with noNewRateAgreementAtRelevantTime := .no }],
    demo "REGELMAESSIGE-ANPASSUNG-NUR-TAG-DES-BINDUNGSENDES" "Eine konkrete regelmäßige Anpassung im Jahresabstand ist vereinbart. Der Darlehensnehmer kündigt fristgerecht genau zum Ablauf des Tags, an dem die Bindung endet."
      [regularAdjustmentCutoffRule loan periodicProfile shortNotice periodic,
        endOfFixedRateTerminationRule loan periodicProfile shortNotice periodic],
    demo "REGELMAESSIGE-ANPASSUNG-SPAETERER-TERMIN-GESPERRT" "Bei der einschlägigen jährlichen Anpassung liegt der bezeichnete Kündigungstermin erst nach dem Ablauf des Tags der Zinsbindung."
      [regularAdjustmentCutoffRule loan periodicProfile laterNotice periodic],
    demo "ZEHN-JAHRE-UND-SECHS-MONATE" "Nach vollständigem Darlehensempfang sind zehn Jahre vergangen. Eine ersetzende Vereinbarung ist ausgeschlossen, die zugegangene Kündigung hält die Sechsmonatsfrist ein."
      [tenYearTerminationRule loan tenYears, ordinaryFixedTerminationRule loan (.fixedTenYears tenYears)],
    demo "ZEHNJAHRESFRIST-NOCH-NICHT-ABGELAUFEN" "Die Kündigung ist am letzten Tag der Zehnjahresfrist und vor dem ersten zulässigen Zugangszeitpunkt erfolgt."
      [tenYearTerminationRule loan tooSoon],
    demo "TEILBETRAG-REICHT-NICHT-ALS-VOLLEMPFANG" "Zum angegebenen früheren Zeitpunkt ist nur ein Teilbetrag empfangen worden."
      [tenYearTerminationRule loan { tenYears with receipt := { wholeReceipt with allLegallyRelevantFundsAvailable := .no } }],
    demo "NEUE-RUECKZAHLUNGSZEIT-ERSETZT-ZEITANKER" "Nach vollständigem Darlehensempfang vereinbaren die Parteien eine neue Rückzahlungszeit. Die ursprünglich frühere Kündigungsmarke trägt die konkret zugeordnete Kündigung deshalb noch nicht."
      [newAgreementResetsTenYearAnchorRule loan afterReagreement, tenYearTerminationRule loan afterReagreement],
    demo "NEUER-SOLLZINS-ERSETZT-ZEITANKER" "Die Parteien vereinbaren nach dem vollständigen Darlehensempfang einen neuen Sollzinssatz. Maßgeblich für die neue Zehnjahresprüfung ist der Abschluss dieser Vereinbarung."
      [newAgreementResetsTenYearAnchorRule loan rateReset, tenYearTerminationRule loan rateReset],
    demo "KUENDIGUNG-NACH-NEUER-ZEHNJAHRESFRIST" "Die Kündigung geht erst nach zehn Jahren ab der konkret maßgeblichen späteren Vereinbarung zu. Die sechsmonatige Kündigungsfrist ist gewahrt."
      [newAgreementResetsTenYearAnchorRule loan renewedTenYears, tenYearTerminationRule loan renewedTenYears],
    demo "NEUE-VEREINBARUNG-OFFEN" "Ob nach dem vollständigen Darlehensempfang eine neue rechtlich maßgebliche Rückzahlungs- oder Zinsvereinbarung geschlossen wurde, bleibt offen."
      [tenYearTerminationRule loan { tenYears with history := .unknown }],
    demo "VERAENDERLICHER-SOLLZINS-DREI-MONATE" "Das konkrete Darlehen hat einen veränderlichen Sollzinssatz. Die Kündigung des Darlehensnehmers wahrt die Dreimonatsfrist."
      [variableLoanTerminationRule loan variableProfile variableNotice],
    demo "VOLLSTAENDIGE-RUECKZAHLUNG-AUS-ZWEI-BUCHUNGEN" "Zwei bestimmt zugeordnete Zahlungen decken den aus der geprüften Kündigung geschuldeten Betrag vollständig. Die letzte Buchung fällt auf den letzten Tag der Zweiwochenfrist."
      [repaymentAfterOrdinaryTerminationRule loan variableRoute fullReview,
        ordinaryTerminationDeemedNotMadeRule loan variableRoute fullReview],
    demo "NUR-TEILZAHLUNG-BIS-ZWEIWOCHENFRIST" "Bis zum sicher festgestellten Fristablauf ist nur ein Teil des geschuldeten Rückzahlungsbetrags bezahlt."
      [repaymentAfterOrdinaryTerminationRule loan variableRoute incompletePayment,
        ordinaryTerminationDeemedNotMadeRule loan variableRoute incompletePayment],
    demo "RESTZAHLUNG-ERST-NACH-ZWEIWOCHENFRIST" "Die restliche Zahlung ist erfolgt, aber ausdrücklich erst nach der maßgeblichen Zweiwochenfrist."
      [ordinaryTerminationDeemedNotMadeRule loan variableRoute { fullReview with payments := [firstPayment, latePayment] }],
    demo "WEITERE-ZAHLUNGEN-OFFEN" "Ein Rückzahlungsteil ist belegt. Ob weitere fristgerechte Zahlungen vorliegen, lässt sich aus dieser Akte nicht feststellen."
      [ordinaryTerminationDeemedNotMadeRule loan variableRoute { incompletePayment with paymentRecordsComplete := .unknown }],
    demo "SAMSTAGSVERSCHIEBUNG-AM-LEISTUNGSORT" "Die berechnete Zweiwochenfrist endet zunächst am Sonnabend. Der als Werktag belegte Montag am Leistungsort ist der letzte zulässige Tag, an dem tatsächlich vollständig gezahlt wird."
      [repaymentAfterOrdinaryTerminationRule loan weekendRoute weekendReview,
        ordinaryTerminationDeemedNotMadeRule loan weekendRoute weekendReview],
    demo "WERKTAG-AM-LEISTUNGSORT-OFFEN" "Die ursprünglich am Sonnabend endende Frist benötigt die Feiertagslage am Leistungsort. Die komplette Zahlung am Montag ist belegt."
      [repaymentAfterOrdinaryTerminationRule loan weekendRoute uncertainWeekendReview,
        ordinaryTerminationDeemedNotMadeRule loan weekendRoute uncertainWeekendReview],
    demo "KUENDIGUNGSRECHT-DARF-NICHT-ERSCHWERT-WERDEN" "Der private Darlehensnehmer unterliegt einer genau bezeichneten Klausel, die nachweislich sein gesetzliches ordentliches Kündigungsrecht erschwert."
      [mandatoryOrdinaryTerminationRule loan borrower waiver, publicBorrowerExceptionRule loan borrower],
    demo "GESETZLICHE-AUSNAHME-FUER-GEMEINDE" "Genau der bezeichnete Darlehensnehmer ist in rechtlich geprüfter Stellung eine Gemeinde."
      [publicBorrowerExceptionRule loan municipality, mandatoryOrdinaryTerminationRule loan municipality waiver],
    demo "RECHTSTRAEGERSCHAFT-OFFEN" "Ob der vertragsbezogene Darlehensnehmer einer der gesetzlich aufgezählten Rechtsträger ist, ist ungeklärt."
      [publicBorrowerExceptionRule loan { borrower with status := .unknown },
        mandatoryOrdinaryTerminationRule loan { borrower with status := .unknown } waiver]]
}

end GermanLegalLean.BGB.LoanOrdinaryTermination
