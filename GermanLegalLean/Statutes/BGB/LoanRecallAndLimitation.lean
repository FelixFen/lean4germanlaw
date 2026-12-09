import GermanLegalLean.Statutes.BGB.LoanForUse
import GermanLegalLean.Statutes.BGB.LeaseRecoveryLimitation

namespace GermanLegalLean.BGB.LoanRecallAndLimitation

open AvoidanceGrounds (Moment Observation)
open LoanForUse (LoanRef Review ThirdUse Use PermissionReview)
open LeaseRecoveryLimitation (OriginalClock CalendarTreatment)

abbrev fixedSource := "bgb.604.1.1.return-after-fixed-loan-time"
abbrev completedSource := "bgb.604.2.1.return-after-using-the-thing-for-the-purpose"
abbrev opportunitySource := "bgb.604.2.2.recall-after-sufficient-opportunity-for-use"
abbrev unspecifiedSource := "bgb.604.3.1.recall-at-any-time-without-determined-duration"
abbrev thirdSource := "bgb.604.4.1.recall-from-third-party-after-end"
abbrev recallClockSource := "bgb.604.5.1.return-limitation-starts-at-the-end-of-the-loan"
abbrev needSource := "bgb.605.1.1.terminate-for-unexpected-lenders-need"
abbrev useSource := "bgb.605.1.2.terminate-for-use-outside-the-agreement"
abbrev unauthorizedSource := "bgb.605.1.2.terminate-for-unauthorized-transfer-of-use"
abbrev dangerSource := "bgb.605.1.2.terminate-for-significant-risk-through-neglected-care"
abbrev deathSource := "bgb.605.1.3.terminate-after-borrowers-death"
abbrev damageLimitationSource := "bgb.606.1.lenders-claims-for-changes-or-deterioration"
abbrev expenseLimitationSource := "bgb.606.1.borrowers-expense-claims"
abbrev removalLimitationSource := "bgb.606.1.borrowers-claims-for-permission-to-remove"
abbrev physicalClockSource := "bgb.606.2.corresponding-recovery-of-possession-clock"
abbrev acceleratedSource := "bgb.606.2.corresponding-limitation-of-the-return-claim"
abbrev endClockSource := "bgb.606.2.corresponding-termination-clock-for-borrower"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := premise source label .unknown
private def earlier (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def time (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def notBefore (a b : Observation) (source label : String) : Guard :=
  match a, b with
  | .occurred first, .occurred later => .check label (first.noLaterThan later)
  | .disputed, _ | _, .disputed => premise source label .disputed
  | .absent, _ | _, .absent => premise source label .no
  | _, _ => gap source label

private def record (id text : String) (r : Review) (refs : List String) (condition : Guard)
    (event : Option Tick := none) : Branch String :=
  ⟨"loan-return-" ++ id,refs,r.ref.subject,text,condition,if condition.established then event else none⟩

structure ReturnSubject where
  ref : LoanRef
  transferred : Observation
  actualDeliveryToThisBorrower : Evidence := .unknown
  remainsToBeReturned : Evidence := .unknown
  deriving Repr

def ReturnSubject.delivered (s : ReturnSubject) (r : Review) (source : String) : Guard :=
  r.inCase s.ref source (.all [s.transferred.seen r.asOf "Die Sache wurde dem zugeordneten Entleiher tatsächlich übergeben" [source],
    notBefore r.concluded s.transferred source "Die Übergabe erfolgte beim oder nach Abschluss dieses Leihvertrags",
    premise source "Die konkrete geliehene Sache ist an den Entleiher übergeben worden" s.actualDeliveryToThisBorrower])

def ReturnSubject.outstanding (s : ReturnSubject) (r : Review) (source : String) : Guard := .all [s.delivered r source,
  premise source "Die konkret geprüfte geliehene Sache steht noch zur Rückgabe aus" s.remainsToBeReturned]

inductive Duration where
  | fixed (endsAt : Moment) (clearlyAgreedCutoff : Evidence)
  | purpose (id : String) (noDeterminedTime : Evidence) (durationFromThisPurpose : Evidence)
  | unspecified (neitherDeterminedNorImplied : Evidence)
  | unknown | disputed
  deriving Repr

structure PurposeUse where
  ref : LoanRef
  purpose : String
  completed : Observation := .unknown
  useWasTheActualCompletionOfThisPurpose : Evidence := .unknown
  adequateOpportunityReached : Observation := .unknown
  reasonablyCouldHaveCompletedThisUseInThatTime : Evidence := .unknown
  deriving Repr

structure ReturnCase where
  review : Review
  object : ReturnSubject
  duration : Duration := .unknown
  use : Option PurposeUse := none
  deriving Repr

def ReturnCase.fixed (c : ReturnCase) : Guard := .all [c.object.outstanding c.review fixedSource,
  match c.duration with
  | .fixed endTime decided => .all [
      premise fixedSource "Ausschließliche Grenzzeit des rechtlich bestimmten Leihzeitraums ist festgestellt" decided,
      match c.review.concluded.when? with
      | some start => .check "Die bestimmte Leihzeit ist rechtlich bereits abgelaufen"
          (earlier start endTime && endTime.noLaterThan c.review.asOf)
      | none => gap fixedSource "Beginn und Ablauf des bestimmten Leihzeitraums sind zeitlich eingeordnet"]
  | .purpose .. | .unspecified .yes => .bottom
  | .disputed => premise fixedSource "Bestimmte Dauer der Leihe ist streitig" .disputed
  | _ => gap fixedSource "Bestimmte Leihdauer und ihr Ablauf"]

def ReturnCase.purposeInScope (c : ReturnCase) (src : String) (consider : PurposeUse → Guard) : Guard :=
  match c.duration, c.use with
  | .purpose kind noTerm assigned, some use =>
    if use.ref != c.review.ref || use.purpose != kind || kind.isEmpty then
      gap src "Gebrauch oder ausreichende Nutzungszeit für den konkret festgestellten Leihzweck"
    else .all [c.object.outstanding c.review src,
      premise src "Für die Leihe ist keine Zeit bestimmt" noTerm,
      premise src "Die Dauer der Leihe ergibt sich aus dem bestimmten Zweck" assigned, consider use]
  | .fixed _ .yes, _ | .unspecified .yes, _ => .bottom
  | .disputed, _ => premise src "Die Dauer aus dem Leihzweck ist streitig" .disputed
  | _, _ => gap src "Rechtlich einschlägiger Leihzweck und zugeordnete Feststellung zum Gebrauch"

def ReturnCase.afterDelivery (c : ReturnCase) (use : Observation) (src : String) : Guard :=
  match c.object.transferred, use with
  | .occurred delivered, .occurred action =>
    if sameMoment delivered action then gap src "Reihenfolge der Übergabe und des zweckbezogenen Ereignisses bei gleicher Zeitmarke"
    else .check "Das zweckbezogene Ereignis liegt nach Übergabe der Leihsache" (earlier delivered action)
  | .disputed, _ | _, .disputed => premise src "Reihenfolge von Übergabe und zweckbezogenem Ereignis" .disputed
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap src "Übergabe und zweckbezogenes Ereignis sind zeitlich eingeordnet"

def ReturnCase.afterPurposeUse (c : ReturnCase) : Guard := c.purposeInScope completedSource fun use => .all [
  use.completed.seen c.review.asOf "Der Entleiher hat den sich aus dem Zweck ergebenden Gebrauch gemacht" [completedSource],
  c.afterDelivery use.completed completedSource,
  premise completedSource "Die festgestellte Nutzung erschöpft den für diese Leihe vereinbarten Zweck"
    use.useWasTheActualCompletionOfThisPurpose]

def ReturnCase.recallBeforeCompletedUse (c : ReturnCase) : Guard := c.purposeInScope opportunitySource fun use => .all [
  .deny (use.completed.seen c.review.asOf "Der zweckbezogene Gebrauch ist bereits beendet" [opportunitySource]),
  use.adequateOpportunityReached.seen c.review.asOf "Die hinreichende Nutzungszeit ist verstrichen" [opportunitySource],
  c.afterDelivery use.adequateOpportunityReached opportunitySource,
  premise opportunitySource "Der Entleiher hätte den Gebrauch in dieser konkret bemessenen Zeit machen können"
    use.reasonablyCouldHaveCompletedThisUseInThatTime]

def ReturnCase.withoutDuration (c : ReturnCase) : Guard := .all [c.object.outstanding c.review unspecifiedSource,
  match c.duration with
  | .unspecified noDuration => premise unspecifiedSource "Dauer ist weder bestimmt noch ergibt sie sich aus dem Zweck" noDuration
  | .fixed _ .yes | .purpose _ _ .yes => .bottom
  | .disputed => premise unspecifiedSource "Dauer und Bedeutung des vereinbarten Zwecks sind streitig" .disputed
  | _ => gap unspecifiedSource "Dauer ist weder bestimmt noch dem Zweck zu entnehmen"]

structure Ending where
  key : LoanRef
  ended : Observation
  endedLegallyForThisLoan : Evidence := .unknown
  deriving Repr

def Ending.qualified (e : Ending) (r : Review) (source : String) : Guard :=
  r.inCase e.key source (.all [e.ended.seen r.asOf "Das konkrete Leihverhältnis ist beendet" [source],
    premise source "Die Leihe ist aus dem eingeordneten rechtlichen Grund tatsächlich beendet" e.endedLegallyForThisLoan,
    match r.concluded.when?,e.ended.when? with
    | some start,some endTime => .check "Beendigung liegt nach dem festgestellten Vertragsschluss" (earlier start endTime)
    | _,_ => gap source "Beendigung und das zuvor begründete Leihverhältnis sind zeitlich zugeordnet"])

def ReturnCase.mayRecallFromThird (c : ReturnCase) (e : Ending) (a : ThirdUse)
    (thirdStillHoldsThisThing : Evidence) : Guard := .all [c.object.outstanding c.review thirdSource,
  e.qualified c.review thirdSource,a.actualTransfer c.review,
  (match a.transferred.when?, e.ended.when? with
  | some transfer, some endTime =>
    if sameMoment transfer endTime then gap thirdSource "Reihenfolge der Überlassung vor dem rechtlichen Ende"
    else .check "Gebrauchsüberlassung an den Dritten erfolgte vor Ende der Leihe" (earlier transfer endTime)
  | _, _ => gap thirdSource "Überlassung an den Dritten und Ende der Leihe sind zeitlich zugeordnet"),
  premise thirdSource "Derselbe Dritte hat die konkret überlassene Sache noch inne" thirdStillHoldsThisThing]

def ReturnCase.returnLimitationStart (c : ReturnCase) (e : Ending)
    (claimOfLenderToReturnThisThing : Evidence) : Guard := .all [
  e.qualified c.review recallClockSource,c.object.delivered c.review recallClockSource,
  premise recallClockSource "Es besteht ein Anspruch dieses Verleihers auf Rückgabe dieser Leihsache" claimOfLenderToReturnThisThing]

structure TerminationReview where
  loan : Review
  continuesAtAssessment : Evidence := .unknown
  deriving Repr

def TerminationReview.scope (r : TerminationReview) (source : String) : Guard := .all [r.loan.scope source,
  premise source "Der bezeichnete Leihvertrag besteht zum geprüften Zeitpunkt" r.continuesAtAssessment]

structure LenderNeed where
  loan : LoanRef
  unexpectedlyNeedsTheThing : Evidence := .unknown
  reason : String
  circumstance : Observation
  legallyUnforeseen : Evidence := .unknown
  causedPreciselyThisNeed : Evidence := .unknown
  deriving Repr

def LenderNeed.permitsTermination (n : LenderNeed) (r : TerminationReview) : Guard :=
  if n.loan != r.loan.ref || n.reason.isEmpty then gap needSource "Bedarf aus demselben Leihvertrag und zugeordnetem Umstand"
  else .all [r.scope needSource, n.circumstance.seen r.loan.asOf "Der konkret bezeichnete Umstand ist eingetreten" [needSource],
    premise needSource "Der Verleiher benötigt die konkret verliehene Sache" n.unexpectedlyNeedsTheThing,
    premise needSource "Der für diesen Bedarf maßgebliche Umstand war rechtlich nicht vorhergesehen" n.legallyUnforeseen,
    premise needSource "Gerade dieser Umstand verursacht den festgestellten Bedarf des Verleihers" n.causedPreciselyThisNeed]

structure Danger where
  ref : LoanRef
  neglectedBy : String
  observed : Observation
  legallyOwedCareForThisLoan : Evidence := .unknown
  actualNeglectOfThisDuty : Evidence := .unknown
  significantlyEndangersThisObject : Evidence := .unknown
  dangerCausedByThisNeglect : Evidence := .unknown
  deriving Repr

def Danger.permitsTermination (d : Danger) (r : TerminationReview) : Guard :=
  if d.ref != r.loan.ref || d.neglectedBy != r.loan.ref.borrower then
    gap dangerSource "Vernachlässigung des zugeordneten Entleihers und Gefahr für genau diese Leihsache"
  else .all [r.scope dangerSource,
    d.observed.seen r.loan.asOf "Vorgang und konkrete Gefährdung sind beobachtet" [dangerSource],
    premise dangerSource "Diese Sorgfalt oblag dem Entleiher im geprüften Leihverhältnis" d.legallyOwedCareForThisLoan,
    premise dangerSource "Die gebotene Sorgfalt wurde tatsächlich vernachlässigt" d.actualNeglectOfThisDuty,
    premise dangerSource "Die konkrete Sache wurde erheblich gefährdet" d.significantlyEndangersThisObject,
    premise dangerSource "Gefährdung folgt gerade aus der festgestellten Vernachlässigung" d.dangerCausedByThisNeglect]

structure BorrowerDeath where
  ref : LoanRef
  deceased : String
  death : Observation
  deriving Repr

def BorrowerDeath.permitsTermination (d : BorrowerDeath) (r : TerminationReview) : Guard :=
  if d.ref != r.loan.ref || d.deceased != r.loan.ref.borrower then gap deathSource "Tod des Entleihers der konkret bezeichneten Sache"
  else .all [r.scope deathSource, d.death.seen r.loan.asOf "Tatsächlicher Tod genau dieses Entleihers" [deathSource],
    notBefore r.loan.concluded d.death deathSource "Der Entleiher starb beim oder nach Abschluss des konkreten Leihvertrags"]

def improperUse (u : Use) (r : TerminationReview) : Guard := .all [r.scope useSource,u.violatesScope r.loan]

def unauthorizedTransfer (a : ThirdUse) (p : PermissionReview) (r : TerminationReview) : Guard :=
  .all [r.scope unauthorizedSource,a.unauthorized r.loan p]

inductive LimitationKind where
  | lenderDamages | borrowerExpenses | borrowerRemoval
  deriving Repr, BEq

def LimitationKind.source : LimitationKind → String
  | .lenderDamages => damageLimitationSource
  | .borrowerExpenses => expenseLimitationSource
  | .borrowerRemoval => removalLimitationSource

structure LimitedClaim where
  loan : LoanRef
  id : String
  claimant : String
  kind : LimitationKind
  applicableClaimForThisObject : Evidence := .unknown
  deriving Repr

def LimitedClaim.qualified (c : LimitedClaim) (r : Review) : Guard :=
  let expected := match c.kind with | .lenderDamages => r.ref.lender | _ => r.ref.borrower
  if c.claimant != expected || c.id.isEmpty then gap c.kind.source "Bezeichneter Anspruch und seine berechtigte Person sind zugeordnet"
  else r.inCase c.loan c.kind.source
    (premise c.kind.source "Der konkret bezeichnete Anspruch ist als Anspruch dieser Kategorie zur Leihsache rechtlich bestimmt"
      c.applicableClaimForThisObject)

structure Recovery where
  loan : LoanRef
  id : String
  recovered : Observation
  actuallyRegainedPossession : Evidence := .unknown
  byLenderOrLegallyAuthorizedRecipient : Evidence := .unknown
  firstLegallyRelevantRecovery : Evidence := .unknown
  deriving Repr

def Recovery.anchor (p : Recovery) (r : Review) : Guard :=
  if p.loan != r.ref || p.id.isEmpty then gap physicalClockSource "Rückerhalt der konkreten Leihsache"
  else .all [p.recovered.seen r.asOf "Tatsächlicher rechtlich zugeordneter Rückerhalt der Leihsache" [physicalClockSource],
    notBefore r.concluded p.recovered physicalClockSource "Rückerhalt aus dieser Leihe erfolgte beim oder nach ihrem Abschluss",
    premise physicalClockSource "Die tatsächliche Sachherrschaft über genau diese Leihsache wurde zurückerlangt" p.actuallyRegainedPossession,
    premise physicalClockSource "Die zugeordnete empfangende Person ist der Verleiher oder sein befugter Empfänger"
      p.byLenderOrLegallyAuthorizedRecipient,
    premise physicalClockSource "Es ist der erste rechtlich maßgebliche Rückerhalt dieser Sache" p.firstLegallyRelevantRecovery]

structure EndClock where
  ending : Ending
  id : String
  clockDay : Deadlines.Date
  startBasis : Deadlines.StartBasis
  dayLegallyClassifiedForThisEnding : Evidence := .unknown
  deriving Repr

def EndClock.statutoryClock (a : EndClock) (r : Review) : Option OriginalClock :=
  let valid : Guard := .all [a.ending.qualified r endClockSource,
    .check "Anker des festgestellten Endes ist bezeichnet" !a.id.isEmpty,
    premise endClockSource "Bezugsdatum und Ereignis- oder Tagesbeginn sind für die bestimmte Beendigung rechtlich eingeordnet"
      a.dayLegallyClassifiedForThisEnding,
    match a.ending.ended.when? with
    | some event => .check "Datum und Art des Kalenderankers passen zum tatsächlichen Zeitpunkt der Beendigung"
        (match a.startBasis with
         | .event => a.clockDay == event.day || (event.second.val == 0 && a.clockDay.addDays 1 == event.day)
         | .duringDay => event.second.val > 0 && a.clockDay == event.day
         | .dayStart => event.second.val == 0 && a.clockDay == event.day
         | .unknown | .disputed => false)
    | none => gap endClockSource "Tatsächliches Ende und kalendarischer Bezugszeitpunkt sind zeitlich zugeordnet"]
  if valid.established then some ⟨a.id,a.clockDay,a.startBasis⟩ else none

inductive LimitationAdjustment where
  | ordinary (completeNoOtherAdjustment : Evidence)
  | assessed (ordinaryFirstLate : Tick) (adjustedFirstLate : Tick) (basis : String)
      (legallyDeterminedForThisClaim : Evidence)
  | unknown | disputed
  deriving Repr

structure LimitationReview where
  loan : LoanRef
  claim : String
  anchorId : String
  calendar : CalendarTreatment
  adjustment : LimitationAdjustment := .unknown
  deriving Repr

def LimitationReview.boundary (f : LimitationReview) (r : Review) (c : LimitedClaim)
    (clock : OriginalClock) : Option Tick := do
  if f.loan != r.ref || f.claim != c.id || f.anchorId != clock.id ||
      !(f.calendar.confirmed c.kind.source).established then none else do
    let ordinary ← clock.firstLate f.calendar
    match f.adjustment with
    | .ordinary .yes => some ordinary
    | .assessed baseline extra basis .yes =>
      if baseline == ordinary && !basis.isEmpty then some extra else none
    | _ => none

structure ReturnClaimLimitation where
  loan : LoanRef
  relatedDamageClaim : String
  returnClaim : String
  assessedAt : Moment
  thatRightOfReturnIsTimeBarred : Evidence := .unknown
  deriving Repr

def ReturnClaimLimitation.applies (l : ReturnClaimLimitation) (r : Review) (c : LimitedClaim) : Guard :=
  if l.loan != r.ref || l.relatedDamageClaim != c.id || l.returnClaim.isEmpty || !sameMoment l.assessedAt r.asOf then
    gap acceleratedSource "Passender Rückgabeanspruch mit zeitlich zugeordneter selbständiger Verjährungsprüfung"
  else .all [c.qualified r, .check "Der geprüfte Ersatzanspruch ist ein Anspruch des Verleihers" (c.kind == .lenderDamages),
    premise acceleratedSource "Der konkret zugeordnete Anspruch des Verleihers auf Rückgabe ist verjährt"
      l.thatRightOfReturnIsTimeBarred]

structure LimitationCase where
  loan : Review
  claim : LimitedClaim
  clockFile : LimitationReview
  recovery : Option Recovery := none
  ending : Option EndClock := none
  concurrentReturnLimitation : Option ReturnClaimLimitation := none
  deriving Repr

def LimitationCase.originalClock (f : LimitationCase) : Option OriginalClock :=
  match f.claim.kind with
  | .lenderDamages => do
    let retrieved ← f.recovery
    if !(retrieved.anchor f.loan).established then none else
      retrieved.recovered.when?.map (fun known => ⟨retrieved.id,known.day,.event⟩)
  | .borrowerExpenses | .borrowerRemoval => f.ending.bind (·.statutoryClock f.loan)

def LimitationCase.firstLate (f : LimitationCase) : Option Tick :=
  f.originalClock.bind (f.clockFile.boundary f.loan f.claim)

def LimitationCase.bySixMonths (f : LimitationCase) : Guard := .all [f.claim.qualified f.loan,
  match f.firstLate, f.loan.asOf.tick? with
  | some cutoff, some asOf => .check s!"Erste Zeitmarke nach der maßgeblichen Frist {cutoff} ist erreicht" (cutoff ≤ asOf)
  | _, _ => gap f.claim.kind.source "Anfang, kalendarischer Ablauf und allgemeine Verjährungsregeln sind für den konkreten Anspruch geklärt"]

def LimitationCase.byReturnClaim (f : LimitationCase) : Guard :=
  match f.claim.kind, f.concurrentReturnLimitation with
  | .lenderDamages, some l => l.applies f.loan f.claim
  | .lenderDamages, none => gap acceleratedSource "Selbständige Verjährungsprüfung für den zugeordneten Rückgabeanspruch"
  | _, _ => .bottom

def LimitationCase.barred (f : LimitationCase) : Guard := .any [f.bySixMonths,f.byReturnClaim]

def ReturnCase.findings (c : ReturnCase) : List (Branch String) :=
  let r := c.review
  [record "return-due-after-fixed-period" "Der Entleiher schuldet nach Ablauf der bestimmten Leihzeit die Rückgabe." r
    [fixedSource] c.fixed (match c.duration with | .fixed endTime _ => endTime.tick? | _ => none),
   record "return-due-after-purpose-use" "Die Rückgabe ist nach dem tatsächlich zweckgemäßen Gebrauch geschuldet." r
    [completedSource] c.afterPurposeUse (c.use.bind (fun use => time use.completed)),
   record "recall-possible-before-use-completed" "Der Verleiher kann die Sache nach hinreichender Nutzungsgelegenheit bereits zurückfordern." r
    [opportunitySource] c.recallBeforeCompletedUse (c.use.bind (fun use => time use.adequateOpportunityReached)),
   record "recall-possible-without-determined-duration" "Der Verleiher kann die ohne rechtlich bestimmbare Dauer geliehene Sache jederzeit zurückfordern." r
    [unspecifiedSource] c.withoutDuration]

def ReturnCase.thirdFinding (c : ReturnCase) (e : Ending) (a : ThirdUse) (stillHolds : Evidence) : Branch String :=
  record "recall-from-recipient-of-third-party-use"
    s!"Nach Beendigung kann der Verleiher die konkret überlassene Sache auch von {a.ref.thirdParty} zurückfordern."
    c.review [thirdSource] (c.mayRecallFromThird e a stillHolds) (time e.ended)

def ReturnCase.returnClockFinding (c : ReturnCase) (e : Ending) (claim : Evidence) : Branch String :=
  record "return-claim-clock-begins-with-end" "Die Verjährung des Rückgabeanspruchs beginnt mit Beendigung der Leihe."
    c.review [recallClockSource] (c.returnLimitationStart e claim) (time e.ended)

def TerminationReview.findings (r : TerminationReview) (n : LenderNeed) (u : Use) (a : ThirdUse)
    (p : PermissionReview) (d : Danger) (death : BorrowerDeath) : List (Branch String) :=
  let consequence := "Der Verleiher kann die Leihe kündigen"
  [record "unforeseen-lender-need-enables-termination" (consequence ++ ", weil ein nicht vorhergesehener Umstand seinen Bedarf verursacht.")
    r.loan [needSource] (n.permitsTermination r) (time n.circumstance),
   record "prohibited-use-enables-termination" (consequence ++ ", weil der Entleiher die Sache vertragswidrig gebraucht hat.")
    r.loan [useSource] (improperUse u r) (time u.occurred),
   record "unpermitted-third-party-use-enables-termination" (consequence ++ ", weil der Gebrauch unbefugt einem Dritten überlassen wurde.")
    r.loan [unauthorizedSource,useSource] (unauthorizedTransfer a p r) (time a.transferred),
   record "neglected-care-causes-significant-danger" (consequence ++ ", weil die Sorgfaltsvernachlässigung die Sache erheblich gefährdet.")
    r.loan [dangerSource] (d.permitsTermination r) (time d.observed),
   record "borrowers-death-enables-termination" (consequence ++ ", weil der bezeichnete Entleiher gestorben ist.")
    r.loan [deathSource] (death.permitsTermination r) (time death.death)]

def LimitationCase.findings (f : LimitationCase) : List (Branch String) :=
  let calcSource := if f.claim.kind == .lenderDamages then physicalClockSource else endClockSource
  [record "six-month-clock-elapsed" "Die konkret berechnete sechsmonatige Verjährungsfrist ist abgelaufen."
    f.loan [f.claim.kind.source,calcSource] f.bySixMonths f.firstLate,
   record "lenders-damages-barred-with-matching-return-claim"
    "Der Ersatzanspruch des Verleihers verjährt zusammen mit dem zugeordneten Rückgabeanspruch."
    f.loan [acceleratedSource,damageLimitationSource] f.byReturnClaim f.loan.asOf.tick?]

namespace Examples

open Std.Time

private def day (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2027 m d,0⟩
private def key : LoanRef := ⟨"Leihvertrag R9","Nele","Ivo","Heißluftgerät G9"⟩
private def review : Review := ⟨key,day 7 15,.occurred (day 1 4),.thing,.yes,.yes,.yes⟩
private def thing : ReturnSubject := ⟨key,.occurred (day 1 5),.yes,.yes⟩
private def agreed : ReturnCase := ⟨review,thing,.fixed (day 2 1) .yes,none⟩
private def purpose : PurposeUse := ⟨key,"Renovierung der Türen",.occurred (day 1 13),.yes,.occurred (day 1 12),.yes⟩
private def determinedByPurpose : ReturnCase := {agreed with duration := .purpose purpose.purpose .yes .yes,use := some purpose}
private def enoughTime := {determinedByPurpose with use := some {purpose with completed := .absent}}
private def prematureUse := {determinedByPurpose with use := some {purpose with completed := .occurred (day 1 4)}}
private def prematureOpportunity := {enoughTime with use := some {purpose with
  completed := .absent, adequateOpportunityReached := .occurred (day 1 3)}}
private def sameTickUse := {determinedByPurpose with use := some {purpose with completed := thing.transferred}}
private def ending : Ending := ⟨key,.occurred (day 2 1),.yes⟩
private def thirdRef : LoanForUse.TransferRef := ⟨key,"Überlassung U3","Anka"⟩
private def transfer : ThirdUse := ⟨thirdRef,key.borrower,.occurred (day 1 7),.yes,.yes⟩
private def permission : PermissionReview := ⟨thirdRef,.no,day 1 7⟩
private def assessed : TerminationReview := ⟨review,.yes⟩
private def demand : LenderNeed := ⟨key,.yes,"Leihgerät für unvorhergesehene Reparatur benötigt",.occurred (day 1 10),.yes,.yes⟩
private def danger : Danger := ⟨key,key.borrower,.occurred (day 1 11),.yes,.yes,.yes,.yes⟩
private def unauthorized : Use := ⟨key,"Einsatz außerhalb der vorgesehenen Arbeiten",key.borrower,.occurred (day 1 8),.no,.yes⟩
private def death : BorrowerDeath := ⟨key,key.borrower,.occurred (day 1 20)⟩
private def openBy (g : Guard) : Bool := !g.established && !g.established false

private def recovery : Recovery := ⟨key,"Gerät zurückerhalten",.occurred (day 1 14),.yes,.yes,.yes⟩
private def endForLimitation : EndClock := ⟨ending,"Leihende nach Ablauf des Januar", (day 1 31).day,.event,.yes⟩
private def damage : LimitedClaim := ⟨key,"Ersatzanspruch X8",key.lender,.lenderDamages,.yes⟩
private def expenses : LimitedClaim := ⟨key,"Verwendungsersatz V8",key.borrower,.borrowerExpenses,.yes⟩
private def remove : LimitedClaim := ⟨key,"Wegnahme der Halterung F9",key.borrower,.borrowerRemoval,.yes⟩
private def clock (c : LimitedClaim) (anchor : String) : LimitationReview :=
  ⟨key,c.id,anchor,.noWorkingDayShift .yes,.ordinary .yes⟩
private def returnClaim : ReturnClaimLimitation := ⟨key,damage.id,"Rückgabeanspruch 8",review.asOf,.no⟩
private def reviewedDamage : LimitationCase :=
  ⟨review,damage,clock damage recovery.id,some recovery,none,some returnClaim⟩
private def reviewedExpense : LimitationCase :=
  ⟨review,expenses,clock expenses endForLimitation.id,none,some endForLimitation,none⟩
private def reviewedRemoval : LimitationCase :=
  ⟨review,remove,clock remove endForLimitation.id,none,some endForLimitation,none⟩
private def early := day 7 5
private def acceleratedClaim : LimitationCase := {reviewedDamage with
  loan := {review with asOf := early}
  concurrentReturnLimitation := some {returnClaim with assessedAt := early, thatRightOfReturnIsTimeBarred := .yes}}

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem agreedDurationAndUseAndOpportunityAreDifferentTriggers :
  agreed.fixed.established = true ∧
  ({agreed with review := {review with asOf := day 1 30}}.fixed).established false = true ∧
  determinedByPurpose.afterPurposeUse.established = true ∧
  enoughTime.recallBeforeCompletedUse.established = true ∧
  enoughTime.afterPurposeUse.established false = true ∧
  ({agreed with duration := .unspecified .yes}.withoutDuration).established = true ∧
  openBy ({agreed with duration := .unknown}.withoutDuration) = true := by decide

theorem priorUseOrOpportunityCannotMatureTheReturnObligation :
  determinedByPurpose.afterPurposeUse.established = true ∧
  enoughTime.recallBeforeCompletedUse.established = true ∧
  prematureUse.afterPurposeUse.established false = true ∧
  prematureOpportunity.recallBeforeCompletedUse.established false = true ∧
  openBy sameTickUse.afterPurposeUse = true := by decide

theorem recallAgainstThisThirdPartyAndTheReturnClockUseTheActualEnd :
  (agreed.mayRecallFromThird ending transfer .yes).established = true ∧
  (agreed.mayRecallFromThird ending {transfer with transferred := .occurred (day 3 2)} .yes).established false = true ∧
  openBy (agreed.mayRecallFromThird ending transfer .unknown) = true ∧
  (agreed.returnLimitationStart ending .yes).established = true ∧
  openBy (agreed.returnLimitationStart {ending with ended := .unknown} .yes) = true := by decide

theorem distinctTerminationGroundsRequireTheirSpecificEvents :
  (demand.permitsTermination assessed).established = true ∧
  ({demand with causedPreciselyThisNeed := .no}.permitsTermination assessed).established false = true ∧
  (improperUse unauthorized assessed).established = true ∧
  (unauthorizedTransfer transfer permission assessed).established = true ∧
  (unauthorizedTransfer transfer {permission with authorizesThisTransferAtItsTime := .yes} assessed).established false = true ∧
  (danger.permitsTermination assessed).established = true ∧
  ({danger with significantlyEndangersThisObject := .no}.permitsTermination assessed).established false = true ∧
  (death.permitsTermination assessed).established = true ∧
  openBy ({death with deceased := "Andere Person"}.permitsTermination assessed) = true := by decide

theorem sixMonthClocksDistinguishActualRecoveryAndLegalEnd :
  reviewedDamage.firstLate = (day 7 15).tick? ∧ reviewedDamage.bySixMonths.established = true ∧
  reviewedExpense.firstLate = (day 8 1).tick? ∧ reviewedExpense.bySixMonths.established false = true ∧
  ({reviewedExpense with loan := {review with asOf := day 8 1}}.bySixMonths).established = true ∧
  reviewedRemoval.firstLate = (day 8 1).tick? ∧
  ({reviewedRemoval with loan := {review with asOf := day 8 1}}.bySixMonths).established = true ∧
  openBy ({reviewedDamage with recovery := some {recovery with byLenderOrLegallyAuthorizedRecipient := .unknown}}.bySixMonths) = true := by decide

theorem independentlyTimeBarredReturnClaimCanCarryLimitationBeforeSixMonths :
  acceleratedClaim.bySixMonths.established false = true ∧
  acceleratedClaim.byReturnClaim.established = true ∧ acceleratedClaim.barred.established = true := by decide

private def demo (id description : String) (r : Review) (findings : List (Branch String)) : PackageCase :=
  ⟨"loan-return-" ++ id,description,findings,r.asOf.tick?,[],[]⟩

private def beforeFixedEnd := {agreed with review := {review with asOf := day 1 30}}
private def afterExpenseDeadline := {reviewedExpense with loan := {review with asOf := day 8 1}}
private def afterRemovalDeadline := {reviewedRemoval with loan := {review with asOf := day 8 1}}

def cases : List PackageCase := [
  demo "fixed-time-elapsed" "Die bestimmt vereinbarte Leihzeit ist verstrichen. Das geliehene Gerät ist noch herauszugeben."
    review agreed.findings,
  demo "fixed-time-ongoing" "Die laufende bestimmte Leihzeit endet erst nach dem gewählten Prüfzeitpunkt."
    beforeFixedEnd.review beforeFixedEnd.findings,
  demo "actual-purpose-completed" "Die Nutzungsdauer ergibt sich aus der vereinbarten Renovierung. Die Arbeiten sind mit dem Gerät abgeschlossen."
    review determinedByPurpose.findings,
  demo "reasonable-opportunity-before-actual-use" "Die zweckbezogene Nutzung ist ausgeblieben. Die rechtlich ausreichend bemessene Nutzungszeit ist verstrichen."
    review enoughTime.findings,
  demo "use-dated-before-handover" "Die Akte schreibt dem Entleiher den Gebrauch am Tag vor der tatsächlichen Übergabe zu. Dieser Gebrauch erfüllt den Rückgabezweig zeitlich nicht."
    review prematureUse.findings,
  demo "opportunity-dated-before-contract" "Die Akte datiert die hinreichende Gelegenheit zur Nutzung vor Abschluss und Übergabe."
    review prematureOpportunity.findings,
  demo "use-and-handover-same-tick" "Die Übergabe und die angeblich abgeschlossene zweckgemäße Nutzung tragen dieselbe Zeitmarke. Ihre Reihenfolge bleibt offen."
    review sameTickUse.findings,
  demo "no-legally-determined-duration" "Weder Vereinbarung noch Zweck lassen eine Leihdauer bestimmen."
    review {agreed with duration := .unspecified .yes}.findings,
  demo "missing-duration-assessment" "Die Dauer und die mögliche zeitliche Bedeutung des Leihzwecks sind offen."
    review {agreed with duration := .unknown}.findings,
  demo "identical-third-party-still-holds-thing" "Anka erhielt den Gebrauch während der Leihzeit und hält die Sache nach dem festgestellten Ende weiter inne."
    review [agreed.thirdFinding ending transfer .yes, agreed.returnClockFinding ending .yes],
  demo "later-transfer-and-uncertain-end" "Eine Akte datiert die Überlassung erst nach dem Ende. Eine weitere Prüfung lässt das Ende der Leihe offen."
    review [agreed.thirdFinding ending {transfer with transferred := .occurred (day 3 2)} .yes,
      agreed.returnClockFinding {ending with ended := .unknown} .yes],
  demo "statutory-termination-grounds" "Zu derselben Leihe sind vertragswidriger Gebrauch, unerlaubte Überlassung, erhebliche Gefährdung, ein kausaler unvorhergesehener Bedarf und der Tod des Entleihers belegt. Das Leihverhältnis besteht am Prüfzeitpunkt weiter."
    review (assessed.findings demand unauthorized transfer permission danger death),
  demo "termination-grounds-refuted-or-unassigned" "Der Umstand hat den Bedarf ausdrücklich nicht verursacht. Der Gebrauch war vertragsgemäß, die Drittüberlassung erlaubt und die Gefahr unerheblich. Die Sterbeurkunde bezeichnet eine andere Person."
    review (assessed.findings {demand with causedPreciselyThisNeed := .no}
      {unauthorized with legallyWithinAgreedUse := .yes} transfer
      {permission with authorizesThisTransferAtItsTime := .yes}
      {danger with significantlyEndangersThisObject := .no} {death with deceased := "Andere Person"}),
  demo "damages-clock-from-recovery" "Der Verleiher erhielt das Gerät am 14. Januar 2027 tatsächlich zurück. Am 15. Juli ist die so berechnete sechsmonatige Frist abgelaufen."
    review reviewedDamage.findings,
  demo "recovery-recipient-unresolved" "Die Befugnis der Person, an die das Gerät übergeben wurde, ist offen."
    review {reviewedDamage with recovery := some {recovery with byLenderOrLegallyAuthorizedRecipient := .unknown}}.findings,
  demo "expenses-clock-from-legal-end" "Das Leihverhältnis endete mit Ablauf des 31. Januar. Am 15. Juli läuft die Frist für Verwendungsersatz noch."
    review reviewedExpense.findings,
  demo "expenses-barred-after-six-months-from-legal-end" "Am 1. August ist die Frist für denselben Anspruch auf Verwendungsersatz abgelaufen."
    afterExpenseDeadline.loan afterExpenseDeadline.findings,
  demo "removal-clock-from-legal-end" "Der festgestellte Anspruch auf Gestattung der Wegnahme wird am 1. August nach Ablauf der Frist seit Leihende geprüft."
    afterRemovalDeadline.loan afterRemovalDeadline.findings,
  demo "matching-return-claim-already-barred" "Die Frist ab tatsächlichem Rückerhalt läuft noch. Der zugehörige Rückgabeanspruch ist am 5. Juli durch eigenständige Prüfung als verjährt bestimmt."
    earlyReview acceleratedClaim.findings]
where
  earlyReview := acceleratedClaim.loan

end Examples

def package : Package := ⟨"loan-recall-and-limitation", "Rückgabe, Kündigung und Verjährung bei der Leihe nach §§ 604–606 BGB", Examples.cases⟩

end GermanLegalLean.BGB.LoanRecallAndLimitation
