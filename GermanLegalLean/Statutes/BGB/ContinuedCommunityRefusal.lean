import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntry
import GermanLegalLean.Statutes.BGB.InheritanceAcceptance

namespace GermanLegalLean.BGB.ContinuedCommunityRefusal

open FamilySupport ContinuedCommunityEntry
open KinshipAndParentage (Event)
open InheritanceAcceptance (NominalPeriod)
open Std.Internal (Rat)

abbrev powerSource := "bgb.1484.1.1.survivor-may-refuse-continuation"
abbrev proceduralSource := "bgb.1484.2.1.corresponding-refusal-and-avoidance-provisions"
abbrev approvalSource := "bgb.1484.2.2.supervisory-court-approval-for-carer"
abbrev consequenceSource := "bgb.1484.3.1.same-effects-as-1482-on-refusal"

abbrev acceptanceSource := "bgb.1943.1.renunciation-bar"
abbrev deemedSource := "bgb.1943.1.deemed-acceptance"
abbrev periodSource := "bgb.1944.1.1.six-weeks"
abbrev knowledgeSource := "bgb.1944.2.1.knowledge-and-start"
abbrev protectionSource := "bgb.1944.2.3.suspension-and-protection"
abbrev foreignSource := "bgb.1944.3.1.six-months-abroad"
abbrev formSource := "bgb.1945.1.1.declaration-form"
abbrev courtSource := "bgb.1945.1.1.declaration-to-probate-court"
abbrev minutesSource := "bgb.1945.2.1.recording-procedure"
abbrev proofSource := "bgb.1945.3.2.production-of-power"
abbrev afterDeathSource := "bgb.1946.1.after-death"
abbrev unconditionalSource := "bgb.1947.1.no-condition-or-fixed-time"
abbrev partialSource := "bgb.1950.1.no-partial-decision"
abbrev transferableSource := "bgb.1952.1.1.inheritable-renunciation-right"
abbrev durationSource := "bgb.1952.2.1.deadline-minimum"
abbrev inheritedPartialSource := "bgb.1952.3.1.successor-share"
abbrev challengeTermSource := "bgb.1954.1.1.six-weeks"
abbrev challengeClockSource := "bgb.1954.2.1.coercion-ends-or-knowledge"
abbrev challengeAbsoluteSource := "bgb.1954.4.1.thirty-year-limit"
abbrev challengeFormSource := "bgb.1955.1.probate-court"
abbrev challengeExpirySource := "bgb.1956.1.avoidance-of-lapse"
abbrev challengeEffectsSource := "bgb.1957.1.1.avoidance-as-acceptance"
abbrev challengeRefusalEffectSource := "bgb.1957.1.1.avoidance-as-renunciation"
abbrev challengeNoticeSource := "bgb.1957.2.1.notify-former-successor"
abbrev challengeInspectionSource := "bgb.1957.2.2.inspection-reference"
abbrev interimManagementSource := "bgb.1959.1.1.interim-management"
abbrev interimDispositionSource := "bgb.1959.2.1.urgent-disposition-preserved"
abbrev interimTransactionSource := "bgb.1959.3.1.transaction-to-preliminary-heir"

def documentedEvent (e : Event) (source label : String) (atTime : Tick) : Guard :=
  if e.occurred == .no && e.time.isSome then
    fact source (label ++ " · ausdrückliche Verneinung und konkrete Zeitzuordnung widersprechen sich") .disputed
  else e.byCutoff source label atTime

structure CalendarLimit where
  starts : Tick
  firstAfterRegularEnd : Tick
  ordinaryDuration : NominalPeriod
  regularBoundaryEstablished : Evidence := .unknown
  extensionRequired : Evidence := .unknown
  firstAfterProtectedEnd : Option Tick := none
  protectedEndEstablished : Evidence := .unknown
  deriving Repr

def CalendarLimit.bound (r : CalendarLimit) (start : Tick) (nominal : NominalPeriod) (source : String) : Guard :=
  if r.starts != start || r.ordinaryDuration != nominal || r.firstAfterRegularEnd ≤ start then
    gap source "Der reguläre Kalenderbeleg ist dem konkret ermittelten Beginn und der nominalen Dauer zugeordnet"
  else match r.regularBoundaryEstablished with
    | .yes => fact source "Das Ende des regulären Kalenderzeitraums ist nach den maßgeblichen Kalenderregeln geprüft" .yes
    | .disputed => fact source "Die konkret zugeordnete reguläre Kalendergrenze ist streitig" .disputed
    | _ => gap source "Die konkret zugeordnete reguläre Kalendergrenze ist rechtlich ermittelt"

def CalendarLimit.lastBoundary (r : CalendarLimit) : Option Tick :=
  if r.extensionRequired == .no then some r.firstAfterRegularEnd
  else if r.extensionRequired == .yes && r.protectedEndEstablished == .yes then
    r.firstAfterProtectedEnd.filter (r.firstAfterRegularEnd ≤ ·)
  else none

def CalendarLimit.assessed (r : CalendarLimit) (source : String) (test : Tick → Bool) : Guard :=
  match r.lastBoundary with
  | some stop => .check "Die Rechtsfrage ist gegen die erste Zeitmarke nach dem gesetzlich beurteilten Fristablauf abgeglichen"
    (test stop)
  | none =>
    if r.extensionRequired == .disputed then fact source "Eine rechtlich erhebliche Fristverlängerung ist streitig" .disputed
    else gap source "Ob eine rechtlich erhebliche Fristverlängerung greift und welche Kalendergrenze sich daraus ergibt, ist geprüft"

structure RefusalClock where
  marriageContract : String
  survivor : String
  knewOfContinuation : Event
  knewLegalBasis : Event
  deceasedDomiciledOnlyAbroad : Evidence := .unknown
  survivorAbroadAtProperStart : Evidence := .unknown
  stayAt : Option Tick := none
  additionalStartRequirement : Option (Tick × Evidence) := none
  whetherFurtherStartRequirementsApplyChecked : Evidence := .unknown
  calendar : CalendarLimit
  deriving Repr

def RefusalClock.started (k : RefusalClock) (r : ContinuationReview) (time : Tick) : Guard :=
  let d := r.death
  .all [
    .check "Die Kenntnis ist für den überlebenden Ehegatten und diesen Ehevertrag zugeordnet"
      (k.survivor == d.survivor && k.marriageContract == d.former.agreement.contract.id),
    documentedEvent k.knewOfContinuation knowledgeSource "Kenntnis vom eingetretenen Anfall der Fortsetzungsstellung ist belegt" time,
    documentedEvent k.knewLegalBasis knowledgeSource "Kenntnis des Rechtsgrunds der Fortsetzungsstellung ist belegt" time,
    (match d.died.time,k.knewOfContinuation.time with
    | some died,some knew => .check "Die Kenntnis vom bereits eingetretenen Anfall setzt den Todesfall voraus" (died ≤ knew)
    | _,_ => gap knowledgeSource "Tod und Kenntnis des bereits eingetretenen Anfalls sind einander zugeordnet"),
    fact knowledgeSource "Etwaige weitere gesetzliche Anforderungen an den Beginn in entsprechender Anwendung sind geprüft"
      k.whetherFurtherStartRequirementsApplyChecked,
    (match k.additionalStartRequirement with
    | some (date,proven) => .all [
      .check "Die konkret gesetzlich erforderlich gewordene Bekanntgabe ist bis zum Prüfzeitpunkt erfolgt" (date ≤ time),
      fact knowledgeSource "Die Bekanntgabe ist im konkreten entsprechenden Fall dem maßgeblichen Rechtsgrund zugeordnet" proven]
    | none => .top)]

def RefusalClock.starts (k : RefusalClock) (r : ContinuationReview) : Option Tick :=
  if (k.started r r.death.assessedAt).established then do
    let death ← r.death.died.time
    let known ← k.knewOfContinuation.time
    let legal ← k.knewLegalBasis.time
    return max (max death known) (max legal ((k.additionalStartRequirement.map (·.1)).getD 0))
  else none

def RefusalClock.nominal (k : RefusalClock) (r : ContinuationReview) : Option NominalPeriod :=
  let abroad := Guard.any [
    fact foreignSource "Verstorbener Ehegatte hatte seinen letzten Wohnsitz ausschließlich im Ausland" k.deceasedDomiciledOnlyAbroad,
    if k.stayAt.isSome && k.stayAt == k.starts r then
      fact foreignSource "Überlebender Ehegatte hielt sich beim konkreten Beginn der Frist im Ausland auf" k.survivorAbroadAtProperStart
    else gap foreignSource "Aufenthalt der berechtigten Person ist zum tatsächlich maßgeblichen Fristbeginn festgestellt"]
  if abroad.established then some .sixMonths else if abroad.established false then some .sixWeeks else none

def RefusalClock.useLimit (k : RefusalClock) (r : ContinuationReview) (test : Tick → Bool) : Guard :=
  match k.starts r,k.nominal r with
  | some start,some nominal =>
    let proof := k.calendar.bound start nominal periodSource
    if proof.established then .all [proof,k.calendar.assessed protectionSource test] else proof
  | _,_ => gap periodSource "Fristbeginn, gewöhnliche Dauer und einschlägiger Auslandsaufenthalt sind für diese Ablehnung ermittelt"

inductive DeclarationForm where
  | courtRecord (correctlyRecordedUnderNotarialProcedure : Evidence)
  | publiclyAuthenticated (proven : Evidence)
  | electronicSimple
  | unknown | disputed
  deriving Repr

inductive CareApprovalTiming where
  | prior
  | subsequent (proceedingsStarted : Event)
  deriving Repr

structure CareApprovalOrder where
  court : String
  orderId : String
  issued : Event
  becameFinal : Event
  timing : CareApprovalTiming
  approvesPreciselyThisDeclaration : Evidence := .unknown
  independentlyEstablishedLegalConnection : Evidence := .unknown
  courtCompetentForThisApproval : Evidence := .unknown
  deriving Repr

inductive Representation where
  | personally (capableToDeclare : Evidence)
  | authorized (actor : String) (tenderedProof : Event) (publicPowerOrNotarialCertificate : Evidence)
  | carer (actor : String) (orderedForThisAffair : Evidence) (specificCourtApproval : Option CareApprovalOrder)
  | unknown | disputed
  deriving Repr

structure CourtDeclaration where
  person : String
  estate : String
  court : String
  textForm : DeclarationForm
  delivered : Event
  competentProbateCourtInThisMatter : Evidence := .unknown
  representation : Representation
  declaredWithoutConditionOrTime : Evidence := .unknown
  followsDeathWithinSameTick : Evidence := .unknown
  beforeBindingAcceptanceWithinSameTick : Evidence := .unknown
  deriving Repr

def CourtDeclaration.approval (r : CourtDeclaration) (c : ContinuationReview) : Guard :=
  match r.representation with
  | .carer actor appointed approval =>
    .all [.check "Betreuer und vertretene Person sind bezeichnet und verschieden"
        (!actor.isEmpty && actor != r.person),
      fact approvalSource "Die Bestellung trägt gerade diese konkrete Erklärung für den überlebenden Ehegatten" appointed,
      match approval with
      | some order => .all [
        .check "Das zuständige Betreuungsgericht und sein konkret geprüfter Beschluss sind bezeichnet"
          (!order.court.isEmpty && !order.orderId.isEmpty),
        documentedEvent order.issued approvalSource "Das Gericht hat den konkret zugeordneten Beschluss erlassen" c.death.assessedAt,
        documentedEvent order.becameFinal approvalSource "Der konkret zugeordnete Genehmigungsbeschluss ist rechtskräftig" c.death.assessedAt,
        fact approvalSource "Das Betreuungsgericht war für die Genehmigung gerade dieser Erklärung zuständig"
          order.courtCompetentForThisApproval,
        fact approvalSource "Der Beschluss betrifft gerade die bezeichnete Erklärung in diesem Nachlassverfahren"
          order.independentlyEstablishedLegalConnection,
        fact approvalSource "Der Beschluss genehmigt die konkrete Erklärung" order.approvesPreciselyThisDeclaration,
        match order.issued.time,order.becameFinal.time,r.delivered.time with
        | some issued,some final,some delivered => .all [
          .check "Die Rechtskraft liegt nach oder mit Erlass des Genehmigungsbeschlusses" (issued ≤ final),
          match order.timing with
          | .prior => .check "Die wirksame vorherige Genehmigung liegt spätestens beim Erklärungseingang vor" (final ≤ delivered)
          | .subsequent start => .all [
            documentedEvent start approvalSource "Das zur konkreten Erklärung gehörende Genehmigungsverfahren ist nachgewiesen"
              c.death.assessedAt,
            match start.time with
            | some proceeded => .check "Erklärung und Verfahrensbeginn liegen vor der nachträglichen Genehmigung"
                (delivered ≤ issued && proceeded ≤ issued && delivered < final)
            | none => gap approvalSource "Beginn des entsprechenden Genehmigungsverfahrens ist zeitlich festgestellt"]]
        | _,_,_ => gap approvalSource "Erlass, Rechtskraft und der tatsächliche Eingang der zugeordneten Erklärung sind zeitlich überprüft"]
      | none => gap approvalSource "Genehmigung des zuständigen Betreuungsgerichts für genau diese Betreuererklärung ist geprüft"]
  | .disputed => fact approvalSource "Betreuerstellung oder erforderliche betreuungsgerichtliche Genehmigung ist streitig" .disputed
  | .unknown => gap approvalSource "Eine Betreuung oder das gesetzliche Erfordernis der betreuungsgerichtlichen Genehmigung ist geprüft"
  | _ => .bottom

def CourtDeclaration.effectiveAt (r : CourtDeclaration) : Option Tick :=
  match r.representation with
  | .carer _ _ (some order) =>
    match order.timing with | .subsequent _ => order.becameFinal.time | .prior => r.delivered.time
  | _ => r.delivered.time

def CourtDeclaration.authorized (r : CourtDeclaration) (c : ContinuationReview) (inTime : Tick → Guard) : Guard :=
  match r.representation with
  | .personally capable => fact proceduralSource "Der Ehegatte konnte die konkret bezeichnete Erklärung persönlich wirksam abgeben" capable
  | .authorized actor tendered proof => .all [
    .check "Bevollmächtigter und vertretene Person sind namentlich zugeordnet" (!actor.isEmpty && actor != r.person),
    fact proofSource "Öffentlich beglaubigte Vollmacht oder geeigneter notarieller Nachweis liegt konkret vor" proof,
    tendered.byCutoff proofSource "Die Vollmachtsurkunde oder notarielle Bescheinigung ist vorgelegt worden" c.death.assessedAt,
    match tendered.time,r.delivered.time with
    | some proved,some arrived => if proved ≤ arrived then .top else inTime proved
    | _,_ => gap proofSource "Die Vorlage der Vollmacht ist der Erklärung zeitlich zugeordnet"]
  | .carer .. => r.approval c
  | .unknown => gap proceduralSource "Person des Erklärenden und seine rechtliche Befugnis sind geprüft"
  | .disputed => fact proceduralSource "Person, Vertretungsbefugnis oder Genehmigung sind streitig" .disputed

def CourtDeclaration.bound (r : CourtDeclaration) (c : ContinuationReview) (expectedPerson : String)
    (inTime : Tick → Guard) : Guard :=
  let d := c.death
  if r.person != expectedPerson || r.estate != d.estateId || r.court.isEmpty then
    gap courtSource "Die vorgelegte Erklärung ist genau der beteiligten Person, dem Gericht und dem Nachlass des verstorbenen Ehegatten zugeordnet"
  else .all [
    fact courtSource "Erklärung ist gegenüber dem für diese Angelegenheit zuständigen Nachlassgericht abgegeben"
      r.competentProbateCourtInThisMatter,
    documentedEvent r.delivered courtSource "Die konkret bezeichnete Erklärung ist wirksam beim zuständigen Gericht eingelangt" d.assessedAt,
    (match r.delivered.time,d.died.time with
    | some declared,some died =>
      if declared == died then fact afterDeathSource "Erklärung erfolgte innerhalb der Zeitmarke nach dem konkreten Todesfall"
        r.followsDeathWithinSameTick
      else .check "Die konkret bezeichnete Erklärung erfolgte nach dem Todesfall" (died < declared)
    | _,_ => gap afterDeathSource "Todesfall und Abgabe beim Gericht sind zeitlich zugeordnet"),
    (match r.textForm with
    | .courtRecord evidence => fact minutesSource "Die Gerichtsaufnahme entspricht den einschlägigen Beurkundungsvorschriften" evidence
    | .publiclyAuthenticated evidence => fact formSource "Die konkret abgegebene Form ist öffentlich beglaubigt" evidence
    | .electronicSimple => .bottom
    | .unknown => gap formSource "Öffentliche Beglaubigung oder wirksame gerichtliche Niederschrift ist für die Erklärung geprüft"
    | .disputed => fact formSource "Die konkrete Form der Erklärung ist streitig" .disputed),
    fact unconditionalSource "Die Erklärung enthält weder eine Bedingung noch eine Zeitbestimmung"
      r.declaredWithoutConditionOrTime,
    r.authorized c inTime]

inductive AcceptanceFile where
  | confirmed (accepted : Event) (legallyOperativeForThisPosition : Evidence)
  | none (completeForThisPosition : Evidence)
  | unknown | disputed
  deriving Repr

def AcceptanceFile.byTime (a : AcceptanceFile) (when : Tick) : Guard :=
  match a with
  | .confirmed event valid => .all [
    documentedEvent event acceptanceSource "Eine bindende Annahme lag im vorgegebenen Zeitraum bereits vor" when,
    fact acceptanceSource "Die Annahme ist der konkret betroffenen Fortsetzungsstellung wirksam zugeordnet" valid]
  | .none .yes => .bottom
  | .disputed | .none .disputed => fact acceptanceSource "Eine frühere wirksame Annahme ist streitig" .disputed
  | _ => gap acceptanceSource "Ob diese Fortsetzungsstellung bereits bindend angenommen wurde, ist vollständig geprüft"

inductive OriginalElection where
  | refusal (instrument : CourtDeclaration) (entireContinuationPosition : Evidence)
  | none (completeFile : Evidence)
  | unknown | disputed
  deriving Repr

structure RefusalReview where
  continuation : ContinuationReview
  clock : RefusalClock
  acceptance : AcceptanceFile
  original : OriginalElection
  deriving Repr

def RefusalClock.knownNotStarted (k : RefusalClock) (r : ContinuationReview) (date : Tick) : Guard :=
  .all [
    .check "Negativer Kenntnisbefund und mögliche weitere Bekanntgabe betreffen genau diese Fortsetzungsstellung"
      (k.survivor == r.death.survivor && k.marriageContract == r.death.former.agreement.contract.id),
    .any [
      .deny (documentedEvent k.knewOfContinuation knowledgeSource "Der konkrete Anfall war zur Prüfzeit bekannt" date),
      .deny (documentedEvent k.knewLegalBasis knowledgeSource "Der konkrete Rechtsgrund war zur Prüfzeit bekannt" date),
      match k.additionalStartRequirement with
      | some (later,confirmed) => .all [
        .check "Die zusätzlich erforderliche Bekanntgabe erfolgte erst später" (date < later),
        fact knowledgeSource "Diese Bekanntgabe ist für den konkreten Fall rechtlich erforderlich und zeitlich nachgewiesen" confirmed]
      | none => .bottom]]

def RefusalReview.timely (r : RefusalReview) (time : Tick) : Guard :=
  .any [r.clock.knownNotStarted r.continuation time,r.clock.useLimit r.continuation (time < ·)]

def RefusalReview.permissionAt (r : RefusalReview) (when : Tick) (noPriorAcceptance : Guard) : Guard :=
  let c := r.continuation
  .all [c.initiallyProvided,noPriorAcceptance,r.timely when,
    match c.death.died.time with
    | some death => .check "Die Ablehnungsbefugnis setzt den Anfall durch den Todesfall voraus" (death ≤ when)
    | none => gap afterDeathSource "Maßgeblicher Todesfall ist für den Beginn der Ablehnungsbefugnis zugeordnet"]

def RefusalReview.canRefuseAt (r : RefusalReview) (when : Tick) : Guard :=
  r.permissionAt when (.deny (r.acceptance.byTime when))

def RefusalReview.noAcceptanceBefore (r : RefusalReview) (statement : CourtDeclaration) (atTime : Tick) : Guard :=
  let accepted := r.acceptance.byTime atTime
  match r.acceptance with
  | .confirmed event _ =>
    if event.time == statement.effectiveAt && accepted.established then
      fact acceptanceSource "Die Ablehnung ging der bindenden Annahme innerhalb derselben Zeitmarke voraus"
        statement.beforeBindingAcceptanceWithinSameTick
    else .deny accepted
  | _ => .deny accepted

def CourtDeclaration.approvalTimeForElection (statement : CourtDeclaration) (continuation : ContinuationReview)
    (calendar : CalendarLimit) (timely : Tick → Guard) : Guard :=
  match statement.representation with
  | .carer _ _ (some order) =>
    match order.timing with
    | .prior => .top
    | .subsequent proceedings =>
      let approvalTiming := match proceedings.time,order.becameFinal.time with
        | some started,some final =>
          .all [timely started,timely final,
            if calendar.regularBoundaryEstablished == .yes && started < calendar.firstAfterRegularEnd &&
                calendar.firstAfterRegularEnd ≤ final then
              fact approvalSource "Die gesetzliche Fristhemmung bis zur Rechtskraft ist für die konkrete Kalendergrenze geprüft"
                calendar.extensionRequired
            else .top]
        | _,_ => gap approvalSource "Verfahrensbeginn und Rechtskraft sind der Fristprüfung des entsprechenden Genehmigungsverfahrens zugeordnet"
      .all [statement.approval continuation,approvalTiming]
  | _ => .top

def RefusalReview.originalRefusal (r : RefusalReview) : Guard :=
  let c := r.continuation
  match r.original with
  | .refusal statement complete =>
    .all [statement.bound c c.death.survivor r.timely,statement.approvalTimeForElection c r.clock.calendar r.timely,
      fact partialSource "Die Erklärung betrifft ungeteilt die ganze konkrete Fortsetzungsstellung" complete,
      (match statement.delivered.time with
      | some arrived => r.timely arrived
      | none => gap periodSource "Eingang der konkreten Erklärung ist zum Fristablauf geprüft"),
      match statement.effectiveAt with
      | some effective => r.permissionAt effective (r.noAcceptanceBefore statement effective)
      | none => gap periodSource "Zeitpunkt der wirksamen Erklärung und etwaige inzwischen bindende Annahme sind geprüft"]
  | .none .yes => .bottom
  | .disputed | .none .disputed => fact proceduralSource "Eine Ablehnung dieser Fortsetzung ist streitig" .disputed
  | _ => gap proceduralSource "Die Akte enthält eine abschließende Prüfung der Ablehnung dieser Fortsetzung"

def RefusalReview.alreadyRefused (r : RefusalReview) (atTime : Tick) : Guard :=
  .all [r.originalRefusal,
    match r.original with
    | .refusal statement _ =>
      match statement.effectiveAt with
      | some effective => .check "Die unter Umständen erst mit Rechtskraft wirksame Ablehnung ist bis zum Stichtag eingetreten"
          (effective ≤ atTime)
      | none => gap proceduralSource "Die wirksame Ablehnung und gegebenenfalls ihre betreuungsgerichtliche Genehmigung sind zugeordnet"
    | .none .yes => .bottom
    | _ => gap proceduralSource "Zeitpunkt der bereits wirksamen Ablehnung ist zum Stichtag geprüft"]

def RefusalReview.canStillRefuse (r : RefusalReview) : Guard :=
  let time := r.continuation.death.assessedAt
  .all [r.canRefuseAt time,.deny (r.alreadyRefused time)]

def RefusalReview.deemedAcceptance (r : RefusalReview) : Guard :=
  let c := r.continuation
  .all [c.initiallyProvided,
    r.clock.useLimit c (· ≤ c.death.assessedAt),
    .deny r.originalRefusal]

inductive RefusalChallengeTarget where
  | refusal | acceptance | missedDeadline
  deriving BEq, Repr

inductive ChallengeClockStart where
  | duressEnded (event : Event)
  | learnedGround (event : Event)
  deriving Repr

def ChallengeClockStart.event : ChallengeClockStart → Event
  | .duressEnded e | .learnedGround e => e

structure RefusalChallenge where
  statement : CourtDeclaration
  target : RefusalChallengeTarget
  targetAt : Tick
  reason : ChallengeClockStart
  reasonLegallyRelevant : Evidence := .unknown
  calendar : CalendarLimit
  abroadAtStartOrDeceasedOnlyAbroad : Evidence := .unknown
  firstAfterThirtyYears : Tick
  absoluteBoundaryMatchesThisTarget : Evidence := .unknown
  deriving Repr

def RefusalChallenge.applies (a : RefusalChallenge) (r : RefusalReview) : Guard :=
  let c := r.continuation
  let proofOfTarget := match a.target with
    | .refusal => .all [r.originalRefusal,
      match r.original with
      | .refusal declaration _ => .check "Die wirksame konkrete Ablehnung entspricht der Zielerklärung"
          (declaration.effectiveAt == some a.targetAt)
      | _ => .bottom]
    | .acceptance =>
      match r.acceptance with
      | .confirmed event verified => .all [r.acceptance.byTime c.death.assessedAt,
        .check "Die betroffene Annahme ist zeitlich identifiziert" (event.time == some a.targetAt),
        fact acceptanceSource "Die konkret betroffene Annahme ist wirksam" verified]
      | .none .yes => .bottom
      | _ => gap acceptanceSource "Die angefochtene wirksame Annahme ist identifiziert"
    | .missedDeadline => .all [r.deemedAcceptance,
      r.clock.useLimit c (· == a.targetAt)]
  let timely := fun (date : Tick) =>
    match a.reason.event.time with
    | some start =>
      let nominal := match a.abroadAtStartOrDeceasedOnlyAbroad with
        | .yes => some NominalPeriod.sixMonths | .no => some .sixWeeks | _ => none
      .all [
        a.reason.event.byCutoff challengeClockSource
          (match a.reason with | .duressEnded _ => "Die Zwangslage ist beendet" | .learnedGround _ => "Der konkrete Anfechtungsgrund ist bekannt") date,
        .check "Der relative Fristbeginn gehört zur Zeit der angefochtenen Entscheidung" (a.targetAt ≤ start),
        (match nominal with
        | some period =>
          let proof := a.calendar.bound start period challengeTermSource
          if proof.established then .all [proof,a.calendar.assessed challengeClockSource (date < ·)] else proof
        | none => gap challengeTermSource "Die rechtlich einschlägige Fristdauer für diese Anfechtung ist festgestellt"),
        (if a.absoluteBoundaryMatchesThisTarget == .yes then
          .check "Die Anfechtung wahrt die sicher zugeordnete absolute Grenze von dreißig Jahren"
            (a.targetAt < a.firstAfterThirtyYears && date < a.firstAfterThirtyYears)
         else if a.absoluteBoundaryMatchesThisTarget == .disputed then
          fact challengeAbsoluteSource "Die absolute Anfechtungsfrist ist aufgrund streitiger Kalenderbelege offen" .disputed
         else gap challengeAbsoluteSource "Die absolute Grenze von dreißig Jahren ist für die bezeichnete Zielentscheidung im Kalender ermittelt")]
    | none => gap challengeClockSource "Der konkrete Anfechtungsgrund ist zum Beginn der relativen Frist zeitlich zugeordnet"
  .all [c.initiallyProvided,proofOfTarget,a.statement.bound c c.death.survivor timely,
    a.statement.approvalTimeForElection c a.calendar timely,
    fact challengeFormSource "Ein den konkreten Vorgang betreffender und entsprechend einschlägiger Anfechtungsgrund ist festgestellt"
      a.reasonLegallyRelevant,
    match a.statement.delivered.time with
    | some date => timely date
    | none => gap challengeClockSource "Zeitpunkt der Anfechtung ist der relativen und absoluten Grenze zugeordnet"]

inductive ChallengeFile where
  | challenged (entry : RefusalChallenge)
  | none (searched : Evidence)
  | unknown | disputed
  deriving Repr

def ChallengeFile.applies (r : ChallengeFile) (f : RefusalReview) (target : RefusalChallengeTarget) : Guard :=
  match r with
  | .challenged entry =>
    if entry.target == target then entry.applies f else .bottom
  | .none .yes => .bottom
  | .disputed | .none .disputed => fact challengeEffectsSource "Eine die ursprüngliche Stellung ändernde Anfechtung ist streitig" .disputed
  | _ => gap challengeEffectsSource "Der Aktenstand einer der konkreten Entscheidung zugeordneten Anfechtung ist vollständig geprüft"

def RefusalReview.finalRefusal (r : RefusalReview) (challenges : ChallengeFile) : Guard := .any [
  .all [r.originalRefusal,.deny (challenges.applies r .refusal)],
  .all [r.acceptance.byTime r.continuation.death.assessedAt,challenges.applies r .acceptance],
  .all [r.deemedAcceptance,challenges.applies r .missedDeadline]]

structure InheritedRefusalRight where
  current : RefusalReview
  successor : String
  successorEstate : String
  survivorDied : Event
  legallySucceededToThisRight : Evidence := .unknown
  originalRightUnexercisedAtDeath : Evidence := .unknown
  firstAfterRefusalOfSurvivorsEstate : Tick
  ownBoundaryEstablishedForThisSuccession : Evidence := .unknown
  quota : Rat
  preciseInheritedFractionProved : Evidence := .unknown
  statement : CourtDeclaration
  declaredFraction : Rat
  deriving Repr

def InheritedRefusalRight.entitled (r : InheritedRefusalRight) : Guard :=
  let c := r.current.continuation
  .all [
    .check "Nachlass des später verstorbenen Überlebenden und sein Rechtsnachfolger sind gesondert bezeichnet"
      (!r.successor.isEmpty && r.successor != c.death.survivor && r.successor != c.death.whoDied &&
        !r.successorEstate.isEmpty && r.successorEstate != c.death.estateId),
    r.survivorDied.byCutoff transferableSource "Der überlebende Ehegatte starb nach Anfall der Fortsetzungsstellung"
      c.death.assessedAt,
    (match c.death.died.time,r.survivorDied.time with
    | some first,some later => .check "Die zwei konkret bezeichneten Sterbefälle folgen aufeinander" (first < later)
    | _,_ => gap transferableSource "Die beiden konkret bezeichneten Todesfälle sind zeitlich zugeordnet"),
    fact transferableSource "Die bezeichnete Person ist hinsichtlich des konkreten noch bestehenden Ablehnungsrechts Rechtsnachfolger"
      r.legallySucceededToThisRight,
    fact transferableSource "Der bisher Berechtigte hat das übertragbare Recht vor seinem Tod nicht verbraucht"
      r.originalRightUnexercisedAtDeath,
    match r.survivorDied.time with
    | some death => .all [r.current.canRefuseAt death,
      if (r.current.alreadyRefused death).established && r.originalRightUnexercisedAtDeath == .yes then
        fact transferableSource "Fortbestehende Befugnis und schon wirksam ausgeübte Ablehnung widersprechen sich" .disputed
      else .top]
    | none => gap transferableSource "Die ursprüngliche Ablehnungsbefugnis ist zum späteren Todesfall geprüft"]

def InheritedRefusalRight.minimumBoundary (r : InheritedRefusalRight) : Guard := .all [
  r.entitled,
  fact durationSource "Die angegebene Mindestgrenze entspricht der Ausschlagungsfrist für den Nachlass des bisher Berechtigten"
    r.ownBoundaryEstablishedForThisSuccession,
  match r.survivorDied.time with
  | some death => .check "Die rechtlich ermittelte eigene Ausschlagungsfrist läuft erst nach dem späteren Todesfall ab"
      (death < r.firstAfterRefusalOfSurvivorsEstate)
  | none => gap durationSource "Die Mindestgrenze ist zum Todesfall des bisherigen Berechtigten zugeordnet"]

def InheritedRefusalRight.timely (r : InheritedRefusalRight) (date : Tick) : Guard := .all [
  r.entitled,
  .any [r.current.timely date,
    .all [r.minimumBoundary,.check "Das Verlangen wahrt die nachweislich fortwirkende Mindestfrist"
      (date < r.firstAfterRefusalOfSurvivorsEstate)]]]

def InheritedRefusalRight.fractionEffective (r : InheritedRefusalRight) : Guard :=
  let c := r.current.continuation
  .all [
    r.entitled,r.statement.bound c r.successor r.timely,
    fact inheritedPartialSource "Die genannte Quote entspricht dem Erbteil genau dieses Rechtsnachfolgers"
      r.preciseInheritedFractionProved,
    .check "Die Erklärung erfasst genau den proportionalen Anteil des Rechtsnachfolgers"
      (decide (0 < r.quota ∧ r.quota ≤ 1 ∧ r.declaredFraction = r.quota)),
    match r.survivorDied.time,r.statement.delivered.time with
    | some death,some received => .all [
      .check "Der Rechtsnachfolger handelte erst, nachdem das Recht auf ihn überging" (death < received),
      r.timely received]
    | _,_ => gap inheritedPartialSource "Zeitpunkt des Übergangs der Befugnis und der Ablehnungserklärung sind zugeordnet"]

def InheritedRefusalRight.rules (r : InheritedRefusalRight) : List (Branch String) :=
  let subject := r.successorEstate ++ " / " ++ r.successor
  [emit "fortbestehendes-ablehnungsrecht-ist-vererblich" subject
    "Die bezeichnete Person ist in die zum Tod noch bestehende Ablehnungsbefugnis entsprechend § 1952 Absatz 1 eingetreten."
    [proceduralSource,transferableSource] r.entitled r.survivorDied.time,
   emit "vererbtes-ablehnungsrecht-mindestens-bis-zur-eigenen-ausschlagungsgrenze" subject
    "Die Frist des eingetretenen Rechtsnachfolgers endet nicht vor der rechtlich zugeordneten Ausschlagungsfrist für den Nachlass des bisher Berechtigten."
    [proceduralSource,durationSource] r.minimumBoundary (some r.firstAfterRefusalOfSurvivorsEstate),
   emit "rechtsnachfolger-lehnt-recht-im-umfang-der-eigenen-erbquote-ab" subject
    "Bei mehrgliedriger Rechtsnachfolge wirkt die Ablehnung für den konkret der eigenen Erbquote entsprechenden Teil."
    [proceduralSource,inheritedPartialSource] r.fractionEffective r.statement.delivered.time]

structure PriorAct where
  estate : String
  formerRightHolder : String
  identifier : String
  occurred : Event
  belongsToProtectedProceeding : Evidence := .unknown
  otherwiseOperativeInPrivateLaw : Evidence := .unknown
  deriving Repr

inductive PriorActKind where
  | management (properlyConductedForAssetsInQuestion : Evidence)
  | disposition (couldNotBePostponedWithoutHarm : Evidence)
  | towardFormer (wasRequiredToBeDoneTowardThatPerson : Evidence)
  deriving Repr

def RefusalReview.recordedRefusalTime (r : RefusalReview) (challenges : ChallengeFile) : Option Tick :=
  if (r.finalRefusal challenges).established then
    match challenges with
    | .challenged challenge =>
      if (challenges.applies r .acceptance).established || (challenges.applies r .missedDeadline).established then
        challenge.statement.effectiveAt
      else match r.original with | .refusal statement _ => statement.effectiveAt | _ => none
    | _ => match r.original with | .refusal statement _ => statement.effectiveAt | _ => none
  else none

def PriorAct.base (a : PriorAct) (r : RefusalReview) (challenges : ChallengeFile) : Guard :=
  let c := r.continuation
  .all [
    r.finalRefusal challenges,
    .check "Die Handlung ist der konkreten Fortsetzungsstellung derselben zunächst berechtigten Person zugeordnet"
      (a.estate == c.death.estateId && a.formerRightHolder == c.death.survivor && !a.identifier.isEmpty),
    a.occurred.byCutoff proceduralSource "Die konkret bezeichnete Handlung wurde tatsächlich vorgenommen" c.death.assessedAt,
    fact proceduralSource "Die konkret bezeichnete Handlung betrifft genau das Vermögen und die ursprünglich ausgeübte Stellung"
      a.belongsToProtectedProceeding,
    match c.death.died.time,a.occurred.time,r.recordedRefusalTime challenges with
    | some death,some action,some election => .check "Die Handlung liegt zwischen dem ursprünglichen Anfall und der wirksamen Ablehnung"
        (death ≤ action && action < election)
    | _,_,_ => gap proceduralSource "Konkreter Anfall, Handlung und gesetzlich relevante Ablehnung sind zeitlich zugeordnet"]

def PriorAct.rule (a : PriorAct) (k : PriorActKind) (r : RefusalReview) (challenges : ChallengeFile) : Branch String :=
  let (key,source,outcome,condition) := match k with
    | .management proper => ("entsprechende-goa-beziehung-fuer-vorherige-geschaefte",interimManagementSource,
      "Für die konkret geschützte frühere Geschäftsbesorgung gelten die Regeln der Geschäftsführung ohne Auftrag entsprechend.",
      fact interimManagementSource "Die konkret bezeichnete Person besorgte gesetzlich erfasste Geschäfte für dieses Vermögen" proper)
    | .disposition urgent => ("unaufschiebbare-vorherige-verfuegung-trotz-ablehnung-wirksam",interimDispositionSource,
      "Die konkret bezeichnete unaufschiebbare Verfügung behält ihre Wirkung trotz der späteren Ablehnung.",
      .all [fact interimDispositionSource "Die konkret geprüfte Verfügung konnte für das betroffene Vermögen nicht schadlos verschoben werden" urgent,
        fact interimDispositionSource "Die Verfügung war nach ihren eigenen sonstigen Voraussetzungen wirksam" a.otherwiseOperativeInPrivateLaw])
    | .towardFormer required => ("vorheriges-rechtsgeschaeft-gegenueber-zunaechst-berechtigtem-bleibt-wirksam",interimTransactionSource,
      "Das bereits gegenüber der zunächst berechtigten Person vorzunehmende Geschäft bleibt trotz der späteren Ablehnung wirksam.",
      .all [fact interimTransactionSource "Rechtlich erforderlicher Adressat dieses konkreten Geschäfts war die zunächst berechtigte Person" required,
        fact interimTransactionSource "Die sonstigen Voraussetzungen dieses konkreten Rechtsgeschäfts sind erfüllt" a.otherwiseOperativeInPrivateLaw])
  emit key (a.estate ++ " / " ++ a.identifier) outcome [proceduralSource,source]
    (.all [a.base r challenges,condition]) a.occurred.time

structure ChallengeNotice where
  estate : String
  recipient : String
  benefitedFromOriginalRefusal : Evidence := .unknown
  deriving Repr

def ChallengeNotice.rule (r : ChallengeNotice) (f : RefusalReview) (challenges : ChallengeFile) : Branch String :=
  let d := f.continuation.death
  emit "nachlassgericht-soll-erfolgreiche-anfechtung-der-ablehnung-mitteilen" (r.estate ++ " / " ++ r.recipient)
    "Das Nachlassgericht soll der konkret infolge der ursprünglichen Ablehnung begünstigten Person die Anfechtung mitteilen."
    [proceduralSource,challengeNoticeSource]
    (.all [challenges.applies f .refusal,
      .check "Die bezeichnete andere Person gehört zur einschlägigen Nachlassangelegenheit"
        (r.estate == d.estateId && !r.recipient.isEmpty && r.recipient != d.survivor),
      fact challengeNoticeSource "Der bezeichneten Person fiel die entsprechende Rechtsposition infolge der ursprünglichen Ablehnung zu"
        r.benefitedFromOriginalRefusal]) (some d.assessedAt)

structure ChallengeInspection where
  estate : String
  requester : String
  asked : Event
  credibleLegalInterestInTheRecognizedProceeding : Evidence := .unknown
  deriving Repr

def ChallengeFile.recordedChallengeAgainstRefusal (r : ChallengeFile) (f : RefusalReview) (atTime : Tick) : Guard :=
  match r,f.original with
  | .challenged challenge,.refusal original _ =>
    let d := f.continuation.death
    if challenge.statement.estate != d.estateId || challenge.statement.person != d.survivor ||
        original.estate != d.estateId || original.person != d.survivor then
      gap challengeInspectionSource "Die eingereichte Anfechtung und die bezeichnete Ablehnung gehören zu diesem Nachlass"
    else .all [
      .check "Die im Gerichtsbestand eingegangene Erklärung bezeichnet die konkrete frühere Ablehnung als Ziel"
        (challenge.target == .refusal && !challenge.statement.court.isEmpty &&
          (original.effectiveAt == some challenge.targetAt || original.delivered.time == some challenge.targetAt)),
      documentedEvent challenge.statement.delivered challengeInspectionSource
        "Die konkrete Anfechtungserklärung liegt beim Gericht zur möglichen Einsicht vor" atTime]
  | .none .yes,_ => .bottom
  | _,_ => gap challengeInspectionSource "Die konkret eingereichte Anfechtung der Ablehnung ist in der Gerichtsakte festgestellt"

def ChallengeInspection.rule (r : ChallengeInspection) (f : RefusalReview) (challenges : ChallengeFile) : Branch String :=
  let d := f.continuation.death
  emit "einsicht-der-anfechtungserklaerung-bei-glaubhaftem-rechtlichem-interesse" (r.estate ++ " / " ++ r.requester)
    "Das Nachlassgericht hat bei glaubhaft gemachtem rechtlichen Interesse Einsicht in die zugeordnete Anfechtungserklärung zu gestatten."
    [proceduralSource,challengeInspectionSource]
    (.all [
      .check "Das Auskunftsbegehren bezieht sich auf die konkret zugeordnete Nachlassangelegenheit"
        (r.estate == d.estateId && !r.requester.isEmpty),
      r.asked.byCutoff challengeInspectionSource "Das konkrete Einsichtsverlangen ist beim Nachlassgericht bekannt"
        d.assessedAt,
      (match r.asked.time with
      | some time => challenges.recordedChallengeAgainstRefusal f time
      | none => gap challengeInspectionSource "Eingang der Anfechtungserklärung und Einsichtsverlangen sind zeitlich zugeordnet"),
      fact challengeInspectionSource "Das konkrete rechtliche Interesse an gerade dieser Erklärung ist glaubhaft gemacht"
        r.credibleLegalInterestInTheRecognizedProceeding]) r.asked.time

def RefusalReview.rules (r : RefusalReview) (challenges : ChallengeFile) : List (Branch String) :=
  let c := r.continuation
  let subject := c.death.estateId ++ " / " ++ c.death.survivor
  let time := some c.death.assessedAt
  let effective := r.finalRefusal challenges
  [emit "ueberlebender-ehegatte-kann-fortsetzung-ablehnen" subject
    "Der überlebende Ehegatte kann die für ihn vorgesehene konkrete Fortsetzung ablehnen, solange wirksame Annahme und maßgeblicher Fristablauf das Recht nicht ausschließen."
    [powerSource,acceptanceSource] r.canStillRefuse time,
   emit "ablehnung-des-ueberlebenden-nach-nachlassverfahren-wirksam" subject
    "Die konkrete Erklärung wahrt die entsprechenden Anforderungen an Form, Befugnis, Vollständigkeit und Frist."
    [proceduralSource,formSource,partialSource] r.originalRefusal time,
   emit "betreuererklaerung-mit-betreuungsgerichtlicher-genehmigung" subject
    "Für die konkrete Erklärung des Betreuers ist die Genehmigung des zuständigen Betreuungsgerichts belegt."
    [approvalSource] (match r.original with
      | .refusal statement _ => .all [c.initiallyProvided,statement.approval c,statement.approvalTimeForElection c r.clock.calendar r.timely]
      | .none .yes => .bottom
      | _ => gap approvalSource "Die konkrete Betreuererklärung und ihre Genehmigung sind geprüft")
    (match r.original with | .refusal statement _ => statement.effectiveAt | _ => none),
   emit "fortsetzungsstellung-gilt-nach-ablauf-als-angenommen" subject
    "Die Fortsetzungsstellung gilt nach fruchtlosem Ablauf der rechtlich ermittelten Erklärungsfrist als angenommen."
    [proceduralSource,deemedSource] r.deemedAcceptance time,
   emit "anfechtung-der-ablehnung-gilt-als-annahme" subject
    "Die wirksame Anfechtung der konkreten Ablehnung gilt im bezeichneten Fortsetzungsfall als Annahme."
    [proceduralSource,challengeEffectsSource] (challenges.applies r .refusal) time,
   emit "anfechtung-der-annahme-gilt-als-ablehnung" subject
    "Die wirksame Anfechtung der Annahme oder der Fristversäumnis gilt im bezeichneten Fortsetzungsfall als Ablehnung."
    [proceduralSource,challengeRefusalEffectSource,challengeExpirySource]
    (.any [challenges.applies r .acceptance,challenges.applies r .missedDeadline]) time,
   emit "wirksame-ablehnung-fuehrt-zur-erbrechtlichen-zuordnung-nach-1482" subject
    "Bei wirksamer Ablehnung gehört der Anteil des verstorbenen Ehegatten nach § 1482 zum Nachlass. Es gelten die allgemeinen erbrechtlichen Vorschriften."
    [consequenceSource,estateShareSource] (.all [c.initiallyProvided,effective]) c.death.died.time] ++ c.estateRules effective

end GermanLegalLean.BGB.ContinuedCommunityRefusal
