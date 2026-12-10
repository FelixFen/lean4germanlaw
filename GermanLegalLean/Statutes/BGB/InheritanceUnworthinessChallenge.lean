import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessGrounds
import GermanLegalLean.Statutes.BGB.TestamentaryAvoidance
import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAllocation
import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment

namespace GermanLegalLean.BGB.InheritanceUnworthinessChallenge

open Std.Internal (Rat)
open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open EstateInventory (Clock)
open PerformanceBreach (Occurrence)
open TestamentaryAvoidance.Period (Adjustments)

abbrev objectSource := "bgb.2340.1.1.challenge-targets-the-actual-acquisition-of-the-inheritance"
abbrev ordinarySource := "bgb.2340.2.1.challenge-admissible-only-after-devolution"
abbrev successiveSource := "bgb.2340.2.2.successor-heir-challenge-available-on-devolution-to-first-heir"
abbrev deadlineSource := "bgb.2340.3.1.deadlines-in-section-2082-govern-the-challenge"
abbrev advantageSource := "bgb.2341.1.actual-legal-advantage-confers-standing"
abbrev contingentSource := "bgb.2341.1.legal-advantage-conditional-on-elimination-of-another-confers-standing"
abbrev suitSource := "bgb.2342.1.1.challenge-by-raising-a-suit"
abbrev requestSource := "bgb.2342.1.2.suit-seeks-the-declaration-that-the-heir-is-unworthy"
abbrev finalSource := "bgb.2342.2.1.challenge-takes-effect-only-when-the-judgment-becomes-final"
abbrev forgivenessSource := "bgb.2343.1.forgiveness-precludes-the-challenge-for-the-identified-conduct"
abbrev relativeRule := "bgb.2082.1.1.one-year-period"
abbrev knowledgeRule := "bgb.2082.2.1.knowledge-starts-period"
abbrev adjustmentRule := "bgb.2082.2.2.corresponding-suspension-and-minimum-periods"
abbrev absoluteRule := "bgb.2082.3.1.thirty-years-after-inheritance-opening"

inductive RightIdentification where
  | inheritance
  | legacy (scope : TestamentaryLegacyAllocation.ScopeKey)
  | compulsory (reference : ClaimReleaseAndAssignment.ClaimRef)
  deriving BEq, Repr

structure Scope where
  matter : InheritanceUnworthinessGrounds.Key
  right : String
  cause : String
  identifiedRight : RightIdentification := .inheritance
  deriving BEq, Repr

def scopeOf (r : InheritanceUnworthinessGrounds.Review) (right : String) : Scope :=
  ⟨r.matter.key,right,r.grounding.conduct.occurrence.name,.inheritance⟩

def sameEventAgrees (a b : Occurrence) (source : String) : Guard :=
  if a.name == b.name && a.established == .yes && b.established == .yes && a.atTime != b.atTime then
    fact source "Die dem selben Vorgang zugeordnete Ereigniskennung trägt zwei bestätigte Zeitpunkte" .disputed
  else .top

structure Devolution where
  scope : Scope
  holder : String
  title : String
  event : Occurrence
  legallyReachedThisHeirInThisScope : Evidence := .unknown
  deriving Repr

def Devolution.bound (d : Devolution) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) (source : String) : Guard := .all [
  m.bound source,
  .check "Konkreter Erbschaftsanfall, Erbenstellung und Rechtsgrund gehören exakt zu diesem Erbfall und Ausschnitt"
    (d.scope == scope && d.scope.matter == m.key && !d.holder.isEmpty && d.holder != m.estate.decedent &&
      !d.title.isEmpty && !d.event.name.isEmpty),
  d.event.observed m.estate.asOf "Identifizierter Anfall der Erbschaft" [source],
  (if d.event.name == m.opening.name && d.event.atTime != m.opening.atTime && d.event.established == .yes && m.opening.established == .yes then
     fact source "Ein und derselbe belegte Anfall beziehungsweise Erbfall weist widersprüchliche Zeiten auf" .disputed
   else .check "Der konkret festgestellte Anfall liegt beim oder nach dem Erbfall" (m.opening.atTime ≤ d.event.atTime)),
  fact source "Die Erbschaft in genau diesem Umfang ist der bezeichneten Person rechtlich angefallen" d.legallyReachedThisHeirInThisScope]

inductive Position where
  | first (devolution : Devolution)
  | successive (devolutionToTheFirstHeir : Devolution) (futureTitle : String)
      (sameOrderedSubsequentSuccessionForThisAccused : Evidence)
  | unknown | disputed
  deriving Repr

def Position.basis (p : Position) : Option Occurrence :=
  match p with
  | .first d | .successive d .. => some d.event
  | _ => none

def Position.bound (p : Position) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) : Guard :=
  match p with
  | .first d => .all [d.bound scope m ordinarySource,
      .check "Der konkret beanstandete Erbschaftsanfall ist der Person, gegen die sich die Anfechtung richtet, zugeordnet"
        (d.holder == m.affectedPerson)]
  | .successive d future proved => .all [d.bound scope m successiveSource,
      .check "Vorerbe und konkret angerufene Nacherbeneinsetzung sind eigenständig bezeichnet" (d.holder != m.affectedPerson && !future.isEmpty),
      fact successiveSource "Erbschaftsanfall beim konkret bezeichneten Vorerben und gerade diese Nacherbeneinsetzung sind rechtlich dieselbe gestufte Berufung"
        proved]
  | .unknown => gap objectSource "Betroffener Erwerb oder im Nacherbenfall maßgeblicher Vorerbfall ist bestimmt"
  | .disputed => fact objectSource "Konkreter Erbschaftsanfall oder gestufte Berufung ist streitig" .disputed

def Position.reachable (p : Position) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) (act : Occurrence) : Guard :=
  .all [p.bound scope m,act.observed m.estate.asOf "Tatsächlich vorgenommene Anfechtung" [objectSource],
    match p with
    | .first d => strictlyBefore d.event act ordinarySource "Die Erbschaft fällt der bezeichneten Person vor der tatsächlichen Anfechtung an"
    | .successive d .. =>
      if d.event.name == act.name && d.event.established == .yes && act.established == .yes then
        fact successiveSource "Anfall des bezeichneten Vorerben und tatsächliche Anfechtung stehen unter derselben Ereigniskennung" .disputed
      else .check "Die tatsächliche Anfechtung gegenüber dem Nacherben liegt bei oder nach dem Anfall beim Vorerben"
        (d.event.atTime ≤ act.atTime)
    | _ => gap objectSource "Nachgewiesener Erbschaftsanfall und tatsächliche Anfechtung sind zeitlich einander zugeordnet"]

inductive Benefit where
  | accruesRight (identifiedRight : String) (legallyWouldAccrue : Evidence)
  | largerShare (beforeRemoval afterRemoval : Rat) (legallyVerifiedForThisCounterfactual : Evidence)
  | differentLegalBenefit (identifiedEffect : String) (legallyImprovesThisPersonsPosition : Evidence)
  | noLegalBenefit | unknown | disputed
  deriving Repr

def Benefit.legallyImproves (b : Benefit) (source : String) : Guard := match b with
  | .accruesRight identity e => .all [
      .check "Der konkret zusätzlich erlangbare Vermögens- oder Beteiligungsgegenstand ist bezeichnet" !identity.isEmpty,
      fact source "Der bisher fehlende Erbteil oder Anspruch käme der bezeichneten Person in diesem Vergleich konkret zugute" e]
  | .largerShare old new e => .all [
      .check "Der konkret ermittelte Vergleich ergibt gegenüber dem Ausgangsbestand einen größeren rechtlichen Anteil"
        (0 ≤ old && old < new && new ≤ 1),
      fact source "Die Vergleichsquoten sind für denselben Fall und dieselbe Person rechtlich bestätigt" e]
  | .differentLegalBenefit label e => .all [
      .check "Der sonstige konkrete Rechtsvorteil ist für diese Person beschrieben" !label.isEmpty,
      fact source "Der benannte Wegfall verbessert die Rechtsstellung dieser Person im konkret erfassten Umfang" e]
  | .noLegalBenefit => .bottom
  | .unknown => gap source "Konkreter Rechtsvorteil nach Wegfall der betroffenen Person ist im Vergleich bestimmt"
  | .disputed => fact source "Rechtlicher Vorteil dieses Anfechtenden im konkret geprüften Modell ist streitig" .disputed

inductive Advantage where
  | directly (afterRemoval : Benefit)
  | subjectToRemovalOfAnother (another : String) (removalAssignedToSameSuccession : Evidence) (afterBothRemoved : Benefit)
  | unknown | disputed
  deriving Repr

def Advantage.conditional : Advantage → Bool
  | .subjectToRemovalOfAnother .. => true
  | _ => false

structure Standing where
  scope : Scope
  person : String
  benefit : Advantage
  deriving Repr

def Standing.applies (s : Standing) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) : Guard :=
  let source := if s.benefit.conditional then contingentSource else advantageSource
  .all [m.bound source,
    .check "Der Anfechtende und sein hypothetischer Vorteil gehören zur konkreten Erwerbsposition und Verfehlung"
      (s.scope == scope && scope.matter == m.key && !s.person.isEmpty && s.person != m.affectedPerson && s.person != m.estate.decedent),
    match s.benefit with
    | .directly b => b.legallyImproves source
    | .subjectToRemovalOfAnother other linked b => .all [
        .check "Die im bedingten Vergleich zusätzlich wegfallende Person ist konkret und von Anfechtendem und betroffenem Erben verschieden"
          (!other.isEmpty && other != m.affectedPerson && other != s.person && other != m.estate.decedent),
        fact source "Der hypothetische Wegfall dieser anderen Person betrifft dieselbe konkret geprüfte rechtliche Erwerbsposition" linked,
        b.legallyImproves source]
    | .unknown => gap source "Konkreter unmittelbarer oder bedingter Rechtsvorteil für den Anfechtenden ist festgestellt"
    | .disputed => fact source "Die rechtlich erhebliche Verbesserung für den konkret Anfechtenden ist streitig" .disputed]

structure Forgiveness where
  scope : Scope
  testator : String
  person : String
  event : Occurrence
  legallyForgivenForThisConduct : Evidence := .unknown
  deriving Repr

def Forgiveness.applies (f : Forgiveness) (scope : Scope) (r : InheritanceUnworthinessGrounds.Review) : Guard :=
  let m := r.matter
  let wrong := r.grounding.conduct.occurrence
  if f.scope != scope || f.testator != m.estate.decedent || f.person != m.affectedPerson then
    gap forgivenessSource "Verzeihung ist derselben Verfehlung, Person und konkreten Rechtsposition zugeordnet"
  else .all [
    .check "Die konkret beurteilte rechtliche Verzeihung ist bezeichnet" !f.event.name.isEmpty,
    f.event.observed m.estate.asOf "Verzeihung durch den Erblasser" [forgivenessSource],
    strictlyBefore wrong f.event forgivenessSource "Verzeihung folgt auf das konkret vorgeworfene Verhalten",
    strictlyBefore f.event m.opening forgivenessSource "Der Erblasser verzieh noch zu Lebzeiten",
    fact forgivenessSource "Gerade der Erblasser hat der bezeichneten Person dieses konkrete Verhalten rechtlich verziehen"
      f.legallyForgivenForThisConduct]

inductive ForgivenessFile where
  | recorded (f : Forgiveness)
  | noneThroughOpening (scope : Scope) (opening : String) (completelyReviewedForTheGround : Evidence)
  | unknown | disputed
  deriving Repr

def ForgivenessFile.forgiven (f : ForgivenessFile) (scope : Scope) (r : InheritanceUnworthinessGrounds.Review) : Guard :=
  match f with
  | .recorded record => record.applies scope r
  | .noneThroughOpening judged event e =>
    if judged == scope && judged.matter == r.matter.key && event == r.matter.opening.name then
      match e with
      | .yes => .bottom
      | .disputed => fact forgivenessSource "Ausschluss einer konkret passenden Verzeihung ist streitig" .disputed
      | _ => gap forgivenessSource "Die Möglichkeit wirksamer Verzeihung ist per Erbfall für genau diese Verfehlung geprüft"
    else gap forgivenessSource "Der Verzeihungsbefund betrifft dieselbe Verfehlung bis zu genau diesem Erbfall"
  | .unknown => gap forgivenessSource "Die rechtliche Verzeihung der konkreten Verfehlung ist geprüft"
  | .disputed => fact forgivenessSource "Die konkrete Verzeihung ist streitig" .disputed

def ForgivenessFile.challengeAllowed (f : ForgivenessFile) (scope : Scope) (r : InheritanceUnworthinessGrounds.Review) : Guard :=
  match f with
  | .recorded _ =>
    let finding := f.forgiven scope r
    if finding.established then .bottom
    else if finding.gaps.any (·.evidence == .disputed) then .deny finding
    else gap forgivenessSource "Bis zum Erbfall ist jeder nach dem Gesetz einschlägige Verzeihungsvorgang in diesem konkreten Umfang geprüft"
  | _ => .deny (f.forgiven scope r)

structure Knowledge where
  scope : Scope
  learner : String
  learned : Occurrence
  firstLegallySufficientKnowledge : Evidence := .unknown
  statutoryClockStartsAtAvailabilityForEarlierKnowledge : Evidence := .unknown
  deriving Repr

structure Period where
  scope : Scope
  knowledge : Knowledge
  ordinaryEnd : Clock
  adjustments : Adjustments := {}
  absoluteEnd : Clock := {}
  deriving Repr

def Period.knows (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) : Guard := .all [
  .check "Fristakte, Person, konkrete Verfehlung und betroffene Position sind einander zugeordnet"
    (f.scope == s.scope && f.knowledge.scope == s.scope && f.knowledge.learner == s.person &&
      !f.knowledge.learned.name.isEmpty),
  f.knowledge.learned.observed r.matter.estate.asOf "Zeitpunkt der konkreten Kenntnis" [knowledgeRule],
  sameEventAgrees f.knowledge.learned r.grounding.conduct.occurrence knowledgeRule,
  sameEventAgrees f.knowledge.learned r.matter.opening knowledgeRule,
  .check "Die Kenntnis dieses festgestellten Grundes liegt nicht vor seiner Verwirklichung"
    (r.grounding.conduct.occurrence.atTime ≤ f.knowledge.learned.atTime),
  fact knowledgeRule "Der konkret bewertete Zeitpunkt ist die erste rechtlich hinreichende Kenntnis dieses Anfechtenden"
    f.knowledge.firstLegallySufficientKnowledge]

def Period.annualStart (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) (available : Occurrence) : Option Tick :=
  if !(f.knows r s).established || available.established != .yes then none
  else if f.knowledge.learned.atTime < available.atTime then
    if f.knowledge.statutoryClockStartsAtAvailabilityForEarlierKnowledge == .yes then some available.atTime else none
  else some f.knowledge.learned.atTime

def Period.annualEnd (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) (available : Occurrence) : Option Tick := do
  let start ← f.annualStart r s available
  let endBeforeChanges ← f.ordinaryEnd.boundary start
  if f.adjustments.ordinary.established then some endBeforeChanges
  else if f.adjustments.hasEffect.established && f.adjustments.determinationComplete == .yes then
    let endAfterChanges ← f.adjustments.reportedEnd.boundary start
    if endBeforeChanges ≤ endAfterChanges then some endAfterChanges else none
  else none

def Period.uncontestedClock (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) (available : Occurrence) : Guard :=
  let shorter := (f.annualStart r s available).any (fun begins =>
    (f.ordinaryEnd.boundary begins).any (fun original =>
      (f.adjustments.reportedEnd.boundary begins).any (· < original)))
  if shorter || [f.ordinaryEnd.certified,f.adjustments.determinationComplete,f.adjustments.reportedEnd.certified,
    f.adjustments.forceMajeure,f.adjustments.capacityMinimum,f.adjustments.estateMinimum].contains .disputed then
    fact adjustmentRule "Der konkret maßgebliche Fristbefund enthält eine ausdrückliche Streitigkeit oder unzulässig verkürzte Anschlussfrist" .disputed
  else .top

def Period.beforeAnnual (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) (available : Occurrence) (t : Tick) : Guard :=
  let refs := [relativeRule,knowledgeRule,adjustmentRule]
  .all [
    f.knows r s,f.uncontestedClock r s available,
    sameEventAgrees f.knowledge.learned available knowledgeRule,
    if ((f.annualStart r s available).bind (f.ordinaryEnd.boundary ·)).any (t < ·) then
      .fact "Die geprüfte Prozesshandlung liegt vor dem frühestmöglichen belegten Ende der Jahresfrist" .yes refs
    else match f.annualEnd r s available with
      | some cutoff => .fact (s!"Die geprüfte Prozesshandlung liegt vor der gesetzlichen ersten Zeitmarke nach der Jahresfrist t={cutoff}")
          (if t < cutoff then .yes else .no) refs
      | none => .fact "Der rechtlich bestimmte Beginn, die Jahresgrenze und etwaige einschlägige Fristanpassungen sind vollständig zugeordnet"
          .unknown refs]

def Period.beforeAbsolute (f : Period) (r : InheritanceUnworthinessGrounds.Review) (t : Tick) : Guard :=
  let refs := [absoluteRule]
  .all [f.absoluteEnd.explained r.matter.opening.atTime "Dreißigjahresgrenze ab dem identifizierten Erbfall" refs,
    match f.absoluteEnd.boundary r.matter.opening.atTime with
    | some cutoff => .fact s!"Der Vorgang liegt vor der absoluten Ausschlussgrenze t={cutoff}" (if t < cutoff then .yes else .no) refs
    | none => gap absoluteRule "Die absolute kalendarisch bestimmte Grenze seit genau diesem Erbfall liegt vor"]

def Period.timely (f : Period) (r : InheritanceUnworthinessGrounds.Review) (s : Standing) (available : Occurrence) (t : Tick) : Guard := .all [
  .check "Kalenderakte betrifft tatsächlich dieselbe Verfehlung und die geprüfte erbrechtliche Position"
    (f.scope == s.scope && s.scope.matter == r.matter.key && s.scope.cause == r.grounding.conduct.occurrence.name),
  f.beforeAnnual r s available t,f.beforeAbsolute r t]

inductive Petition where
  | declareHeirUnworthy | merelyClarifyFacts | other | unknown | disputed
  deriving Repr

def Petition.fits : Petition → Guard
  | .declareHeirUnworthy => .top
  | .merelyClarifyFacts | .other => .bottom
  | .unknown => gap requestSource "Der Klageantrag ist auf die Erklärung der Erbunwürdigkeit dieses Erben gerichtet"
  | .disputed => fact requestSource "Konkreter Klageantrag und sein Ausschnitt sind streitig" .disputed

structure Suit where
  scope : Scope
  plaintiff : String
  defendant : String
  court : String
  caseNumber : String
  claimDocument : String
  filed : Occurrence
  served : Occurrence
  petition : Petition
  legallyFiledWithCourt : Evidence := .unknown
  serviceAndProceduralEffectOfThisSuit : Evidence := .unknown
  deriving Repr

def Suit.identified (s : Suit) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) (person : String) (source : String) : Guard :=
  .all [m.bound source,
    .check "Gericht, Kläger, Beklagter, Klageschrift und der genau angegriffene Erbschaftserwerb gehören zum identifizierten Fall"
      (s.scope == scope && s.scope.matter == m.key && !s.plaintiff.isEmpty && s.plaintiff == person && s.defendant == m.affectedPerson &&
       s.plaintiff != s.defendant && !s.court.isEmpty && !s.caseNumber.isEmpty && !s.claimDocument.isEmpty)]

def Suit.entered (s : Suit) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) (person : String) : Guard := .all [
  s.identified scope m person suitSource,
  .check "Die Einreichung gerade dieser Klageschrift ist als Vorgang bezeichnet" !s.filed.name.isEmpty,
  s.filed.observed m.estate.asOf "Eingang der konkret bezeichneten Klage" [suitSource],
  sameEventAgrees s.filed m.opening suitSource,
  fact suitSource "Die bezeichnete Klageschrift ist beim zuständigen Gericht rechtlich eingereicht" s.legallyFiledWithCourt]

def Suit.raised (s : Suit) (scope : Scope) (m : InheritanceUnworthinessGrounds.Matter) (person : String) : Guard := .all [
  s.entered scope m person,s.petition.fits,
  .check "Zustellung genau dieser Klage ist identifiziert" !s.served.name.isEmpty,
  s.served.observed m.estate.asOf "Tatsächliche rechtlich erhebliche Zustellung gerade dieser Klageschrift" [suitSource],
  sameEventAgrees s.served m.opening suitSource,
  strictlyBefore s.filed s.served suitSource "Einreichung und spätere wirksame Klageerhebung sind für dieselbe Klage belegt",
  fact suitSource "Zustellung und Wirksamwerden genau dieser Anfechtungsklage sind prozessrechtlich festgestellt"
    s.serviceAndProceduralEffectOfThisSuit]

inductive DateOfProcedureForDeadline where
  | service
  | filingUnder167 (caseNumber filing service : String) (theQualifiedServiceOccurredSoonEnough : Evidence)
  | unknown | disputed
  deriving Repr

def DateOfProcedureForDeadline.binding (p : DateOfProcedureForDeadline) (s : Suit) : Guard :=
  match p with
  | .service => .top
  | .filingUnder167 n f d e => .all [
      .check "Fristwirkung der demnächst erfolgten Zustellung ist genau der identifizierten Klage und ihren beiden Vorgängen zugeordnet"
        (n == s.caseNumber && f == s.filed.name && d == s.served.name),
      fact deadlineSource "Die zugeordnete Zustellung ist für diese Ausschlussfrist prozessrechtlich demnächst erfolgt und wirkt nach § 167 ZPO auf den Eingang zurück"
        e]
  | .unknown => gap deadlineSource "Maßgeblicher Zeitpunkt der Klage für die Frist ist bestimmt"
  | .disputed => fact deadlineSource "Ansatz der an die Zustellung oder Einreichung gebundenen Fristwirkung ist streitig" .disputed

def DateOfProcedureForDeadline.time (p : DateOfProcedureForDeadline) (s : Suit) : Option Tick :=
  if !(p.binding s).established then none else
    match p with
    | .service => some s.served.atTime
    | .filingUnder167 .. => some s.filed.atTime
    | _ => none

structure Judgment where
  scope : Scope
  caseNumber : String
  court : String
  complaint : String
  decided : Occurrence
  final : Occurrence
  declaresThatThisHeirIsUnworthy : Evidence := .unknown
  finalInThisExactScope : Evidence := .unknown
  fromTransferredOrAppellateProceeding : Evidence := .unknown
  deriving Repr

def Judgment.declared (j : Judgment) (s : Suit) (m : InheritanceUnworthinessGrounds.Matter) : Guard := .all [
  s.raised j.scope m s.plaintiff,
  .check "Urteil und Klage betreffen denselben Anspruchsgegner, denselben angegriffenen Erwerb und dasselbe Verfahren"
    (j.scope == s.scope && j.complaint == s.claimDocument && !j.decided.name.isEmpty &&
      !j.caseNumber.isEmpty && !j.court.isEmpty),
  (if j.caseNumber == s.caseNumber && j.court == s.court then .top
   else fact finalSource "Das von einem anderen Gericht oder unter anderem Aktenzeichen erlassene Urteil ist gerade dieser Anfechtungsklage prozessrechtlich zugeordnet"
     j.fromTransferredOrAppellateProceeding),
  j.decided.observed m.estate.asOf "Urteil in gerade dieser Anfechtungsklage" [finalSource],
  sameEventAgrees j.decided m.opening finalSource,
  strictlyBefore s.served j.decided finalSource "Die Erklärung der Erbunwürdigkeit folgt der tatsächlich erhobenen Klage",
  strictlyBefore s.filed j.decided finalSource "Einreichung und Entscheidung sind voneinander verschiedene Vorgänge",
  fact finalSource "Das identifizierte Urteil erklärt den genau bezeichneten Erben für erbunwürdig"
    j.declaresThatThisHeirIsUnworthy]

def Judgment.operative (j : Judgment) (s : Suit) (m : InheritanceUnworthinessGrounds.Matter) : Guard := .all [
  j.declared s m,
  .check "Rechtskraft des konkret zugeordneten Urteils ist als Ereignis bezeichnet" !j.final.name.isEmpty,
  j.final.observed m.estate.asOf "Rechtskraft des Urteils gerade über die Erbunwürdigkeit" [finalSource],
  sameEventAgrees j.final m.opening finalSource,
  strictlyBefore s.served j.final finalSource "Klageerhebung und Rechtskraft des Urteils sind gesondert eingeordnet",
  strictlyBefore s.filed j.final finalSource "Klageeingang und Rechtskraft des Urteils sind verschiedenen Vorgängen zugeordnet",
  if j.decided.name == j.final.name && j.decided.atTime == j.final.atTime then .top
    else strictlyBefore j.decided j.final finalSource "Das konkrete Urteil ist vor seiner Rechtskraft ergangen",
  fact finalSource "Die maßgebliche Erklärung der Erbunwürdigkeit ist im genau geprüften Umfang rechtskräftig geworden"
    j.finalInThisExactScope]

structure Review where
  wrong : InheritanceUnworthinessGrounds.Review
  position : Position
  scope : Scope
  standing : Standing
  forgiveness : ForgivenessFile
  suit : Suit
  period : Period
  deadlineDate : DateOfProcedureForDeadline := .service
  judgment : Option Judgment := none
  deriving Repr

def Review.bound (r : Review) : Guard := .all [r.wrong.matter.bound objectSource,
  .check "Die Anfechtung bezieht sich auf genau den bezeichneten Erbschaftserwerb und die betrachtete Verfehlung"
    (r.scope == scopeOf r.wrong r.scope.right && !r.scope.right.isEmpty),
  r.position.bound r.scope r.wrong.matter]

def Review.timely (r : Review) : Guard := .all [
  r.bound,r.suit.raised r.scope r.wrong.matter r.standing.person,r.deadlineDate.binding r.suit,
  .check "Die auf die Klägerperson bezogene Kalenderakte gehört genau zum angefochtenen Erbschaftserwerb"
    (r.standing.scope == r.scope && r.period.scope == r.scope),
  sameEventAgrees r.period.knowledge.learned r.suit.filed deadlineSource,
  sameEventAgrees r.period.knowledge.learned r.suit.served deadlineSource,
  match r.position.basis,r.deadlineDate.time r.suit with
  | some acquired,some time => r.period.timely r.wrong r.standing acquired time
  | _,_ => gap deadlineSource "Beginn und tatsächlicher oder rückbezogener Klagezeitpunkt sind für die Frist konkret bestimmt"]

def Review.available (r : Review) : Guard := .all [r.bound,r.wrong.qualified,
  r.position.reachable r.scope r.wrong.matter r.suit.served,
  strictlyBefore r.wrong.grounding.conduct.occurrence r.suit.served objectSource
    "Der genau angeführte Unwürdigkeitsgrund ist bei der darauf gestützten Klageerhebung bereits verwirklicht",
  r.standing.applies r.scope r.wrong.matter,r.forgiveness.challengeAllowed r.scope r.wrong,r.timely]

def Review.operativeJudgment (r : Review) : Guard := .all [r.bound,
  match r.judgment with
  | some j => .all [
    .check "Das letztlich maßgebliche Urteil betrifft genau den hier untersuchten Erbschaftserwerb und seinen Grund" (j.scope == r.scope),
    j.operative r.suit r.wrong.matter]
  | none => gap finalSource "Ein für dieses Verfahren verbindliches rechtskräftiges Urteil ist erfasst"]

def Review.findings (r : Review) : List (Branch String) :=
  let subject := r.wrong.matter.subject ++ " · " ++ r.scope.right ++ " · " ++ r.scope.cause
  let relevantRoute := match r.position with | .successive .. => successiveSource | _ => ordinarySource
  let standingRoute := if r.standing.benefit.conditional then contingentSource else advantageSource
  let courtMatter := subject ++ " · " ++ r.suit.caseNumber
  let forgiven := r.forgiveness.forgiven r.scope r.wrong
  let finality := r.operativeJudgment
  [emit "2340-objection-challenges-this-inheritance-acquisition" subject
    "Der Anfechtungsgegenstand ist genau der identifizierte Erbschaftserwerb."
    objectSource r.bound (r.position.basis.map (·.atTime)),
   emit "2340-challenge-may-follow-the-relevant-confirmed-devolution" subject
    "Für diesen Erbschaftserwerb ist der gesetzlich maßgebliche Anfall beim betroffenen Erben oder beim Vorerben erreicht."
    relevantRoute (.all [r.suit.raised r.scope r.wrong.matter r.standing.person,
      r.position.reachable r.scope r.wrong.matter r.suit.served]) (some r.suit.served.atTime),
   emit "2340-challenge-within-the-both-statutory-periods" courtMatter
    "Die konkret zugeordnete Klage wahrt nach § 2082 die relative und die absolute Grenze im dafür maßgeblichen Zeitpunkt."
    deadlineSource r.timely (r.deadlineDate.time r.suit),
   emit "2341-this-person-has-standing-on-a-specific-counterfactual-advantage" (subject ++ " · " ++ r.standing.person)
    "Der genau bezeichnete Anfechtende hätte im konkret geprüften Wegfallsvergleich den festgestellten rechtlichen Vorteil."
    standingRoute (r.standing.applies r.scope r.wrong.matter) none,
   emit "2342-suit-filed-is-a-separately-documented-event" courtMatter
    "Die konkret bezeichnete Klage wurde beim zuständigen Gericht eingereicht."
    suitSource (r.suit.entered r.scope r.wrong.matter r.standing.person) (some r.suit.filed.atTime),
   emit "2342-proper-suit-raised-in-this-proceeding" courtMatter
    "Die auf Erklärung der Erbunwürdigkeit gerichtete Anfechtungsklage wurde dem konkret Betroffenen im geprüften Verfahren rechtlich wirksam zugestellt."
    suitSource (r.suit.raised r.scope r.wrong.matter r.standing.person) (some r.suit.served.atTime),
   emit "2342-suit-seeks-declaration-of-unworthiness-for-this-heir" courtMatter
    "Der Klageantrag richtet sich auf die Erklärung der Erbunwürdigkeit für den bezeichneten Erbschaftserwerb."
    requestSource (.all [r.suit.identified r.scope r.wrong.matter r.standing.person requestSource,r.suit.petition.fits]) (some r.suit.filed.atTime),
   emit "2342-operative-final-judgment-on-unworthiness" courtMatter
    "Die Anfechtung wirkt im gerichtlich entschiedenen Umfang ab Rechtskraft des konkret zugeordneten Urteils."
    finalSource finality (r.judgment.map (·.final.atTime)),
   emit "2343-forgiveness-precludes-challenge-for-this-conduct" subject
    "Die im konkreten Umfang festgestellte Verzeihung durch den Erblasser schließt die Anfechtung wegen dieses Verhaltens aus."
    forgivenessSource forgiven none,
   emit "2340-substantive-and-procedural-challenge-requirements-present" courtMatter
    "Für die konkret bezeichnete Anfechtung sind der materielle Grund, die erforderliche Erbenstellung, Berechtigung, Fristwahrung und das Fehlen einschlägiger Verzeihung belegt."
    objectSource r.available (some r.suit.served.atTime),
   emit "2343-separate-final-judgment-and-proved-forgiveness" courtMatter
    "Die Akte weist unabhängig voneinander ein rechtskräftiges Urteil und Verzeihung desselben Verhaltens aus. Das Urteil und die Grundlage der Anfechtung sind getrennt zu beurteilen."
    forgivenessSource (if finality.established && forgiven.established then
      fact forgivenessSource "Die gerichtliche Wirkung und die sachlich entgegenstehende Verzeihung sind gesondert belegt" .disputed
      else .bottom) none]

namespace Examples

open Std.Internal (mkRat)
open InheritanceUnworthinessGrounds.Examples (deceptionCase matter)

def scope : Scope := scopeOf deceptionCase "Erbanfall aus der konkreten Erbeinsetzung K17"
def acquisition : Devolution := ⟨scope,matter.affectedPerson,"Erbeinsetzung K17",matter.opening,.yes⟩
private def earlierHeir := "Konrad"
private def asSuccessor : Position := .successive {acquisition with holder := earlierHeir} "Nacherbeneinsetzung C5" .yes
private def differentInitialAcquisition : Position := .successive {acquisition with scope.right := "Anderer Erbanfall"}
  "Nacherbeneinsetzung C5" .yes

def standing : Standing := ⟨scope,"Mara",.directly (.accruesRight "Gesetzlicher Erbteil nach Wegfall" .yes)⟩
private def contingent : Standing := ⟨scope,"Doris",.subjectToRemovalOfAnother "Reiner" .yes
  (.largerShare (mkRat 1 4) (mkRat 1 2) .yes)⟩
private def ideal : Standing := {standing with benefit := .directly .noLegalBenefit}
private def unknownStanding : Standing := {standing with benefit := .unknown}

def known : Knowledge := ⟨scope,standing.person,⟨"Gesicherte Kenntnis X1",196,.yes⟩,.yes,.unknown⟩
def period : Period := ⟨scope,known,⟨some 196,some 300,.yes⟩,⟨.no,.no,.no,.yes,{}⟩,⟨some 160,some 14500,.yes⟩⟩
private def laterYearAdjustment : Period := {
  period with adjustments := ⟨.yes,.no,.no,.yes,⟨some 196,some 335,.yes⟩⟩}
private def oldKnowledge : Period := {period with knowledge.learned.atTime := 137,ordinaryEnd.start := some 160}
private def earlierAppraised : Period := {oldKnowledge with knowledge.statutoryClockStartsAtAvailabilityForEarlierKnowledge := .yes}

def lawsuit : Suit := ⟨scope,standing.person,matter.affectedPerson,"Landgericht Brückenkreis","Klageakte K63",
  "Anfechtungsklage A29",⟨"Eingang A30",233,.yes⟩,⟨"Zustellung A97",255,.yes⟩,.declareHeirUnworthy,.yes,.yes⟩
private def lateService : Suit := {lawsuit with served.atTime := 304}
private def civilRefused : Suit := {lawsuit with petition := .merelyClarifyFacts}
private def foreignPeriod : Period := {period with scope.right := "Anders gelagerter Erwerb"}
private def earlySuit : Suit := {lawsuit with filed.atTime := 147,served.atTime := 151}
private def relationBack : DateOfProcedureForDeadline := .filingUnder167 lawsuit.caseNumber lawsuit.filed.name lawsuit.served.name .yes
private def unrelatedRelationBack : DateOfProcedureForDeadline := .filingUnder167 "Fremdes Gerichtsverfahren" lawsuit.filed.name lawsuit.served.name .yes

def conviction : Judgment := ⟨scope,lawsuit.caseNumber,lawsuit.court,lawsuit.claimDocument,
  ⟨"Urteil U252",281,.yes⟩,⟨"Rechtskraft R63",329,.yes⟩,.yes,.yes,.unknown⟩
private def prematureFinality : Judgment := {conviction with final.atTime := 279}
private def appealJudgment : Judgment := {
  conviction with
  court := "Oberlandesgericht S41"
  caseNumber := "Berufungsurteil B38"
  fromTransferredOrAppellateProceeding := .yes }
private def incompatibleFinality : Judgment := {conviction with final.name := lawsuit.filed.name}
private def noForgiveness : ForgivenessFile := .noneThroughOpening scope matter.opening.name .yes
private def forgiven : ForgivenessFile := .recorded ⟨scope,matter.estate.decedent,matter.affectedPerson,
  ⟨"Festgestellte Verzeihung V29",125,.yes⟩,.yes⟩
private def otherForgiven : ForgivenessFile := .recorded ⟨{scope with cause := "Ein anderes Verhalten"},
  matter.estate.decedent,matter.affectedPerson,⟨"Andere Verzeihung V30",124,.yes⟩,.yes⟩

def ordinary : Review := ⟨deceptionCase,.first acquisition,scope,standing,noForgiveness,lawsuit,period,.service,some conviction⟩
private def forgivenBeforeJudgment : Review := {ordinary with forgiveness := forgiven}
private def unknownExtension := {period with adjustments.forceMajeure := .unknown}
private def disputedExtension := {period with adjustments.forceMajeure := .disputed}
private def corroborationReusesService := {period with knowledge.learned.name := lawsuit.served.name}
private def purportedService := {lawsuit with served.established := .no}
private def laterGround : InheritanceUnworthinessGrounds.Review :=
  let base := InheritanceUnworthinessGrounds.Examples.documents
  match base.grounding with
  | .criminalDocumentAct c details => {base with grounding := .criminalDocumentAct {c with occurrence.atTime := 286} details}
  | _ => base
private def filedBeforeIndependentGround : Review :=
  let attached := scopeOf laterGround scope.right
  {ordinary with
    wrong := laterGround
    position := .first {acquisition with scope := attached}
    scope := attached
    standing.scope := attached
    forgiveness := .noneThroughOpening attached matter.opening.name .yes
    suit.scope := attached
    period := {period with scope := attached,knowledge.scope := attached,knowledge.learned.atTime := 328,ordinaryEnd.start := some 328}
    judgment := none}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 80000000
set_option maxRecDepth 18000

theorem the_standing_comparison_and_the_known_first_devolution_apply_to_distinct_situations :
    (standing.applies scope matter).established && (contingent.applies scope matter).established &&
    (ideal.applies scope matter).established false && openGuard (unknownStanding.applies scope matter) &&
    ordinary.available.established && ({ordinary with position := asSuccessor}.available).established &&
    ({ordinary with position := differentInitialAcquisition}.available).established false &&
    ({ordinary with suit := earlySuit}.available).established false := by decide +kernel

theorem statutory_clocks_and_section_167_bind_only_the_actual_relevant_procedural_events :
    (period.annualStart deceptionCase standing acquisition.event == some 196) &&
    (lateService.raised scope matter standing.person).established &&
    ({ordinary with suit := lateService}.timely).established false &&
    ({ordinary with suit := lateService,deadlineDate := relationBack}.timely).established &&
    ({ordinary with suit := lateService,deadlineDate := unrelatedRelationBack}.timely).established false &&
    ({ordinary with suit := lateService,period := laterYearAdjustment}.timely).established &&
    (oldKnowledge.annualStart deceptionCase standing acquisition.event).isNone &&
    (earlierAppraised.annualStart deceptionCase standing acquisition.event == some 160) &&
    ({ordinary with period := foreignPeriod}.timely).established false := by decide +kernel

theorem a_final_judgment_acts_separately_from_the_statutory_merits_and_a_pending_or_foreign_judgment :
    ordinary.operativeJudgment.established &&
    ({ordinary with suit := civilRefused}.operativeJudgment).established false &&
    ({ordinary with judgment := some {conviction with finalInThisExactScope := .no}}.operativeJudgment).established false &&
    ({ordinary with judgment := some prematureFinality}.operativeJudgment).established false &&
    ({ordinary with judgment := some appealJudgment}.operativeJudgment).established &&
    disputed ({ordinary with judgment := some incompatibleFinality}.operativeJudgment) &&
    forgivenBeforeJudgment.operativeJudgment.established && forgivenBeforeJudgment.available.established false &&
    openGuard ({ordinary with forgiveness := otherForgiven}.available) := by decide +kernel

theorem actual_service_causal_timing_and_the_independent_minimum_limit_are_separately_required :
    ({ordinary with period := unknownExtension}.timely).established &&
    disputed ({ordinary with period := disputedExtension}.timely) &&
    disputed ({ordinary with period := corroborationReusesService}.timely) &&
    (ordinary.position.reachable scope matter purportedService.served).established false &&
    filedBeforeIndependentGround.wrong.qualified.established && filedBeforeIndependentGround.available.established false := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"IUAC-" ++ id,description,r.findings,some matter.estate.asOf,[],
   ["Fristgrenzen werden als rechtlich berechnete Zeitmarken mit genauer Zuordnung übernommen. Einreichung, Erhebung, Rechtskraft und sachliche Voraussetzungen behalten ihre eigenen Wirkungen."]⟩

def cases : List PackageCase := [
  row "NORMAL-CHALLENGE-OF-ACTUAL-HEIR" "Die Erbschaft ist der bezeichneten Person angefallen. Die konkret berechtigte Klägerin hat eine auf die gesetzlich bezeichnete Erklärung gerichtete Klage erhoben. Das gerichtliche Urteil ist rechtskräftig." ordinary,
  row "CHALLENGE-STARTS-WITH-THE-FIRST-HEIR" "Für denselben Nacherben war die Klage schon nach dem klar bezeichneten Anfall beim Vorerben möglich. Ein weiterer Nacherbfall ist nicht vorausgesetzt." {ordinary with position := asSuccessor},
  row "OTHER-FIRST-HEIRS-DEVOLUTION" "Der angegebene Anfall beim Vorerben gehört zu einem anderen, rechtlich getrennten Erwerb." {ordinary with position := differentInitialAcquisition},
  row "SUBMITTED-AND-SERVED-BEFORE-DEVOLUTION" "Einreichung und Erhebung sind belegt, liegen aber vor dem gesetzlich erforderlichen Anfall." {ordinary with suit := earlySuit,judgment := none},
  row "BENEFIT-ALSO-REQUIRES-ANOTHER-REMOVAL" "Für die konkreten Erwerbspositionen der weiteren Klägerin verbessert sich die Quote nur bei zusätzlichem Wegfall eines anderen Berufenen." {ordinary with standing := contingent},
  row "NO-CONCRETE-LEGAL-BENEFIT" "Eine bloß persönliche Bewertung begründet keinen rechtlichen Vorteil in diesem Erwerbsvergleich." {ordinary with standing := ideal},
  row "NO-RELATION-BACK-LATE-SERVICE" "Der erste Tag nach Ende der Jahresfrist ist bei der nachgewiesenen Zustellung bereits erreicht. Die Klage wird für die Frist anhand der Zustellung beurteilt." {ordinary with suit := lateService,judgment := none},
  row "VALID-RELATION-BACK-UNDER-167-ZPO" "Die Klage ist vor der Jahresgrenze eingereicht. Die zugeordnete spätere Zustellung wirkt für diese Frist nach dem geprüften § 167 ZPO auf die Einreichung zurück." {ordinary with suit := lateService,deadlineDate := relationBack,judgment := none},
  row "LONGER-DEADLINE-FROM-CONFIRMED-ADJUSTMENT" "Für genau diese Kenntnis- und Klageakte ist eine später endende, durch gesetzliche Anschlussregeln bestätigte Jahresgrenze ermittelt." {ordinary with suit := lateService,period := laterYearAdjustment,judgment := none},
  row "EARLY-KNOWLEDGE-UNRESOLVED-LEGAL-START" "Die rechtlich hinreichende Kenntnis liegt deutlich vor der möglichen Anfechtung. Der rechtliche Beginn der relativen Frist ist für diese Abweichung noch nicht geklärt." {ordinary with period := oldKnowledge,judgment := none},
  row "ACTION-DOES-NOT-SEEK-UNWORTHINESS" "Die bezeichnete Klage zielt nur auf Feststellung eines tatsächlichen Vorgangs. Ein darauf bezogener Gerichtsvorgang erklärt den Erben nicht wirksam erbunwürdig." {ordinary with suit := civilRefused},
  row "JUDGMENT-NOT-FINAL" "Das konkret zugeordnete Urteil ist nachweislich noch nicht rechtskräftig." {ordinary with judgment := some {conviction with finalInThisExactScope := .no}},
  row "LATER-APPELLATE-JUDGMENT" "Ein Gericht mit anderer Verfahrensbezeichnung hat im nachgewiesenen Rechtsmittelverfahren über die konkret erhobene Anfechtungsklage entschieden." {ordinary with judgment := some appealJudgment},
  row "FORGIVEN-DESPITE-THE-RECORDED-JUDGMENT" "Die vor dem Tod rechtlich wirksame Verzeihung erfasst genau den später geltend gemachten Grund. Die Akte weist außerdem ein rechtskräftiges Urteil aus." forgivenBeforeJudgment,
  row "UNRELATED-OPERATION-OF-FORGIVENESS" "Der Erblasser hat eine andere Verfehlung verziehen. Der Befund zur Verzeihung gerade des geltend gemachten Grundes bleibt offen." {ordinary with forgiveness := otherForgiven,judgment := none},
  row "OPEN-EXTENSION-STILL-BEFORE-EARLIEST-BOUNDARY" "Die konkret erhobene Klage liegt vor der belegten regulären Mindestgrenze der Jahresfrist. Eine möglicherweise nur verlängernde Hemmung bleibt offen." {ordinary with period := unknownExtension,judgment := none},
  row "SAME-EVENT-ID-FOR-KNOWLEDGE-AND-SERVICE" "Die tatsächlich hinreichende Kenntnis und die spätere rechtliche Zustellung sind unter derselben Kennung mit zwei Zeitpunkten belegt." {ordinary with period := corroborationReusesService},
  row "PURPORTED-SERVICE-NOT-ACTUALLY-ASSURED" "Für einen Termin ist eine Zustellung eingetragen, ihr tatsächlicher Eintritt ist für diese im Übrigen zugeordnete Akte ausdrücklich widerlegt." {ordinary with suit := purportedService,judgment := none},
  row "LATER-GROUND-NOT-YET-PRESENT-AT-SERVICE" "Eine materialrechtlich bestätigte Verfehlung fand erst nach der auf den konkreten Grund bezogenen Klageerhebung statt. Eine spätere wirksame Einführung in denselben Prozess ist für diesen Vorgang nicht festgestellt." filedBeforeIndependentGround]

end Examples

def package : Package := ⟨"inheritance-unworthiness-challenge","Anfechtung wegen Erbunwürdigkeit nach §§ 2340–2343 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceUnworthinessChallenge
