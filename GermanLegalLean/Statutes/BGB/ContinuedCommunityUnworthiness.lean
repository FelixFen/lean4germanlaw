import GermanLegalLean.Statutes.BGB.ContinuedCommunityShares
import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessEffects

namespace GermanLegalLean.BGB.ContinuedCommunityUnworthiness

open FamilySupport ContinuedCommunityAssets ContinuedCommunitySuccession
open KinshipAndParentage (Event)

abbrev excludesShareSource := "bgb.1506.1.unworthy-common-descendant-is-unworthy-of-share"
abbrev correspondingSource := "bgb.1506.2.corresponding-unworthiness-procedure-and-effects"

structure OriginalShare where
  context : ActiveContinuation
  participant : ContinuedInterest
  oldEntitlementAttached : Event
  commonDescentLegallyDetermined : Evidence := .unknown
  allocatedThisPositionBeforeConsideringUnworthiness : Evidence := .unknown
  deriving Repr

def OriginalShare.linkedArrival (s : OriginalShare) : Guard :=
  let source := excludesShareSource
  match s.participant.origin,s.oldEntitlementAttached.time with
  | .atFirstDeath,some marked =>
    match s.context.review.death.died.time with
    | some died => .check "Der ursprüngliche Anfall dieses Anteils liegt genau beim rechtlich festgestellten ursprünglichen Todesfall"
        (marked == died)
    | none => gap source "Ursprünglicher Todesfall und Anfall des tatsächlich zuerst zugeteilten Anteils sind zeitlich bestimmt"
  | .earlierReplacement _ acquired _,some marked =>
    match acquired.time with
    | some acquiredAt => .all [
      acquired.byCutoff source "Der tatsächliche Eintritt anstelle des früher Berechtigten ist nachgewiesen" s.context.review.death.assessedAt,
      .check "Die angegriffene Zuteilung liegt genau im Zeitpunkt des rechtlich bestimmten Wechsels dieses Anteils"
        (marked == acquiredAt)]
    | none => gap source "Der tatsächliche frühere Eintritt für genau diesen Anteil ist zeitlich zugeordnet"
  | .disputed,_ => fact source "Der zu Grunde gelegte historische Ursprung des konkreten Anteils ist streitig" .disputed
  | _,_ => gap source "Der Anfall dieses konkreten Anteils durch ersten Todesfall oder späteren Eintritt ist geklärt"

def OriginalShare.previousPosition (s : OriginalShare) : Guard :=
  let source := excludesShareSource
  let disclosed := fact source "Gerade diese Anteilsposition fiel an die betroffene Person vor Berücksichtigung der geprüften Unwürdigkeit"
    s.allocatedThisPositionBeforeConsideringUnworthiness
  match s.oldEntitlementAttached.time with
  | some date =>
    let historic := s.participant.qualified s.context date source
    if (historic.established && disclosed.established false) || (historic.established false && disclosed.established) then
      fact source "Bisherige Anteilsakte und behaupteter historischer Anfall stehen für genau diese Person und diesen Anteil im Widerspruch" .disputed
    else .all [historic,disclosed]
  | none => gap source "Die tatsächlich angegriffene historische Stellung des bezeichneten Abkömmlings ist zeitlich bestimmt"

def OriginalShare.bound (s : OriginalShare) : Guard :=
  let c := s.context
  let d := c.review.death
  .all [c.opened,
    .check "Die angegriffene Position betrifft denselben konkret bezeichneten Anteil der fortgesetzten Gütergemeinschaft"
      (s.participant.pool == c.continuedPool && !s.participant.share.isEmpty && !s.participant.person.isEmpty &&
        s.participant.person != d.whoDied && s.participant.person != d.survivor),
    s.oldEntitlementAttached.byCutoff excludesShareSource "Der konkret beurteilte ursprüngliche Anfall ist zeitlich eingeordnet"
      d.assessedAt,
    (match d.died.time,s.oldEntitlementAttached.time with
     | some began,some attached => .check "Der konkrete Anteil war bei oder nach Eintritt der Fortsetzung zugeordnet"
         (began ≤ attached)
     | _,_ => gap excludesShareSource "Ursprünglicher Todesfall und konkret angegriffene Anteilsposition sind zeitlich zugeordnet"),
    fact excludesShareSource "Die betroffene Person ist rechtlich gemeinschaftlicher Abkömmling der ursprünglichen Ehegatten"
      s.commonDescentLegallyDetermined,
    s.linkedArrival,s.previousPosition]

def OriginalShare.rule (s : OriginalShare) : Branch String :=
  emit "angegriffener-historischer-anteil-ist-zusammen-mit-anfall-geprueft"
    (s.context.continuedPool ++ " / " ++ s.participant.person ++ " / " ++ s.participant.share)
    "Die vor der Entscheidung über Unwürdigkeit historisch belegte Anteilsposition ist dem konkreten ursprünglichen Anfall oder späteren Eintritt zugeordnet."
    [excludesShareSource] s.bound s.oldEntitlementAttached.time

def OriginalShare.targets (s : OriginalShare) (wrong : InheritanceUnworthinessGrounds.Review) : Guard :=
  let d := s.context.review.death
  let w := wrong.matter
  if w.affectedPerson != s.participant.person || w.estate.decedent != d.whoDied || w.estate.estate != d.estateId ||
      d.died.time != some w.opening.atTime then
    gap excludesShareSource "Verfehlung, betroffener gemeinschaftlicher Abkömmling und ursprünglicher Erbfall gehören rechtlich zusammen"
  else .all [s.bound,w.bound excludesShareSource]

structure ShareChallenge where
  grounds : InheritanceUnworthinessGrounds.Review
  mass : String
  share : String
  claimant : String
  court : String
  caseNumber : String
  pleading : String
  filed : Event
  served : Event
  submittedAfterShareWithinSharedTick : Evidence := .unknown
  correspondingCourtCompetent : Evidence := .unknown
  actionDulyRaisedAgainstThisAcquisition : Evidence := .unknown
  seeksDeclarationOfUnworthinessForThisShare : Evidence := .unknown
  legallyBenefitsFromLossOfThisShare : Evidence := .unknown
  otherRemovalIfNeededIsLegallyIncluded : Evidence := .unknown
  knowledge : Event
  operativeProceduralDeadlineAction : Event
  deadlineActionBindingToThisPleading : Evidence := .unknown
  annualLegalEndAt : Option Tick := none
  absoluteLegalEndAt : Option Tick := none
  periodsAndExtensionsIndependentlyDetermined : Evidence := .unknown
  forgivenForThisWrong : Evidence := .unknown
  deriving Repr

def ShareChallenge.bound (p : ShareChallenge) (s : OriginalShare) : Guard :=
  let source := correspondingSource
  let d := s.context.review.death
  if p.mass != s.context.continuedPool || p.share != s.participant.share then
    gap source "Die entsprechende Anfechtung betrifft denselben Anteil an derselben fortgesetzten Gütergemeinschaft"
  else .all [s.targets p.grounds,
    .check "Kläger, Prozessakte, konkreter Antrag und Gericht sind bezeichnet"
      (!p.claimant.isEmpty && !p.caseNumber.isEmpty && !p.pleading.isEmpty && !p.court.isEmpty && p.claimant != s.participant.person),
    p.filed.byCutoff source "Die Klageschrift gegen diesen konkret zugeordneten Erwerb wurde eingereicht" d.assessedAt,
    p.served.byCutoff source "Die entsprechend bezeichnete Anfechtungsklage wurde rechtlich erhoben" d.assessedAt,
    fact source "Das Gericht entscheidet für diesen besonders zugeordneten Anteil zuständigerweise" p.correspondingCourtCompetent,
    fact source "Klage, Empfänger und rechtlich erfolgte Erhebung betreffen genau diesen angegriffenen Erwerb" p.actionDulyRaisedAgainstThisAcquisition,
    fact source "Die erhobene Anfechtungsklage verlangt eine Erklärung der Unwürdigkeit für genau diesen Anteil"
      p.seeksDeclarationOfUnworthinessForThisShare,
    match s.oldEntitlementAttached.time,p.filed.time,p.served.time with
    | some allocated,some filed,some served => .all [
      .check "Die belegte Zustellung folgt auf den Eingang dieser Klageschrift oder erfolgt in derselben Zeitmarke"
        (filed ≤ served),
      (if allocated == served then fact source "Die rechtliche Klageerhebung folgte in derselben Marke auf den maßgeblichen Anfall des Anteils"
         p.submittedAfterShareWithinSharedTick
       else .check "Die Anfechtung ist rechtlich erst nach dem konkret angegriffenen Anfall erhoben worden" (allocated < served))]
    | _,_,_ => gap source "Anfall, Klageeingang und genaue Erhebung der Klage sind zeitlich zugeordnet"]

def ShareChallenge.timely (p : ShareChallenge) (s : OriginalShare) : Guard :=
  let source := correspondingSource
  let endOfReview := s.context.review.death.assessedAt
  .all [
    p.bound s,
    p.knowledge.byCutoff source "Die konkret für den Fristbeginn maßgebliche Kenntnis ist zeitlich festgestellt" endOfReview,
    p.operativeProceduralDeadlineAction.byCutoff source "Der rechtlich fristwahrende tatsächliche oder zurückbezogene Klagezeitpunkt ist festgestellt"
      endOfReview,
    fact source "Der als fristwahrend beurteilte Zeitpunkt gehört gerade zur bezeichneten Klageschrift und ihrem Verfahren"
      p.deadlineActionBindingToThisPleading,
    fact source "Die ersten Zeitmarken nach der Jahresfrist und der Höchstfrist einschließlich rechtlich einschlägiger Anpassungen sind konkret bestimmt"
      p.periodsAndExtensionsIndependentlyDetermined,
    match p.knowledge.time,p.operativeProceduralDeadlineAction.time,p.filed.time,p.served.time,
      p.annualLegalEndAt,p.absoluteLegalEndAt with
    | some learned,some effectiveAt,some filed,some served,some annualEnd,some absoluteEnd =>
      .check "Ermittelter Vorgang und beide rechtlich ermittelten Fristenden sind zeitlich zusammenpassend und eingehalten"
        (p.grounds.grounding.conduct.occurrence.atTime ≤ learned && filed ≤ effectiveAt && effectiveAt ≤ served &&
          effectiveAt < annualEnd && effectiveAt < absoluteEnd)
    | _,_,_,_,_,_ =>
      gap source "Sowohl der fristwahrende Zeitpunkt als auch Jahres- und Höchstfrist sind konkret bestimmt"]

def ShareChallenge.meritorious (p : ShareChallenge) (s : OriginalShare) : Guard := .all [
  p.bound s,p.grounds.qualified,
  (match p.served.time with
   | some raised => .check "Der angeführte Verfehlungsgrund wurde vor gerichtlicher Erhebung dieser Klage verwirklicht"
       (p.grounds.grounding.conduct.occurrence.atTime < raised)
   | none => gap correspondingSource "Die konkrete Verfehlung liegt vor der rechtlich belegten Klageerhebung"),
  fact correspondingSource "Der Kläger hat einen rechtlichen Vorteil vom Wegfall genau dieses Anteils"
    p.legallyBenefitsFromLossOfThisShare,
  fact correspondingSource "Ein etwa für den Vorteil nötiger weiterer Wegfall ist rechtlich in der konkret geprüften Berechtigung erfasst"
    p.otherRemovalIfNeededIsLegallyIncluded,
  p.timely s,
  .deny (fact correspondingSource "Der ursprünglich verstorbene Ehegatte hat dem Abkömmling die konkret bezeichnete Verfehlung verziehen"
    p.forgivenForThisWrong)]

structure ShareJudgment where
  person : String
  mass : String
  share : String
  claim : String
  court : String
  caseNumber : String
  verdict : Event
  finality : Event
  exactTransferOrReviewAtThisCourtConfirmed : Evidence := .unknown
  declaresThisPersonsUnworthinessForThisShare : Evidence := .unknown
  trulyFinalInThisExtent : Evidence := .unknown
  verdictFollowedServiceWithinSameTick : Evidence := .unknown
  deriving Repr

def ShareJudgment.effect (j : ShareJudgment) (p : ShareChallenge) (s : OriginalShare) : Guard :=
  let d := s.context.review.death
  let source := correspondingSource
  .all [
    p.bound s,
    .check "Rechtskräftige Entscheidung und konkrete Klage haben denselben Angegriffenen, dieselbe Anteilsposition und dieselbe Vermögensmasse"
      (j.person == s.participant.person && j.mass == s.context.continuedPool && j.share == s.participant.share &&
        j.claim == p.pleading && !j.court.isEmpty && !j.caseNumber.isEmpty),
    (if j.court == p.court && j.caseNumber == p.caseNumber then .top
     else fact source "Die Überleitung an das andere Gericht oder in die nachfolgende Akte betrifft genau dieses Verfahren"
        j.exactTransferOrReviewAtThisCourtConfirmed),
    j.verdict.byCutoff source "Das rechtlich zugeordnete Urteil ist ergangen" d.assessedAt,
    j.finality.byCutoff source "Das rechtlich zugeordnete Urteil ist rechtskräftig" d.assessedAt,
    (match p.served.time,j.verdict.time,j.finality.time with
     | some pending,some issued,some final =>
       .all [
         (if pending == issued then fact source "Der Erlass folgte innerhalb derselben Marke auf die tatsächliche Klageerhebung"
            j.verdictFollowedServiceWithinSameTick
          else .check "Das konkret zugeordnete Urteil folgte auf die tatsächliche Klageerhebung" (pending < issued)),
         .check "Rechtskraft folgt auf den tatsächlichen Erlass oder liegt in derselben Zeitmarke" (issued ≤ final)]
     | _,_,_ => gap source "Klageerhebung, Urteil und Rechtskraft sind zeitlich derselben Sache zugeordnet"),
    fact source "Der Entscheidungsausspruch erklärt den konkret bezeichneten Abkömmling für unwürdig dieses Anteils"
      j.declaresThisPersonsUnworthinessForThisShare,
    fact source "Genau dieser Teil des Urteilsausspruchs ist rechtlich rechtskräftig" j.trulyFinalInThisExtent]

inductive Accountability where
  | finalInOriginalSuccession (review : InheritanceUnworthinessChallenge.Review)
      (unworthinessAlsoCoversThisCommonDescendantAndShare : Evidence)
  | correspondingProceeding (challenge : ShareChallenge) (decision : Option ShareJudgment)
  | unknown | disputed
  deriving Repr

structure UnworthyShare where
  claim : OriginalShare
  accountability : Accountability
  deriving Repr

def UnworthyShare.operative (r : UnworthyShare) : Guard :=
  match r.accountability with
  | .finalInOriginalSuccession reviewed same =>
    .all [r.claim.targets reviewed.wrong,reviewed.operativeJudgment,
      (match reviewed.judgment with
       | some j => .check "Die Rechtskraft der konkret zugeordneten Entscheidung war bis zur Bewertung eingetreten"
           (j.final.atTime ≤ r.claim.context.review.death.assessedAt)
       | none => gap excludesShareSource "Der konkrete Eintritt der Rechtskraft ist festgestellt"),
      fact excludesShareSource "Die rechtlich nachgewiesene Erbunwürdigkeit ist für die zugeordnete fortgesetzte Anteilsposition einschlägig" same]
  | .correspondingProceeding p (some j) => j.effect p r.claim
  | .correspondingProceeding p none => .all [p.bound r.claim,gap correspondingSource "Die konkret zugeordnete Anfechtung ist noch ohne bestätigtes rechtskräftiges Urteil"]
  | .unknown => gap excludesShareSource "Eine im maßgeblichen Umfang verbindlich festgestellte Erbunwürdigkeit ist geprüft"
  | .disputed => fact excludesShareSource "Die konkrete gerichtliche Feststellung der Unwürdigkeit des Anteils ist streitig" .disputed

def UnworthyShare.finalDate (r : UnworthyShare) : Option Tick :=
  match r.accountability with
  | .finalInOriginalSuccession prior _ => prior.judgment.map (·.final.atTime)
  | .correspondingProceeding _ (some j) => j.finality.time
  | _ => none

structure ReplacementAsIfAbsent where
  beneficiary : String
  expectedShare : String
  pool : String
  benefitDate : Tick
  otherwiseReceivesThisPreciselyIdentifiedPosition : Evidence := .unknown
  deriving Repr

def ReplacementAsIfAbsent.succeeds (x : ReplacementAsIfAbsent) (r : UnworthyShare) : Guard :=
  let p := r.claim.participant
  let source := correspondingSource
  .all [
    r.operative,
    .check "Der ersetzende Abkömmling und die laut Prüfung zugewiesene konkrete Anteilsposition sind eindeutig zugeordnet"
      (!x.beneficiary.isEmpty && x.beneficiary != p.person && x.expectedShare == p.share && x.pool == p.pool &&
        some x.benefitDate == r.claim.oldEntitlementAttached.time),
    fact source "Die konkret bezeichnete Person wäre für diese Position berufen, wenn der ausgeschlossene Abkömmling im maßgeblichen Zeitpunkt nicht gelebt hätte"
      x.otherwiseReceivesThisPreciselyIdentifiedPosition]

def UnworthyShare.rules (r : UnworthyShare) (x : ReplacementAsIfAbsent) : List (Branch String) :=
  let p := r.claim.participant
  let subject := p.pool ++ " / " ++ p.share ++ " / " ++ p.person
  let meritorious := match r.accountability with
    | .correspondingProceeding action _ => action.meritorious r.claim
    | .finalInOriginalSuccession reviewed _ => .all [r.claim.targets reviewed.wrong,reviewed.available]
    | _ => gap correspondingSource "Voraussetzungen der gegen den Erwerb gerichteten Anfechtung sind geprüft"
  [emit "voraussetzungen-der-zugrundeliegenden-anfechtung-geprueft" subject
    "Die konkrete Unwürdigkeitsanfechtung ist hinsichtlich Grund, Berechtigung, Fristen und möglicher Verzeihung entsprechend geprüft."
    [correspondingSource] meritorious none,
   emit "rechtskraft-und-belegte-verzeihung-gesondert-pruefen" subject
    "Die Unterlagen belegen Verzeihung während die operative Entscheidung rechtlich wirksam ist. Die Klagegrundlage und das verbindliche Urteil sind gesondert zu prüfen."
    [correspondingSource]
    (match r.accountability with
     | .correspondingProceeding p _ =>
       if r.operative.established && p.forgivenForThisWrong == .yes then
         fact correspondingSource "Rechtskraft der konkreten Entscheidung und aktuelle Aktenlage zum Verzeihungsgrund erscheinen in Spannung" .disputed
       else .bottom
     | _ => .bottom) r.finalDate,
   emit "gemeinschaftlicher-abkoemmling-ist-des-konkreten-gesamtgutanteils-unwuerdig" subject
    "Die nachgewiesene Unwürdigkeit betrifft genau diesen Anteil des gemeinschaftlichen Abkömmlings am fortgesetzten Gesamtgut."
    [excludesShareSource] r.operative r.finalDate,
   emit "bei-rechtskraeftiger-unwuerdigkeit-gilt-anteilserwerb-als-nicht-erfolgt" subject
    "Nach rechtskräftigem Ausschluss gilt der konkret zugeordnete Erwerb des Anteils als nicht erfolgt."
    [correspondingSource] r.operative r.claim.oldEntitlementAttached.time,
   emit "ersatzberufung-bei-konkret-gepruefter-hypothetischer-abwesenheit" (subject ++ " / " ++ x.beneficiary)
    "Die konkret geprüfte Ersatzberufung bestimmt sich nach der gesetzlich vorausgesetzten Lage ohne den ausgeschlossenen Abkömmling und knüpft an den ursprünglichen Anfall an."
    [correspondingSource] (x.succeeds r) (some x.benefitDate)]

end GermanLegalLean.BGB.ContinuedCommunityUnworthiness
