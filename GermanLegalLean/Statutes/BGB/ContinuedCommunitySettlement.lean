import GermanLegalLean.Statutes.BGB.ContinuedCommunityJudicial
import GermanLegalLean.Statutes.BGB.CommunityLiquidationAssets

namespace GermanLegalLean.BGB.ContinuedCommunitySettlement

open FamilySupport ContinuedCommunityEntry ContinuedCommunityAssets ContinuedCommunitySuccession
open ContinuedCommunityEnding ContinuedCommunityJudicial
open KinshipAndParentage (Event)
open AssignmentDebtorProtection (Transfer SetOffFacts Action LaterAct KnowledgeAt FirstKnowledge)
open CommunityLiquidationAssets (DebtorKnowledge SetOffEvidence DebtorAction)

abbrev settlementSource := "bgb.1497.1.1.survivor-and-descendants-settle-pool-after-end"
abbrev wholeShareSource := "bgb.1497.2.1.until-settlement-section-1419"
abbrev managementSource := "bgb.1497.2.1.until-settlement-section-1472"
abbrev acquisitionSource := "bgb.1497.2.1.until-settlement-section-1473"

inductive Ending where
  | declarationOrAgreement (ended : SurvivorTermination)
  | subsequentUnion (ended : LaterUnion)
  | survivorsDeath (ended : SurvivorDeath)
  | courtOrder (ended : JudicialTerminationReview)
  | establishedElsewhere (context : EndContext) (identifiedInstrument : String) (legallyEndsExactlyThisPool : Evidence)
  deriving Repr

def Ending.formal : Ending → EndContext
  | .declarationOrAgreement r => r.context
  | .subsequentUnion r => r.context
  | .survivorsDeath r => r.context
  | .courtOrder r => r.formal
  | .establishedElsewhere c _ _ => c

def Ending.effective : Ending → Guard
  | .declarationOrAgreement r => r.ends
  | .subsequentUnion r => r.ends
  | .survivorsDeath r => r.ends
  | .courtOrder r => r.ends
  | .establishedElsewhere c instrument proof => c.checkedAgainstCurrent
    (.all [c.historical settlementSource,
      .check "Der individuell zugeordnete weitere Beendigungsgrund ist bezeichnet" !instrument.isEmpty,
      fact settlementSource "Der bezeichnete Grund hat dieselbe Fortsetzung am eingetragenen Datum rechtlich beendet" proof])
    settlementSource

structure CompletedDivision where
  event : Event
  legallyFinishesPreciselyThisMass : Evidence := .unknown
  afterEndWithinSameTick : Evidence := .unknown
  deriving Repr

inductive SettlementProgress where
  | stillUndivided (retainedAsPreciselyThisUndividedMass : Evidence)
  | completed (partition : CompletedDivision)
  | unknown | disputed
  deriving Repr

structure PhasePoint where
  atTime : Tick
  afterEndAtSharedTime : Evidence := .unknown
  beforeDivisionAtSharedTime : Evidence := .unknown
  deriving Repr

structure SettlementPhase where
  ending : Ending
  progress : SettlementProgress
  deriving Repr

def SettlementPhase.original (r : SettlementPhase) : ActiveContinuation := r.ending.formal.c

def SettlementPhase.lastReview (r : SettlementPhase) : Tick := r.original.review.death.assessedAt

def SettlementPhase.current (r : SettlementPhase) (afterSameMark : Evidence := .unknown) : PhasePoint :=
  ⟨r.lastReview,afterSameMark,.no⟩

def SettlementPhase.afterEnd (r : SettlementPhase) (point : PhasePoint) (source : String) : Guard :=
  .all [r.ending.effective,
    .check "Der gefragte Rechtszustand liegt bis zum letzten belegten Bewertungszeitpunkt" (point.atTime ≤ r.lastReview),
    match r.ending.formal.effectsAt.time with
    | some stopped =>
      if stopped == point.atTime then fact source "Der geprüfte Vorgang folgte innerhalb derselben Zeitmarke auf das rechtliche Ende"
        point.afterEndAtSharedTime
      else .check "Der geprüfte Vorgang liegt nach dem rechtlich festgestellten Ende der Fortsetzung" (stopped < point.atTime)
    | none => gap source "Der konkrete Beendigungszeitpunkt ist für den geprüften Vorgang zeitlich zugeordnet"]

def SettlementPhase.recordedDivision (r : SettlementPhase) (d : CompletedDivision) (source : String) : Guard := .all [
  d.event.byCutoff source "Der tatsächliche Vollzug der Teilung bis zur Bewertung ist belegt" r.lastReview,
  fact source "Der rechtliche Teilungsvollzug betrifft genau dieses Gesamtgut" d.legallyFinishesPreciselyThisMass,
  match d.event.time with
  | some date => r.afterEnd ⟨date,d.afterEndWithinSameTick,.no⟩ source
  | none => gap source "Zeitpunkt der rechtlich vollzogenen Teilung ist dem Ende dieser Fortsetzung zugeordnet"]

def SettlementPhase.completedAt (r : SettlementPhase) (point : PhasePoint) (source : String) : Guard :=
  match r.progress with
  | .completed division => .all [
    r.recordedDivision division source,
    r.afterEnd point source,
    division.event.byCutoff source "Die Teilung war bis zum konkret geprüften Zeitpunkt vollzogen" point.atTime,
    match division.event.time with
    | some date => if date == point.atTime then
        .deny (fact source "Der geprüfte Zeitpunkt lag innerhalb derselben Marke noch vor der Teilung" point.beforeDivisionAtSharedTime)
      else .top
    | none => gap source "Teilung und geprüfter Zeitpunkt sind zeitlich zugeordnet"]
  | .stillUndivided .yes => .bottom
  | .stillUndivided .disputed => fact source "Vollzug der Teilung dieser Masse ist streitig" .disputed
  | .stillUndivided _ | .unknown => gap source "Die tatsächliche Teilung genau dieser Masse ist geprüft"
  | .disputed => fact source "Der Vollzug der Teilung dieser Masse ist streitig" .disputed

def SettlementPhase.pendingAt (r : SettlementPhase) (point : PhasePoint) (source : String) : Guard :=
  .all [r.afterEnd point source,
    match r.progress with
    | .stillUndivided retained =>
      fact source "Die rechtlich identische Masse ist beim letzten Bewertungszeitpunkt nachweislich weiterhin ungeteilt" retained
    | .completed division =>
      .all [
        r.recordedDivision division source,
        match division.event.time with
        | some finished =>
          if finished == point.atTime then fact source "Der geprüfte Vorgang lag innerhalb derselben Zeitmarke vor der Teilung"
            point.beforeDivisionAtSharedTime
          else .check "Der geprüfte Vorgang liegt vor dem belegten Vollzug der Teilung" (point.atTime < finished)
        | none => gap source "Der spätere Teilungsvollzug ist zeitlich zugeordnet"]
    | .unknown => gap source "Bis zum betrachteten Zeitpunkt bestand dieselbe ungeteilte Masse weiter"
    | .disputed => fact source "Der Vollzug der Teilung dieser Masse ist streitig" .disputed]

inductive SettlementActor where
  | survivor (person : String) (onThisSideAtTime : Evidence)
  | estate (person estateId : String) (legallyRepresentsThisSurvivorsEstate : Evidence)
  | descendant (interest : ContinuedInterest) (stillParticipatesInThisSettlement : Evidence)
  deriving Repr

def SettlementActor.person : SettlementActor → String
  | .survivor p _ | .estate p _ _ => p
  | .descendant interest _ => interest.person

def SettlementActor.survivorSide : SettlementActor → Bool
  | .survivor .. | .estate .. => true
  | .descendant .. => false

def SettlementActor.participates (a : SettlementActor) (r : SettlementPhase) (point : PhasePoint) (source : String) : Guard :=
  let spouse := r.original.review.death.survivor
  .all [r.afterEnd point source,
    match a with
    | .survivor p proved =>
      .all [.check "Die Person ist der überlebende Ehegatte dieser Fortsetzung" (p == spouse),
        (match r.ending with
         | .survivorsDeath _ => .bottom
         | _ => fact source "Der Überlebende hält seine konkrete Rolle bei der Auseinandersetzung zu diesem Zeitpunkt" proved)]
    | .estate person estateId proved =>
      .all [.check "Die Nachlassvertretung ist von den ursprünglichen Ehegatten und vom früheren Nachlass unterschieden"
          (!person.isEmpty && person != spouse && person != r.original.review.death.whoDied &&
            !estateId.isEmpty && estateId != r.original.review.death.estateId),
        fact source "Diese Person nimmt zum geprüften Zeitpunkt rechtlich den Platz des Überlebenden durch die zugeordnete Nachlassvertretung ein"
          proved]
    | .descendant interest proved =>
      .all [
        (match r.ending.formal.effectsAt.time with
        | some stopped => interest.qualified r.original stopped source
        | none => gap source "Anteilsinhaberschaft ist dem tatsächlichen Ende dieser Fortsetzung zeitlich zugeordnet"),
        fact source "Die bezeichnete anteilsberechtigte Person ist im konkreten Verfahren weiterhin selbst beteiligt" proved]]

def SettlementPhase.duty (r : SettlementPhase) (point : PhasePoint) (a b : SettlementActor)
    (requiredDescendantsAreProperlyIncluded : Evidence) : Branch String :=
  emit "auseinandersetzung-durch-ueberlebendenseite-und-anteilsberechtigte" r.original.continuedPool
    "Die Seite des Überlebenden und die anteilsberechtigten Abkömmlinge müssen sich über das noch ungeteilte Gesamtgut auseinandersetzen."
    [settlementSource] (.all [r.pendingAt point settlementSource,a.participates r point settlementSource,
      b.participates r point settlementSource,
      .check "Die Seite des Überlebenden und die Seite der Abkömmlinge sind verschieden" (a.survivorSide != b.survivorSide),
      fact settlementSource "Die regelmäßig erforderliche Beteiligung der übrigen Anteilsberechtigten ist für die geprüfte Aufgabenverteilung geklärt"
        requiredDescendantsAreProperlyIncluded]) (some point.atTime)

inductive IndividualMeasure where
  | disposeOfPoolShare (share : String)
  | disposeOfItemShare (asset share : String) (itemBelongsToPool : Evidence)
  | demandPartitionAlone (doesNotClaimTheCoordinatedSettlement : Evidence)
  deriving Repr

def SettlementPhase.individualRestriction (r : SettlementPhase) (point : PhasePoint) (actor : SettlementActor)
    (act : IndividualMeasure) : Branch String :=
  let (targetSource, basis) := match act with
    | .disposeOfPoolShare share => (CommunityAssetAdministration.indivisiblePoolShareSource,
        .check "Der konkrete Anteil an der ungeteilten Gesamtgutsmasse ist bezeichnet" !share.isEmpty)
    | .disposeOfItemShare asset share linked => (CommunityAssetAdministration.indivisibleAssetShareSource, .all [
        .check "Der konkrete Bruchteil an einer bestimmten Sache oder einem bestimmten Recht ist bezeichnet"
          (!asset.isEmpty && !share.isEmpty),
        fact wholeShareSource "Der konkrete Gegenstand gehört im maßgeblichen Zeitpunkt zu genau dieser Masse" linked])
    | .demandPartitionAlone separate => (CommunityAssetAdministration.noPartitionSource,
        fact wholeShareSource "Gefordert wird die individuelle Teilung neben dem gesetzlich eröffneten Auseinandersetzungsweg" separate)
  emit "keine-einzelverfuegung-und-keine-isolierte-teilung" (r.original.continuedPool ++ " / " ++ actor.person)
    "Die konkret bezeichnete individuelle Verfügung oder das isolierte Teilungsverlangen steht dem Beteiligten bis zur Auseinandersetzung nicht zu."
    [wholeShareSource,targetSource]
    (.all [r.pendingAt point wholeShareSource,actor.participates r point wholeShareSource,basis]) (some point.atTime)

structure CounterclaimReview where
  debt : String
  debtor : String
  counterclaim : String
  claimBelongsToMass : Evidence := .unknown
  canDemandSatisfactionOfCounterclaimFromSamePool : Evidence := .unknown
  deriving Repr

def SettlementPhase.setOffBarrier (r : SettlementPhase) (point : PhasePoint) (input : CounterclaimReview) : Branch String :=
  emit "aufrechnungsgrenze-bis-zur-auseinandersetzung" (input.debt ++ " / " ++ input.counterclaim)
    "Die Aufrechnung des Schuldners ist nach dieser Gesamtgutsschranke ausgeschlossen, weil er die Berichtigung seiner Gegenforderung aus dieser Masse nicht verlangen kann."
    [wholeShareSource,CommunityAssetAdministration.jointSetOffSource]
    (.all [r.pendingAt point wholeShareSource,
      .check "Hauptforderung, Schuldner und Gegenforderung sind einzeln bezeichnet"
        (!input.debt.isEmpty && !input.debtor.isEmpty && !input.counterclaim.isEmpty),
      fact wholeShareSource "Die Hauptforderung gegen genau diesen Schuldner gehört zur fortgesetzten ungeteilten Masse" input.claimBelongsToMass,
      .deny (fact wholeShareSource "Die Gegenforderung darf der Schuldner aus genau dieser Masse befriedigen lassen"
        input.canDemandSatisfactionOfCounterclaimFromSamePool)]) (some point.atTime)

structure ManagementMatter where
  point : PhasePoint
  matter : String
  actor : SettlementActor
  necessaryForAdministratingThisPool : Evidence := .unknown
  necessaryToPreserveThisPool : Evidence := .unknown
  legallyCoveredByActorsFormerManagement : Evidence := .unknown
  actorKnewOrHadToKnowAboutEndAtThisTime : Evidence := .unknown
  deriving Repr

def SettlementPhase.jointAdministration (r : SettlementPhase) (point : PhasePoint) : Branch String :=
  emit "gesamtgut-nach-dem-ende-gemeinschaftlich-verwalten" r.original.continuedPool
    "Die Verwaltung des ungeteilten Gesamtguts steht im Grundsatz der Seite des Überlebenden und den anteilsberechtigten Abkömmlingen gemeinschaftlich zu."
    [managementSource,CommunityLiquidation.jointSource] (r.pendingAt point managementSource) (some point.atTime)

def ManagementMatter.bound (m : ManagementMatter) (r : SettlementPhase) : Guard := .all [
  r.pendingAt m.point managementSource,m.actor.participates r m.point managementSource,
  .check "Die konkrete Maßnahme zur Verwaltung der ungeteilten Masse ist bezeichnet" !m.matter.isEmpty]

def ManagementMatter.priorPower (m : ManagementMatter) (r : SettlementPhase) : Guard := .all [
  m.bound r,
  fact managementSource "Der Beteiligte durfte die konkrete Verwaltung vor dem Ende rechtlich in genau dieser Weise führen"
    m.legallyCoveredByActorsFormerManagement]

def ManagementMatter.individualContinuance (m : ManagementMatter) (r : SettlementPhase) : Guard := .all [
  m.priorPower r,
  .deny (fact managementSource "Der verwaltende Beteiligte kannte oder musste das konkrete Ende zum Zeitpunkt der Maßnahme kennen"
    m.actorKnewOrHadToKnowAboutEndAtThisTime)]

structure RelianceAct where
  thirdParty : String
  transaction : String
  matter : String
  atTime : Tick
  legallyPerformedForThisManagementMatter : Evidence := .unknown
  thirdPartyKnewOrHadToKnowAboutEnd : Evidence := .unknown
  isLegallyOutsideBothSettlementSides : Evidence := .unknown
  protectionDespiteLossOfPriorManagersInternalPower : Evidence := .unknown
  deriving Repr

def ManagementMatter.thirdPartyReliance (m : ManagementMatter) (r : SettlementPhase) (input : RelianceAct) : Guard :=
  if input.matter != m.matter || input.atTime != m.point.atTime then
    gap managementSource "Kenntnis, konkretes Rechtsgeschäft und Verwaltung betreffen denselben Zeitpunkt und Vorgang"
  else .all [
    m.priorPower r,
    .check "Der bestimmte Dritte und das konkrete Rechtsgeschäft sind verschieden vom verwaltenden Beteiligten"
      (!input.thirdParty.isEmpty && !input.transaction.isEmpty && input.thirdParty != m.actor.person),
    fact managementSource "Der konkrete Geschäftspartner ist gegenüber beiden Seiten dieser Auseinandersetzung rechtlich Dritter"
      input.isLegallyOutsideBothSettlementSides,
    fact managementSource "Das bezeichnete Rechtsgeschäft wurde im Rahmen der konkreten Verwaltungsmaßnahme vorgenommen"
      input.legallyPerformedForThisManagementMatter,
    .deny (fact managementSource "Der Dritte kannte oder musste das konkrete Ende bei Vornahme des Geschäfts kennen"
      input.thirdPartyKnewOrHadToKnowAboutEnd),
    .any [m.individualContinuance r,
      fact managementSource "Die entsprechende Drittwirkung schützt trotz des Wegfalls der internen früheren Befugnis bei diesem Geschäft"
        input.protectionDespiteLossOfPriorManagersInternalPower]]

def ManagementMatter.rules (m : ManagementMatter) (r : SettlementPhase) (input : RelianceAct) : List (Branch String) :=
  let id := r.original.continuedPool ++ " / " ++ m.matter
  let time := some m.point.atTime
  [emit "fruehere-konkrete-verwalterbefugnis-besteht-vorlaeufig-fort" id
    "Der Beteiligte darf die konkrete Verwaltung vorläufig nach seiner früheren Befugnis fortsetzen, solange er das Ende weder kennt noch kennen muss."
    [managementSource,CommunityLiquidation.temporarySource] (m.individualContinuance r) time,
   emit "dritter-kann-sich-auf-die-fruehere-verwaltung-berufen" (id ++ " / " ++ input.thirdParty)
    "Der Dritte darf sich hinsichtlich des konkret zugeordneten Geschäfts auf die vorläufige frühere Verwaltung berufen."
    [managementSource,CommunityLiquidation.thirdSource] (m.thirdPartyReliance r input) time,
   emit "mitwirkung-an-erforderlicher-massnahme" id
    "Der konkret beteiligte Adressat muss an der erforderlichen Maßnahme zur ordnungsmäßigen Verwaltung mitwirken."
    [managementSource,CommunityLiquidation.cooperationSource]
    (.all [m.bound r,
      fact managementSource "Die konkret bezeichnete Maßnahme ist für die ordnungsmäßige Verwaltung erforderlich"
        m.necessaryForAdministratingThisPool]) time,
   emit "erhaltungsmassnahme-darf-allein-vorgenommen-werden" id
    "Der beteiligte Adressat darf die notwendige konkrete Erhaltungsmaßnahme allein vornehmen."
    [managementSource,CommunityLiquidation.conservationSource]
    (.all [m.bound r,
      fact managementSource "Die konkret bezeichnete Maßnahme ist zur Erhaltung des Gesamtguts notwendig"
        m.necessaryToPreserveThisPool]) time]

structure DeathCare where
  matter : ManagementMatter
  died : String
  executorWhoCouldTakeOver : String
  necessaryAndCannotBeDeferredWithoutDanger : Evidence := .unknown
  heirCanMakeOtherArrangements : Evidence := .unknown
  deceasedWasSoleManagerOfThisPool : Evidence := .unknown
  equivalentPersonalDutyIsApplicableToThisActor : Evidence := .unknown
  deriving Repr

def DeathCare.situation (c : DeathCare) (r : SettlementPhase) : Guard := .all [
  c.matter.bound r,
  (match r.ending with
  | .survivorsDeath death => .all [death.ends,
      .check "Verwaltungsnotlage folgt auf den Tod des Überlebenden dieses Gesamtguts"
        (c.died == death.context.survivor && !c.executorWhoCouldTakeOver.isEmpty && c.died != c.matter.actor.person)]
  | _ => .bottom),
  fact managementSource "Das konkrete Geschäft dient der ordnungsmäßigen Verwaltung und kann nicht ohne Gefahr aufgeschoben werden"
    c.necessaryAndCannotBeDeferredWithoutDanger,
  .deny (fact managementSource "Der zugeordnete Erbe kann im Zeitpunkt der Maßnahme anderweitig Fürsorge treffen"
    c.heirCanMakeOtherArrangements)]

def DeathCare.rules (c : DeathCare) (r : SettlementPhase) : List (Branch String) :=
  let id := r.original.continuedPool ++ " / " ++ c.matter.matter
  let time := some c.matter.point.atTime
  let alone := fact managementSource "Der nun Verstorbene war allein zur Verwaltung dieses Gesamtguts berechtigt" c.deceasedWasSoleManagerOfThisPool
  [emit "dringende-verwaltung-nach-tod-entsprechend-verpflichtend" id
    "Die für diese Konstellation als funktional entsprechend festgestellte Partei muss dringende Verwaltung bis zur anderweitigen Fürsorge des Erben ausüben."
    [managementSource,CommunityLiquidation.survivorSource] (.all [c.situation r,.deny alone,
      fact managementSource "Die persönliche Notverwaltungspflicht des Ehegatten ist in dieser besonderen Konstellation auf die hier bezeichnete Partei entsprechend anwendbar"
        c.equivalentPersonalDutyIsApplicableToThisActor]) time,
   emit "keine-notverwaltungspflicht-bei-vorheriger-alleinverwaltung-des-verstorbenen" id
    "Alleinverwaltung gerade des nun Verstorbenen schließt diese besondere Notverwaltungspflicht aus."
    [managementSource,CommunityLiquidation.deceasedSoleSource] (.all [c.situation r,alone]) time]

inductive AcquisitionCause where
  | poolRight (right : String) (alreadyApplicable : Event) (basedOnRightBelongingToThisPool : Evidence)
  | replacesPoolAsset (asset : String) (loss : Event) (legallyReplacesDestroyedDamagedOrWithheldAsset : Evidence)
  | poolTransaction (transaction : String) (performed : Event) (specificallyConcernsThisPool : Evidence)
  | elsewhere | unknown | disputed
  deriving Repr

def AcquisitionCause.source : AcquisitionCause → String
  | .poolRight .. => CommunityLiquidationAssets.rightSource
  | .replacesPoolAsset .. => CommunityLiquidationAssets.replacementSource
  | .poolTransaction .. => CommunityLiquidationAssets.transactionSource
  | _ => acquisitionSource

structure InterimAcquisition where
  acquired : String
  point : PhasePoint
  actuallyAcquiredAtTime : Evidence := .unknown
  cause : AcquisitionCause
  causePrecedesAcquisitionWithinSameTime : Evidence := .unknown
  deriving Repr

def InterimAcquisition.eventFits (a : InterimAcquisition) (event : Event) : Guard := .all [
  event.byCutoff acquisitionSource "Der zugeordnete Erwerbsgrund ist bis zum Erwerb eingetreten" a.point.atTime,
  match event.time with
  | some date => if date == a.point.atTime then
      fact acquisitionSource "Innerhalb derselben Zeitmarke ging der rechtliche Auslöser dem Erwerb voran oder fiel rechtlich mit ihm zusammen"
        a.causePrecedesAcquisitionWithinSameTime
    else .top
  | none => gap acquisitionSource "Das auslösende Ereignis und der konkrete Erwerb sind zeitlich zugeordnet"]

def InterimAcquisition.addsToPool (a : InterimAcquisition) (r : SettlementPhase) : Guard := .all [
  r.pendingAt a.point acquisitionSource,
  .check "Der durch den konkreten Vorgang erworbene Gegenstand ist bezeichnet" !a.acquired.isEmpty,
  fact acquisitionSource "Dieser Gegenstand wurde bei dem beurteilten Vorgang tatsächlich rechtlich erworben" a.actuallyAcquiredAtTime,
  match a.cause with
  | .poolRight right event proved =>
    .all [a.eventFits event,.check "Das bisherige Recht der Masse ist konkret bezeichnet" !right.isEmpty,
      fact acquisitionSource "Der Erwerb beruht auf dem konkreten Recht dieser Masse" proved]
  | .replacesPoolAsset former event proved =>
    .all [a.eventFits event,.check "Der zerstörte, beschädigte oder entzogene Gegenstand der Masse ist identifiziert" !former.isEmpty,
      fact acquisitionSource "Dieser Erwerb ist der rechtliche Ersatz für die Zerstörung, Beschädigung oder Entziehung des Gegenstands dieser Masse" proved]
  | .poolTransaction deed event proved =>
    .all [a.eventFits event,.check "Das konkrete Rechtsgeschäft ist identifiziert" !deed.isEmpty,
      fact acquisitionSource "Das Rechtsgeschäft bezieht sich auf diese ungeteilte Masse" proved]
  | .elsewhere => .bottom
  | .unknown => gap acquisitionSource "Der konkrete Erwerbsgrund und sein Bezug zu dieser ungeteilten Masse sind geprüft"
  | .disputed => fact acquisitionSource "Der Bezug des Erwerbsgrunds zu dieser Masse ist streitig" .disputed]

def InterimAcquisition.rule (a : InterimAcquisition) (r : SettlementPhase) : Branch String :=
  let source := a.cause.source
  emit "konkreter-neuer-erwerb-gehoert-zur-ungeteilten-masse" (r.original.continuedPool ++ " / " ++ a.acquired)
    "Der durch den konkret zugeordneten Rechtserwerb erlangte Gegenstand wird Teil des ungeteilten Gesamtguts."
    (if source == acquisitionSource then [source] else [acquisitionSource,source]) (a.addsToPool r) (some a.point.atTime)

structure InterimClaim where
  acquisition : InterimAcquisition
  debtor : String
  claimAgainstDebtor : Evidence := .unknown
  knowledgeTimeline : DebtorKnowledge := .unknown
  deriving Repr

def InterimClaim.bound (f : InterimClaim) (r : SettlementPhase) : Guard := .all [
  f.acquisition.addsToPool r,
  .check "Der Schuldner einer aus dem bezeichneten Rechtsgeschäft erworbenen Forderung ist konkret bezeichnet"
    (!f.debtor.isEmpty && (match f.acquisition.cause with | .poolTransaction .. => true | _ => false)),
  fact acquisitionSource "Dieser Schuldner schuldet die konkret aus dem Rechtsgeschäft erworbene Forderung" f.claimAgainstDebtor]

def InterimClaim.knowledge (f : InterimClaim) (r : SettlementPhase) (time : Tick) (earlierWithinTick : Evidence) : Guard :=
  let source := CommunityLiquidationAssets.debtorSource
  let matching (id who : String) := id == f.acquisition.acquired && who == f.debtor
  if r.lastReview < time then gap source "Der Kenntniszeitpunkt ist bis zu dieser Bewertung geprüft"
  else match f.knowledgeTimeline with
  | .observed id who stamp earliest =>
    if !matching id who then gap source "Kenntnisbeleg betrifft genau diese Forderung und diesen Schuldner"
    else match stamp.time,stamp.occurred with
    | some learned,.yes =>
      if learned < f.acquisition.point.atTime then
        fact source "Die behauptete Kenntnis der Zuordnung liegt vor der tatsächlichen Zuordnung dieser Forderung" .disputed
      else if r.lastReview < learned then gap source "Kenntniserwerb bis zur letzten Bewertung ist festgestellt"
      else if time < f.acquisition.point.atTime then .bottom
      else if learned == time then
        fact source "Die Kenntnis bestand beim konkret beurteilten Vorgang innerhalb derselben Zeitmarke bereits" earlierWithinTick
      else if learned < time then .top
      else if earliest == .yes then .bottom
      else if earliest == .disputed then fact source "Der erste Zeitpunkt des Kenntniserwerbs ist streitig" .disputed
      else gap source "Der spätere Kenntnisbeleg legt den ersten Zeitpunkt des Kenntniserwerbs noch nicht fest"
    | _,.disputed => fact source "Hinsichtlich der tatsächlichen Kenntnis der Forderungszuordnung bestehen widersprüchliche Belege" .disputed
    | _,_ => gap source "Der konkrete Zeitpunkt positiver Kenntnis der Zuordnung ist festgestellt"
  | .noneThrough id who through .yes =>
    if matching id who && time ≤ through && through ≤ r.lastReview then .bottom
    else gap source "Die bestätigte Unkenntnis deckt genau diese Forderung und den betrachteten Zeitpunkt ab"
  | .noneThrough _ _ _ .disputed | .disputed =>
    fact source "Kenntnis der Zuordnung dieser Forderung ist streitig" .disputed
  | .noneThrough _ _ _ _ | .unknown =>
    if time < f.acquisition.point.atTime then .bottom
    else gap source "Die konkrete positive Kenntnis von der Zugehörigkeit dieser Forderung ist geprüft"

def InterimClaim.opposability (f : InterimClaim) (r : SettlementPhase) (time : Tick) (earlierWithinTick : Evidence) : Branch String :=
  emit "bekannte-forderungszugehoerigkeit-wirkt-gegen-schuldner" (f.acquisition.acquired ++ " / " ++ f.debtor)
    "Der Schuldner muss die konkret zugeordnete Forderungszugehörigkeit ab der belegten Kenntnis gegen sich gelten lassen."
    [acquisitionSource,CommunityLiquidationAssets.debtorSource]
    (.all [f.bound r,f.knowledge r time earlierWithinTick]) (some time)

def InterimClaim.attribution (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer) : Guard := .all [
  f.bound r,
  match transfer with
  | .byAttribution record => .all [transfer.scope CommunityLiquidationAssets.analogySource,
      .check "Die funktionale Zuordnung betrifft dieselbe Forderung, dieselbe Masse und genau ihren Erwerbszeitpunkt"
        (record.key.claim.claim.id == f.acquisition.acquired && record.key.debtor == f.debtor &&
          record.key.toCreditor == r.original.continuedPool && record.boundary.name == f.acquisition.acquired &&
          record.boundary.atTime == f.acquisition.point.atTime && record.claim.asOf == r.lastReview)]
  | _ => .bottom]

def InterimClaim.knowledgePoint (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer) (time : Tick)
    (sameTick : Evidence) : KnowledgeAt :=
  let guard := f.knowledge r time sameTick
  let status := if guard.established then Evidence.yes
    else if guard.established false then .no
    else if guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown
  ⟨transfer.key,f.debtor,time,status⟩

def InterimClaim.firstKnowledge (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer) : FirstKnowledge :=
  match f.knowledgeTimeline with
  | .observed _ _ stamp earliest =>
    match stamp.time with
    | some first =>
      let knowledge := f.knowledgePoint r transfer first .yes
      if knowledge.knewAssignment == .yes then .acquired knowledge earliest
      else if knowledge.knewAssignment == .disputed then .disputed else .uncertain
    | none => .uncertain
  | .noneThrough id who through verified =>
    if id == f.acquisition.acquired && who == f.debtor && through ≤ r.lastReview then .unacquiredThrough through verified
    else .uncertain
  | .unknown => .uncertain
  | .disputed => .disputed

def InterimClaim.setOffFacts (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer)
    (exam : SetOffEvidence) (sameTick : Evidence) : SetOffFacts := {
  assignment := transfer
  current := exam.current
  counterclaimAcquired := exam.counterclaimAcquired
  counterclaimAcquisitionCorrectlyBound := exam.counterclaimAcquisitionCorrectlyBound
  knowledgeAtAcquisition := some (f.knowledgePoint r transfer exam.counterclaimAcquired.atTime sameTick)
  firstKnowledge := f.firstKnowledge r transfer
  counterclaimMaturity := exam.counterclaimMaturity
  assignedClaimMaturity := exam.assignedClaimMaturity
  knowledgeBeforeMaturityAtSharedTime := exam.knowledgeBeforeMaturityAtSharedTime
  maturitiesOrderedAtSharedTime := exam.maturitiesOrderedAtSharedTime
  heldCounterclaimAgainstFormer := exam.heldCounterclaimAgainstFormer
  otherSetOffRequirements := exam.otherSetOffRequirements}

def InterimClaim.forAction (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer)
    (exam : DebtorAction) (sameTick : Evidence) : Action :=
  ⟨exam.transfer,exam.id,exam.debtor,exam.other,exam.kind,exam.performedOrPending,exam.legallyAssignedAct,
    exam.occurredAfterTransferAtSharedTime,some (f.knowledgePoint r transfer exam.performedOrPending.atTime sameTick),
    exam.judgment,exam.filing⟩

def InterimClaim.protectedSetOff (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer)
    (exam : SetOffEvidence) (sameTick : Evidence) : Branch String :=
  emit "schutz-der-aufrechnung-entsprechend-406" (f.acquisition.acquired ++ " / " ++ f.debtor)
    "Die Aufrechnung ist gegenüber dieser nach § 1473 zugeordneten Masse unter den Voraussetzungen des § 406 geschützt."
    [acquisitionSource,CommunityLiquidationAssets.analogySource,AssignmentDebtorProtection.setOffSource]
    (.all [f.attribution r transfer,
      (if exam.attribution == transfer.key && exam.attributedAt == transfer.boundary.atTime then
        (f.setOffFacts r transfer exam sameTick).protectedRight
       else gap CommunityLiquidationAssets.analogySource "Die Aufrechnungslage betrifft genau diese geprüfte Forderungszuordnung")])
    (some exam.current.atTime)

def InterimClaim.protectedAction (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer)
    (exam : DebtorAction) (sameTick : Evidence) : Branch String :=
  emit "schutz-des-schuldnervorgangs-entsprechend-407" (f.acquisition.acquired ++ " / " ++ exam.id)
    "Die Masse muss den konkret zugeordneten Schuldnervorgang gegenüber dem bisherigen Gläubiger entsprechend § 407 gelten lassen."
    [acquisitionSource,CommunityLiquidationAssets.analogySource,exam.kind.source]
    (.all [f.attribution r transfer,(f.forAction r transfer exam sameTick).protectedAgainstAcquirer transfer])
    (if exam.kind == .courtJudgment then exam.judgment.map (·.finalAt.atTime) else some exam.performedOrPending.atTime)

def InterimClaim.protectedLaterAction (f : InterimClaim) (r : SettlementPhase) (transfer : Transfer)
    (earlier : DebtorAction) (later : LaterAct) (sameTick : Evidence) : Branch String :=
  emit "schutz-spaeterer-schuldnervorgang-entsprechend-408" (f.acquisition.acquired ++ " / " ++ earlier.id)
    "Die Masse muss den konkret zugeordneten Schuldnervorgang gegenüber einem weiteren Beteiligten entsprechend § 408 gelten lassen."
    [acquisitionSource,CommunityLiquidationAssets.analogySource,later.basis.source,earlier.kind.source]
    (.all [f.attribution r transfer,later.protectedAgainstEarlierAcquirer (f.forAction r transfer earlier sameTick) transfer])
    (if earlier.kind == .courtJudgment then earlier.judgment.map (·.finalAt.atTime) else some earlier.performedOrPending.atTime)

end GermanLegalLean.BGB.ContinuedCommunitySettlement
