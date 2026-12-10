import GermanLegalLean.Statutes.BGB.CommunityJointManagement

namespace GermanLegalLean.BGB.CommunityLiquidation

open FamilySupport CommunityAssetHoldings CommunityAssetAdministration
open KinshipAndParentage (Event)

abbrev settlementSource := "bgb.1471.1.1.spouses-liquidate-pool-after-community-ends"
abbrev jointSource := "bgb.1472.1.1.joint-administration-until-pool-divided"
abbrev temporarySource := "bgb.1472.2.1.prior-authority-continues-until-spouse-knows-or-should-know"
abbrev thirdSource := "bgb.1472.2.2.third-party-cannot-rely-if-aware-or-should-be-aware"
abbrev cooperationSource := "bgb.1472.3.1.spouses-must-cooperate-for-proper-administration"
abbrev conservationSource := "bgb.1472.3.1.either-spouse-may-take-necessary-conservation-measures-alone"
abbrev survivorSource := "bgb.1472.4.1.survivor-must-handle-urgent-affairs-until-heir-can-act"
abbrev deceasedSoleSource := "bgb.1472.4.2.no-survivor-duty-if-deceased-managed-alone"

inductive SettlementParties where
  | formerSpouses (bothStillHoldThisPosition : Evidence)
  | survivorAndEstate (survivor deceased representative : String) (qualifiedToRepresentEstateInSettlement : Evidence)
  | unknown | disputed
  deriving Repr

structure SettlementContext where
  review : Community
  undivided : UndividedPool
  parties : SettlementParties
  deriving Repr

def SettlementContext.phase (c : SettlementContext) (source : String) : Guard :=
  let u := c.undivided
  if u.prior.agreement.begins.time != c.review.agreement.begins.time then
    gap source "Beginn und Ende derselben ehemaligen Gütergemeinschaft sind der ungeteilten Masse zugeordnet"
  else u.applies c.review

def SettlementContext.participation (c : SettlementContext) (source : String) : Guard :=
  let marriage := c.review.marriage
  match c.parties with
  | .formerSpouses verified =>
    fact source "Die beiden Ehegatten sind die für die Auseinandersetzung rechtlich Beteiligten" verified
  | .survivorAndEstate survivor deceased representative assigned => .all [
    .check "Der überlebende und der verstorbene Ehegatte sowie die gesonderte Nachlassvertretung sind bestimmt"
      (marriage.contains survivor && marriage.contains deceased && survivor != deceased &&
        !representative.isEmpty && !marriage.contains representative),
    fact source "Der bezeichnete Beteiligte vertritt im Verfahren die Nachlassseite dieser Masse rechtswirksam" assigned]
  | .unknown => gap source "Beteiligte der Auseinandersetzung einschließlich einer etwaigen Nachlassvertretung sind bestimmt"
  | .disputed => fact source "Rechtliche Stellung der Beteiligten in der Auseinandersetzung ist streitig" .disputed

def SettlementContext.includes (c : SettlementContext) (person : String) (source : String) : Guard := .all [
  c.participation source,
  match c.parties with
  | .formerSpouses _ => .check "Die bezeichnete Person ist einer der beiden Ehegatten" (c.review.marriage.contains person)
  | .survivorAndEstate surviving _ representative _ =>
    .check "Die bezeichnete Person ist der überlebende Ehegatte oder rechtswirksam auf Nachlassseite beteiligt"
      (person == surviving || person == representative)
  | _ => gap source "Die Beteiligtenstellung dieser Person ist in der Auseinandersetzung geprüft"]

def SettlementContext.settlementObligation (c : SettlementContext) : Guard :=
  .all [c.phase settlementSource,c.participation settlementSource]

def SettlementContext.jointAdministration (c : SettlementContext) : Guard :=
  .all [c.phase jointSource,c.participation jointSource]

def SettlementContext.rules (c : SettlementContext) : List (Branch String) :=
  let subject := c.review.marriage.marriage ++ " / " ++ c.review.agreement.contract.id
  [emit "nach-beendigung-ist-gesamtgut-auseinanderzusetzen" subject
    "Nach Beendigung der bezeichneten Gütergemeinschaft haben sich die rechtlich Beteiligten über die konkret noch ungeteilte Masse auseinanderzusetzen."
    [settlementSource] c.settlementObligation c.undivided.ended.time,
   emit "bis-auseinandersetzung-ist-gesamtgut-gemeinschaftlich-zu-verwalten" subject
    "Die noch ungeteilte Masse wird bis zur Auseinandersetzung durch die zuständigen Beteiligten grundsätzlich gemeinschaftlich verwaltet."
    [jointSource] c.jointAdministration (some c.review.reviewedAt)]

structure PreviousArrangement where
  historical : Community
  mode : CommunityAssetAdministration.ManagementChoice
  appliedImmediatelyBeforeTermination : Evidence := .unknown
  deriving Repr

def PreviousArrangement.bound (p : PreviousArrangement) (c : SettlementContext) (source : String) : Guard :=
  let historical := p.historical
  let prior := c.undivided.prior
  if historical.marriage != prior.marriage || historical.agreement.contract.id != prior.agreement.contract.id ||
      historical.agreement.begins.time != prior.agreement.begins.time || historical.reviewedAt != prior.reviewedAt then
    gap source "Die frühere Verwaltungsregelung gehört zum letzten festgestellten Zeitraum derselben Gütergemeinschaft"
  else .all [historical.active source,.any [p.mode.explicit historical,p.mode.fallback],
    fact source "Die bezeichnete Verwaltungsregelung galt bis unmittelbar vor Beendigung" p.appliedImmediatelyBeforeTermination]

structure EndAwareness where
  agreement : String
  action : String
  observer : String
  atTime : Tick
  knewOfTermination : Evidence := .unknown
  legallyShouldHaveKnown : Evidence := .unknown
  deriving Repr

def EndAwareness.knowsOrShouldKnow (k : EndAwareness) (c : SettlementContext)
    (action person source : String) : Guard :=
  if k.agreement != c.review.agreement.contract.id || k.action != action || k.observer != person ||
      k.atTime != c.review.reviewedAt then
    gap source "Kenntnis und rechtlich gebotene Kenntnis sind dieser Person zum Vorgang und maßgeblichen Zeitpunkt zugeordnet"
  else .any [
    fact source "Diese Person kannte die Beendigung der konkret bezeichneten Gütergemeinschaft" k.knewOfTermination,
    fact source "Diese Person musste die Beendigung der konkret bezeichneten Gütergemeinschaft bei diesem Vorgang kennen"
      k.legallyShouldHaveKnown]

structure TemporaryReview where
  settlement : SettlementContext
  action : String
  actor : String
  prior : PreviousArrangement
  awareness : Option EndAwareness := none
  isManagementOfExactlyThisPool : Evidence := .unknown
  exactActWithinEarlierPowersOfThisSpouse : Evidence := .unknown
  deriving Repr

def TemporaryReview.priorPower (r : TemporaryReview) : Guard :=
  let source := temporarySource
  .all [r.settlement.phase source,r.settlement.includes r.actor source,r.prior.bound r.settlement source,
    .check "Vorgang und handelnder Ehegatte sind der früheren Gütergemeinschaft zugeordnet"
      (!r.action.isEmpty && r.settlement.review.marriage.contains r.actor),
    fact source "Der bezeichnete Vorgang betrifft die Verwaltung genau dieser ungeteilten Masse" r.isManagementOfExactlyThisPool,
    fact source "Der Ehegatte durfte den konkreten Vorgang nach den bis dahin geltenden Befugnissen in genau dieser Weise vornehmen"
      r.exactActWithinEarlierPowersOfThisSpouse]

def TemporaryReview.knows (r : TemporaryReview) : Guard :=
  match r.awareness with
  | some k => k.knowsOrShouldKnow r.settlement r.action r.actor temporarySource
  | none => gap temporarySource "Kenntnis oder Kennenmüssen der wirksamen Beendigung ist für diesen Ehegatten geprüft"

def TemporaryReview.mayContinue (r : TemporaryReview) : Guard := .all [r.priorPower,.deny r.knows]

def TemporaryReview.rule (r : TemporaryReview) : Branch String :=
  emit "fruehere-verwaltungsbefugnis-wirkt-ohne-kenntnis-fuer-diesen-vorgang-fort"
    (r.action ++ " / " ++ r.actor)
    "Der Ehegatte darf den konkret zugeordneten Vorgang nach bisheriger Verwaltungsbefugnis vornehmen, solange er die Beendigung weder kennt noch kennen muss."
    [temporarySource] r.mayContinue (some r.settlement.review.reviewedAt)

structure ThirdReliance where
  temporary : TemporaryReview
  third : String
  undertaken : Event
  awareness : Option EndAwareness := none
  legallyRelevantTransactionWithThisThird : Evidence := .unknown
  protectionDespiteLossOfActualPriorPower : Evidence := .unknown
  deriving Repr

def ThirdReliance.bound (r : ThirdReliance) : Guard :=
  let c := r.temporary.settlement
  .all [c.phase thirdSource,
    .check "Der konkrete Geschäftspartner ist als Dritter bezeichnet"
      (!r.third.isEmpty && !c.review.marriage.contains r.third),
    r.undertaken.byCutoff thirdSource "Vornahme des konkreten Rechtsgeschäfts ist festgestellt" c.review.reviewedAt,
    (if r.undertaken.time == some c.review.reviewedAt then .top
     else gap thirdSource "Bewertung und Kenntnis betreffen genau den Zeitpunkt der Vornahme dieses Rechtsgeschäfts"),
    fact thirdSource "Das gegenüber dem Dritten konkret zugeordnete Rechtsgeschäft ist vorgenommen worden"
      r.legallyRelevantTransactionWithThisThird]

def ThirdReliance.knows (r : ThirdReliance) : Guard :=
  match r.awareness with
  | some k => k.knowsOrShouldKnow r.temporary.settlement r.temporary.action r.third thirdSource
  | none => gap thirdSource "Kenntnis oder Kennenmüssen der wirksamen Beendigung ist für diesen Dritten geprüft"

def ThirdReliance.excluded (r : ThirdReliance) : Guard := .all [r.bound,r.knows]

def ThirdReliance.canInvoke (r : ThirdReliance) : Guard :=
  .all [r.bound,r.temporary.priorPower,.deny r.knows,
    .any [r.temporary.mayContinue,
      fact thirdSource "Eine gesonderte rechtliche Beurteilung bestätigt Drittvertrauen auch nach eigenem Kenntniserwerb des Ehegatten"
        r.protectionDespiteLossOfActualPriorPower]]

def ThirdReliance.rules (r : ThirdReliance) : List (Branch String) :=
  let subject := r.temporary.action ++ " / " ++ r.third
  let time := r.undertaken.time
  [emit "dritter-kann-fruehere-befugnis-bei-kenntnis-der-beendigung-nicht-geltend-machen" subject
    "Der Dritte kann sich bei diesem Rechtsgeschäft wegen Kenntnis oder Kennenmüssens der Beendigung nicht auf die Fortwirkung berufen."
    [thirdSource] r.excluded time,
   emit "dritter-kann-unter-den-geprueften-voraussetzungen-fruehere-befugnis-geltend-machen" subject
    "Der Dritte kann sich bei dem konkret zugeordneten Rechtsgeschäft unter den geprüften Voraussetzungen auf die frühere Befugnis berufen."
    [thirdSource] r.canInvoke time]

structure NecessaryMeasure where
  settlement : SettlementContext
  measure : String
  actor : String
  counterparty : String
  requiredForProperAdministration : Evidence := .unknown
  neededToConserveTheUndividedPool : Evidence := .unknown
  deriving Repr

def NecessaryMeasure.cooperationDuty (r : NecessaryMeasure) : Guard := .all [
  r.settlement.phase cooperationSource,r.settlement.includes r.actor cooperationSource,
  r.settlement.includes r.counterparty cooperationSource,
  .check "Zugeordnete Maßnahme und der andere Beteiligte sind bezeichnet" (!r.measure.isEmpty && r.actor != r.counterparty),
  fact cooperationSource "Die konkret bezeichnete Mitwirkung ist zur ordnungsmäßigen Verwaltung dieser Masse erforderlich"
    r.requiredForProperAdministration]

def NecessaryMeasure.mayConserveAlone (r : NecessaryMeasure) : Guard := .all [
  r.settlement.phase conservationSource,r.settlement.includes r.actor conservationSource,
  .check "Die konkret notwendige Erhaltungsmaßnahme ist bezeichnet" !r.measure.isEmpty,
  fact conservationSource "Gerade diese Maßnahme ist zur Erhaltung der konkret noch ungeteilten Masse notwendig"
    r.neededToConserveTheUndividedPool]

def NecessaryMeasure.rules (r : NecessaryMeasure) : List (Branch String) :=
  let subject := r.measure ++ " / " ++ r.actor
  let time := some r.settlement.review.reviewedAt
  [emit "mitwirkung-an-der-ordnungsgemaessen-verwaltung-der-ungeteilten-masse-geschuldet" subject
    "Der konkret bezeichnete Beteiligte ist dem anderen gegenüber zu der notwendigen Mitwirkung an der ordnungsmäßigen Verwaltung verpflichtet."
    [cooperationSource] r.cooperationDuty time,
   emit "notwendige-erhaltung-der-ungeteilten-masse-auch-allein-zulaessig" subject
    "Die zur Erhaltung dieser Masse notwendige Maßnahme kann der bezeichnete Beteiligte allein treffen."
    [conservationSource] r.mayConserveAlone time]

inductive HeirCare where
  | noneCanActYet (atTime : Tick) (actuallyVerified : Evidence)
  | firstAbleSince (heir : String) (firstLegalAbilityStarted : Event) (qualifiedAndFirstToBeAble : Evidence)
  | unknown | disputed
  deriving Repr

structure AfterDeathReview where
  settlement : SettlementContext
  deceased : String
  survivor : String
  death : Event
  undertaking : String
  prior : PreviousArrangement
  heirCare : HeirCare
  deathEndedPreciselyThisCommunity : Evidence := .unknown
  necessaryForProperAdministration : Evidence := .unknown
  delayCausesDanger : Evidence := .unknown
  deriving Repr

def AfterDeathReview.deathRoles (r : AfterDeathReview) : Guard :=
  let source := survivorSource
  match r.settlement.parties with
  | .survivorAndEstate survivor deceased _ _ =>
    if r.survivor == survivor && r.deceased == deceased then .top
    else fact source "Verstorbener und Überlebender sind für denselben Todesfall in den beiden Fallbelegen widersprüchlich zugeordnet" .disputed
  | .formerSpouses .yes =>
    fact source "Die Nachlassfolge und die fortbestehende persönliche Beteiligung beider Ehegatten widersprechen einander" .disputed
  | _ => .top

def AfterDeathReview.urgent (r : AfterDeathReview) : Guard :=
  let c := r.settlement
  let source := survivorSource
  .all [c.phase source,
    .check "Verstorbener, Überlebender und konkret erforderlicher Vorgang sind bezeichnet"
      (c.review.marriage.contains r.deceased && c.review.marriage.contains r.survivor && r.deceased != r.survivor &&
        !r.undertaking.isEmpty),
    r.death.byCutoff source "Der Tod des anderen Ehegatten ist festgestellt" c.review.reviewedAt,
    (if r.death.time.isSome && r.death.time == c.undivided.ended.time then .top
     else gap source "Die Beendigung der konkreten Gütergemeinschaft ist diesem Todesfall zeitlich zugeordnet"),
    fact source "Der konkret zugeordnete Todesfall hat diese Gütergemeinschaft beendet" r.deathEndedPreciselyThisCommunity,
    r.deathRoles,
    fact source "Der bezeichnete Vorgang ist zur ordnungsmäßigen Verwaltung des ungeteilten Gesamtguts erforderlich"
      r.necessaryForProperAdministration,
    fact source "Der bezeichnete Vorgang kann ohne Gefahr nicht aufgeschoben werden" r.delayCausesDanger]

def AfterDeathReview.heirAlreadyAble (r : AfterDeathReview) : Guard :=
  let source := survivorSource
  let now := r.settlement.review.reviewedAt
  match r.heirCare with
  | .noneCanActYet atTime checked =>
    if atTime != now then gap source "Die Fähigkeit eines Erben zur anderweitigen Fürsorge ist zum maßgeblichen Zeitpunkt geprüft"
    else match checked with
    | .yes => fact source "Für die vorliegende Angelegenheit kann noch kein Erbe anderweit Fürsorge treffen" .no
    | .disputed => fact source "Ob ein Erbe in dieser Angelegenheit Fürsorge treffen kann, ist streitig" .disputed
    | _ => gap source "Ob ein Erbe bereits anderweit Fürsorge treffen kann, ist geprüft"
  | .firstAbleSince heir available qualifies =>
    if heir.isEmpty then gap source "Der erste rechtlich zur anderweitigen Fürsorge fähige Erbe ist bestimmt"
    else match qualifies,available.occurred with
    | .disputed,_ | _,.disputed => fact source "Befugnis oder zeitlicher Eintritt der anderweitigen Fürsorgemöglichkeit ist streitig" .disputed
    | .yes,.yes => .all [
      fact source "Der bezeichnete Erbe kann als erster rechtlich hinreichend für diese Angelegenheit Fürsorge treffen" .yes,
      available.byCutoff source "Die erste anderweitige Fürsorgemöglichkeit besteht zum maßgeblichen Zeitpunkt" now,
      (match available.time,r.death.time with
      | some able,some death =>
        if death ≤ able then .top
        else fact source "Die als erbrechtlich wirksam bezeichnete Fürsorgemöglichkeit liegt vor dem konkret zugeordneten Todesfall" .disputed
      | _,_ => gap source "Die Fürsorgemöglichkeit des Erben und der Todesfall sind zeitlich zugeordnet")]
    | _,_ => gap source "Ein ungeeigneter einzelner Kandidat lässt offen, wann ein Erbe für die Angelegenheit sorgen kann"
  | .unknown => gap source "Ob für die konkrete Angelegenheit bereits anderweitige Fürsorge durch Erben möglich ist, ist geprüft"
  | .disputed => fact source "Fürsorgemöglichkeit der Erben ist streitig" .disputed

def AfterDeathReview.deceasedWasSoleManager (r : AfterDeathReview) : Guard :=
  let source := deceasedSoleSource
  .all [r.prior.bound r.settlement source,
    match r.prior.mode.mode r.prior.historical with
    | some (.sole person) => .check "Der Verstorbene verwaltete das Gesamtgut unmittelbar vor dem Todesfall allein" (person == r.deceased)
    | some .joint => .bottom
    | none => gap source "Art der Verwaltung und gegebenenfalls die allein verwaltende Person unmittelbar vor dem Tod sind geprüft"]

def AfterDeathReview.survivorMustAct (r : AfterDeathReview) : Guard :=
  .all [r.urgent,.deny r.heirAlreadyAble,.deny r.deceasedWasSoleManager]

def AfterDeathReview.survivorExcused (r : AfterDeathReview) : Guard :=
  .all [r.urgent,.deny r.heirAlreadyAble,r.deceasedWasSoleManager]

def AfterDeathReview.rules (r : AfterDeathReview) : List (Branch String) :=
  let subject := r.undertaking ++ " / " ++ r.survivor
  let time := some r.settlement.review.reviewedAt
  [emit "ueberlebender-ehegatte-fuehrt-notwendiges-dringendes-geschaeft" subject
    "Der überlebende Ehegatte hat das konkrete notwendige und dringende Verwaltungsgeschäft zu führen, bis der Erbe anderweit Fürsorge treffen kann."
    [survivorSource] r.survivorMustAct time,
   emit "pflicht-zur-uebergangsverwaltung-entfaellt-bei-alleinverwaltung-des-verstorbenen" subject
    "Die bezeichnete Pflicht zur dringenden Übergangsverwaltung entfällt wegen der vorherigen Alleinverwaltung des Verstorbenen."
    [deceasedSoleSource] r.survivorExcused time]

end GermanLegalLean.BGB.CommunityLiquidation
