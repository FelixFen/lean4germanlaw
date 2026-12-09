import GermanLegalLean.Statutes.BGB.EstateInventory
import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.OwnershipExpenseClaims

namespace GermanLegalLean.BGB.InheritanceRecovery

open InheritanceAcceptance (Observed)
open EstateInterimAdministration (Estate)
open EstateLiabilities (Party)
open EstateInventory (Clock)

private def recoveryId := "bgb.2018.1.recover-what-was-obtained-as-apparent-heir"
private def replacementId := "bgb.2019.1.1.acquisition-with-estate-funds"
private def debtorKnowledgeId := "bgb.2019.2.1.debtor-knowledge-of-estate-attribution"
private def debtorAnalogyId := "bgb.2019.2.1.corresponding-debtor-defenses"
private def drawnUsesId := "bgb.2020.1.drawn-estate-benefits"
private def ownedFruitId := "bgb.2020.1.fruits-owned-by-estate-possessor"
private def enrichmentId := "bgb.2021.1.enrichment-if-return-impossible"
private def costId := "bgb.2022.1.1.expenses-and-enrichment-offset"
private def costProceduresId := "bgb.2022.1.2.corresponding-expense-procedures"
private def includedCostsId := "bgb.2022.2.1.estate-charges-and-debt-payments"
private def independentCostsId := "bgb.2022.3.1.wider-non-item-expense-claims"
private def litigationDamageId := "bgb.2023.1.1.property-damage-after-pendency"
private def litigationUsesId := "bgb.2023.2.1.uses-and-expenses-after-pendency"
private def initialBadFaithId := "bgb.2024.1.bad-faith-at-beginning-of-estate-possession"
private def laterKnowledgeId := "bgb.2024.2.later-knowledge-of-no-inheritance-right"
private def delayId := "bgb.2024.3.further-delay-liability-preserved"
private def tortId := "bgb.2025.1.tort-rules-for-crime-or-forbidden-self-help"
private def goodFaithExceptionId := "bgb.2025.2.good-faith-and-heirs-actual-possession"
private def prescriptionId := "bgb.2026.1.no-reliance-on-prescription-while-recovery-unbarred"
private def disclosureId := "bgb.2027.1.1.disclosure-of-estate-and-whereabouts"
private def otherHolderDisclosureId := "bgb.2027.2.1.disclosure-by-early-third-party-possessor"
private def setoffAnalogyId := "bgb.406.1.inheritance-setoff-reference"
private def operationAnalogyId := "bgb.407.1.1.inheritance-operation-reference"
private def judgmentAnalogyId := "bgb.407.2.1.inheritance-judgment-reference"
private def repeatTransferAnalogyId := "bgb.408.1.1.inheritance-repeat-assignment-reference"
private def equivalentTransferAnalogyId := "bgb.408.2.1.inheritance-equivalent-transfer-reference"
private def otherEnrichmentId := "bgb.818.1.1.inheritance-benefits-and-replacements-reference"
private def valueEnrichmentId := "bgb.818.2.1.inheritance-value-replacement-reference"
private def surplusEnrichmentId := "bgb.818.3.1.inheritance-remaining-enrichment-reference"
private def specialEnrichmentId := "bgb.818.4.1.inheritance-heightened-enrichment-reference"
private def enrichmentKnowledgeId := "bgb.819.1.1.inheritance-enrichment-knowledge-reference"

private def branch (id subject outcome : String) (sources : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, time⟩

private def packageCase (c : Estate) (findings : List (Branch String)) (issues : List String) : PackageCase :=
  let premises := (findings.flatMap (·.guard.premises)).eraseDups
  let issues := issues ++ if premises.any (·.evidence == .disputed) then
    ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else []
  ⟨c.id, c.description, findings, some c.asOf, premises, issues⟩

private def unresolved (label : String) (state : Evidence) (refs : List String) : Guard :=
  .fact label (if state == .disputed then .disputed else .unknown) refs

private def ordering (label : String) (a b : Option Tick) (strict : Bool) (refs : List String) : Guard :=
  match a, b with
  | some a, some b => if strict && a == b then
      .fact (label ++ ": Reihenfolge bei gleicher Zeitmarke offen") .unknown refs
    else .check s!"{label}: t={a} {if strict then "<" else "≤"} t={b}"
      (if strict then a < b else a ≤ b)
  | _, _ => .fact (label ++ ": Zeitpunkte sind festgestellt") .unknown refs

structure Matter where
  context : Estate
  heir : Party
  possessor : String
  recovery : String
  presentHeirClaimForEstate : Evidence := .unknown
  deriving Repr

def Matter.checked (m : Matter) (t : Tick) (refs : List String) : Guard := .all [
  m.context.contextAt t,
  m.heir.qualified m.context refs,
  .check "Betroffene Personen und Erbschaftsanspruch sind bezeichnet"
    (!m.possessor.isEmpty && !m.recovery.isEmpty && m.possessor != m.heir.heir),
  .fact "Geltendmachungsberechtigung des bezeichneten wirklichen Erben in genau diesem Umfang ist festgestellt"
    m.presentHeirClaimForEstate refs]

inductive AssetKind where
  | thing (identity : Possession.Thing)
  | receivable (debtor : String)
  | otherRight
  | unknown
  deriving Repr

structure Asset where
  id : String
  estate : String
  kind : AssetKind
  deriving Repr

def Asset.checked (a : Asset) (m : Matter) (refs : List String) : Guard := .all [
  .check "Vermögensgegenstand ist bezeichnet und dem geprüften Nachlass zugeordnet"
    (!a.id.isEmpty && a.estate == m.context.estate),
  match a.kind with
  | .thing thing => .check "Sache ist mit dem geprüften Gegenstand identisch" (thing.id == a.id)
  | .receivable debtor => .check "Schuldner der Nachlassforderung ist bezeichnet" !debtor.isEmpty
  | .otherRight => .top
  | .unknown => .fact "Art des bezeichneten Erbschaftsgegenstands ist festgestellt" .unknown refs]

def Asset.thing (a : Asset) (refs : List String) : Guard := match a.kind with
  | .thing thing => .check "Betroffener Gegenstand ist gerade die bezeichnete Sache" (a.id == thing.id)
  | .unknown => .fact "Sachqualität des Gegenstands festgestellt" .unknown refs
  | _ => .bottom

structure PossessionOrigin where
  item : Asset
  obtainedBy : String
  obtained : Observed := {}
  fromEstate : Evidence := .unknown
  cameByClaimingOwnInheritance : Evidence := .unknown
  lacksAssertedInheritanceRight : Evidence := .unknown
  deriving Repr

def PossessionOrigin.holder (p : PossessionOrigin) (m : Matter) (t : Tick) : Guard := .all [
  m.checked t [recoveryId], p.item.checked m [recoveryId],
  .check "Vorgang betrifft den bezeichneten Erbschaftsbesitzer" (p.obtainedBy == m.possessor),
  m.context.observe p.obtained "Die Person hat etwas aus der Erbschaft tatsächlich erlangt" t [recoveryId],
  .fact "Das Erlangte stammte im maßgeblichen Umfang aus dieser Erbschaft" p.fromEstate [recoveryId],
  .fact "Gerade die Annahme eines eigenen Erbrechts trug diesen Erwerb" p.cameByClaimingOwnInheritance [recoveryId],
  .fact "Das als Erwerbsgrund angenommene eigene Erbrecht besteht in diesem Umfang in Wirklichkeit nicht"
    p.lacksAssertedInheritanceRight [recoveryId]]

structure Surrogation where
  item : Asset
  tracedMeans : Asset
  acquiredBy : String
  acquired : Observed := {}
  acquiredByLegalTransaction : Evidence := .unknown
  meansBelongedToEstateThen : Evidence := .unknown
  legallyAllocatedToTracedMeans : Evidence := .unknown
  deriving Repr

def Surrogation.attributed (s : Surrogation) (m : Matter) (p : PossessionOrigin) (t : Tick) : Guard := .all [
  p.holder m t, s.item.checked m [replacementId], s.tracedMeans.checked m [replacementId],
  .check "Rechtsgeschäftlicher Erwerb betrifft den Erbschaftsbesitzer und einen Ersatzgegenstand"
    (s.acquiredBy == m.possessor && s.item.id != s.tracedMeans.id),
  m.context.observe s.acquired "Der bezeichnete Ersatzgegenstand ist tatsächlich erworben" t [replacementId],
  ordering "Beginn des Erbschaftsbesitzes spätestens bei dem Ersatzgeschäft"
    p.obtained.time s.acquired.time false [replacementId],
  .fact "Rechtsgeschäft führte wirksam zu genau diesem Erwerb" s.acquiredByLegalTransaction [replacementId],
  .fact "Die bezeichneten Mittel gehörten im Erwerbszeitpunkt zur Erbschaft"
    s.meansBelongedToEstateThen [replacementId],
  .fact "Erwerb ist gerade dem Einsatz der bezeichneten Erbschaftsmittel rechtlich zuzurechnen"
    s.legallyAllocatedToTracedMeans [replacementId]]

structure DirectAcquisition where
  item : Asset
  acquiredBy : String
  acquired : Observed := {}
  acquiredFromEstateAsApparentHeir : Evidence := .unknown
  deriving Repr

inductive Attribution where
  | original
  | furtherReceipt (record : DirectAcquisition)
  | surrogate (record : Surrogation)
  deriving Repr

def Attribution.item (a : Attribution) (p : PossessionOrigin) : Asset := match a with
  | .original => p.item
  | .furtherReceipt r => r.item
  | .surrogate r => r.item

def Attribution.since (a : Attribution) (p : PossessionOrigin) : Option Tick := match a with
  | .original => p.obtained.time
  | .furtherReceipt r => r.acquired.time
  | .surrogate r => r.acquired.time

def Attribution.qualifies (a : Attribution) (m : Matter) (p : PossessionOrigin) (t : Tick) : Guard := match a with
  | .original => p.holder m t
  | .furtherReceipt r => .all [p.holder m t, r.item.checked m [recoveryId],
    .check "Weiterer Erwerb stammt vom bezeichneten Erbschaftsbesitzer" (r.acquiredBy == m.possessor),
    m.context.observe r.acquired "Weiterer Gegenstand wurde tatsächlich aus der Erbschaft erlangt" t [recoveryId],
    ordering "Beginn des Erbschaftsbesitzes spätestens beim weiteren Erwerb" p.obtained.time r.acquired.time false [recoveryId],
    .fact "Weiterer Erwerb beruht gerade auf derselben in Wirklichkeit fehlenden Erbenstellung"
      r.acquiredFromEstateAsApparentHeir [recoveryId]]
  | .surrogate s => s.attributed m p t

structure Recovery where
  matter : Matter
  entry : PossessionOrigin
  attribution : Attribution := .original
  deriving Repr

def Recovery.item (r : Recovery) : Asset := r.attribution.item r.entry

def Recovery.since (r : Recovery) : Option Tick := r.attribution.since r.entry

def Recovery.scope (r : Recovery) (t : Tick) : Guard :=
  r.attribution.qualifies r.matter r.entry t

inductive Ability where
  | canReturn (verified : Evidence)
  | cannotReturn (loss : Observed) (verified : Evidence)
  | unsettled
  | disputed
  deriving Repr

def Ability.inKind (a : Ability) (m : Matter) : Guard := match a with
  | .canReturn verified => .fact "Konkrete Herausgabe ist noch möglich und steht aus" verified [recoveryId]
  | .cannotReturn event verified => .all [.deny (.all [
      m.context.observe event "Unmöglichkeit der Rückgabe ist tatsächlich eingetreten" m.context.asOf [enrichmentId],
      .fact "Mangelnde Herausgabefähigkeit ist für diesen Gegenstand festgestellt" verified [enrichmentId]]),
    .fact "Anderweitiger Befund einer noch möglichen Rückgabe liegt vor" .unknown [recoveryId]]
  | .unsettled => .fact "Konkrete Herausgabefähigkeit und ausstehende Rückgabe festgestellt" .unknown [recoveryId]
  | .disputed => .fact "Konkrete Herausgabefähigkeit ist widersprüchlich festgestellt" .disputed [recoveryId]

def Ability.impossible (a : Ability) (m : Matter) : Guard := match a with
  | .cannotReturn event verified => .all [
    m.context.observe event "Herausgabe dieses Gegenstands ist unmöglich geworden" m.context.asOf [enrichmentId],
    .fact "Im geprüften Umfang ist der Erbschaftsbesitzer bei Bewertung zur Herausgabe außerstande"
      verified [enrichmentId]]
  | .canReturn .yes => .bottom
  | .canReturn e => unresolved "Herausgabefähigkeit bei Bewertung festgestellt" e [enrichmentId]
  | .unsettled => .fact "Unmöglichkeit der Herausgabe ist geklärt" .unknown [enrichmentId]
  | .disputed => .fact "Unmöglichkeit der Herausgabe ist widersprüchlich festgestellt" .disputed [enrichmentId]

def Recovery.findings (r : Recovery) (a : Ability) : List (Branch String) :=
  let m := r.matter
  let item := r.item
  let canReturn := match a, r.since with
  | .cannotReturn loss .yes, some start =>
    if loss.occurred == .yes && loss.time.any (· < start) then
      .fact "Zeitpunkt des behaupteten Hindernisses liegt vor Erlangung dieses Gegenstands" .disputed [enrichmentId]
    else a.inKind m
  | _, _ => a.inKind m
  [branch "recovery-against-apparent-unentitled-heir" item.id
    "Der Erbschaftsanspruch des bezeichneten Erben erfasst das in diesem Umfang aus der Erbschaft Erlangte."
    [recoveryId] (r.scope m.context.asOf),
   branch "recovery-in-kind-outstanding" item.id
    "Die noch mögliche konkrete Herausgabe aus dem Erbschaftsanspruch steht aus."
    [recoveryId] (.all [r.scope m.context.asOf, canReturn])] ++
  (match r.attribution with
  | .surrogate s => [branch "transactional-surrogate-belongs-to-estate" item.id
      "Der rechtsgeschäftlich mit Erbschaftsmitteln erworbene Gegenstand gilt als aus dieser Erbschaft erlangt."
      [replacementId] (s.attributed m r.entry m.context.asOf) s.acquired.time]
  | _ => [])

namespace Debtor

inductive Knowledge where
  | learned (when : Observed) (actualKnowledge : Evidence)
  | noneThrough (through : Tick) (complete : Evidence)
  | unsettled
  | disputed
  deriving Repr

structure Context where
  matter : Matter
  entry : PossessionOrigin
  acquisition : Surrogation
  debtor : String
  receivable : String
  knowledge : Knowledge := .unsettled
  deriving Repr

def Context.scope (f : Context) : Guard := .all [
  f.acquisition.attributed f.matter f.entry f.matter.context.asOf,
  .check "Die Schuldnerprüfung betrifft genau die durch Ersatzgeschäft erworbene Forderung"
    (f.receivable == f.acquisition.item.id),
  match f.acquisition.item.kind with
  | .receivable debtor => .check "Bezeichneter Schuldner ist gerade Schuldner der Surrogatforderung"
      (!f.debtor.isEmpty && f.debtor == debtor)
  | .unknown => .fact "Ersatzgegenstand und Schuldner der Forderung bestimmt" .unknown [debtorKnowledgeId]
  | _ => .bottom]

def Context.learnedBy (f : Context) (t : Tick) : Guard := match f.knowledge with
  | .learned event verified =>
    let ref := [debtorKnowledgeId]
    if verified != .yes || event.occurred != .yes then
      unresolved "Erste tatsächliche Kenntnis gerade dieser Nachlasszugehörigkeit ist festgestellt"
        (if verified == .disputed || event.occurred == .disputed then .disputed else .unknown) ref
    else match f.acquisition.acquired.time, event.time with
      | some atAcquisition, some atLearning =>
        if atLearning < atAcquisition then
          .fact "Zeitpunkt der Kenntnis liegt vor Entstehung der konkreten Forderungszuordnung" .disputed ref
        else f.matter.context.observe event "Schuldner erlangte erstmals tatsächliche Kenntnis von der konkreten Nachlasszugehörigkeit" t ref
      | _, _ => .fact "Entstehung und erste Kenntnis dieser Forderungszuordnung sind zeitlich festgestellt" .unknown ref
  | .noneThrough limit .yes => if t ≤ limit then .bottom else
      .fact "Kenntnisstand nach Ende der belegten Zeitspanne ist offen" .unknown [debtorKnowledgeId]
  | .noneThrough _ e => unresolved "Kenntnisstand im relevanten Zeitraum geprüft" e [debtorKnowledgeId]
  | .unsettled => .fact "Kenntnisstand des Schuldners für diese Forderung offen" .unknown [debtorKnowledgeId]
  | .disputed => .fact "Kenntnisstand zu dieser Forderung widersprüchlich" .disputed [debtorKnowledgeId]

structure Setoff where
  counterclaim : String
  counterclaimAgainst : String
  counterclaimAcquired : Observed := {}
  counterclaimMatured : Observed := {}
  estateClaimMaturity : Option Tick := none
  otherRequirements : Evidence := .unknown
  deriving Repr

def Context.extraMaturityBar (f : Context) (r : Setoff) : Guard :=
  match r.counterclaimMatured.time with
  | none => .fact "Gegenforderung und Fälligkeit in Bezug auf Kenntnis verglichen" .unknown [debtorAnalogyId]
  | some t => .all [
    (match f.knowledge with
     | .learned event .yes => if event.occurred == .yes then
         .all [f.learnedBy t, ordering
           "Gegenforderung wurde erst nach Erlangung der Kenntnis fällig" event.time (some t) true [debtorAnalogyId]]
       else f.learnedBy t
     | _ => f.learnedBy t),
    ordering "Gegenforderung wurde später fällig als die Nachlassforderung"
      r.estateClaimMaturity (some t) true [debtorAnalogyId]]

def Context.setoffProtected (f : Context) (r : Setoff) : Guard :=
  let c := f.matter.context
  .all [f.scope,
    .check "Bezeichnete Gegenforderung besteht gegen gerade den bisherigen Forderungsinhaber"
      (!r.counterclaim.isEmpty && r.counterclaimAgainst == f.matter.possessor),
    r.counterclaimAcquired.byTime "Gegenforderung wurde tatsächlich erworben" c.asOf [debtorAnalogyId],
    r.counterclaimMatured.byTime "Gegenforderung ist tatsächlich fällig geworden" c.asOf [debtorAnalogyId],
    .fact "Übrige Voraussetzungen und Reichweite der Aufrechnung sind geprüft" r.otherRequirements [debtorAnalogyId, setoffAnalogyId],
    (match r.counterclaimAcquired.time with
     | some t => .deny (f.learnedBy t)
     | none => .fact "Kenntnisstand bei Erwerb der Gegenforderung bestimmt" .unknown [debtorAnalogyId]),
    .deny (f.extraMaturityBar r)]

inductive NextBasis where
  | assignedAgain | transferredByCourt | acknowledgedStatutoryTransfer
  deriving Repr

inductive ApparentRecipient where
  | originalHolder
  | later (person : String) (origin : NextBasis) (claimedTransfer : Observed) (correspondingBasisVerified : Evidence)
  deriving Repr

inductive OperationKind where
  | discharge | transaction | judgment
  deriving Repr

structure Operation where
  kind : OperationKind
  recipient : ApparentRecipient
  person : String
  debtor : String
  receivable : String
  occurred : Observed := {}
  transactionOrPendencyVerified : Evidence := .unknown
  finalJudgment : Observed := {}
  finalJudgmentAboutThisClaim : Evidence := .unknown
  deriving Repr

def Context.operationProtected (f : Context) (o : Operation) : Guard :=
  let m := f.matter
  let c := m.context
  let baseSource := match o.kind with | .judgment => judgmentAnalogyId | _ => operationAnalogyId
  let refs := [debtorAnalogyId, baseSource] ++ (match o.recipient with
     | .originalHolder => []
     | .later _ .assignedAgain _ _ => [repeatTransferAnalogyId]
     | .later _ _ _ _ => [equivalentTransferAnalogyId])
  .all [f.scope, .check "Schuldner, Forderung und Geschäftspartner bezeichnen den geprüften Vorgang"
      (o.debtor == f.debtor && o.receivable == f.receivable),
    c.observe o.occurred "Leistung, Rechtsgeschäft oder Eintritt der Rechtshängigkeit ist belegt" c.asOf refs,
    .fact "Leistung, Abschluss des Geschäfts oder Rechtshängigkeit betrifft diese Forderung in wirksamem Umfang"
      o.transactionOrPendencyVerified refs,
    (match o.recipient with
     | .originalHolder => .all [.check "Gegenseite ist der bisherige Scheininhaber der Forderung" (o.person == m.possessor),
        ordering "Vorgang folgt auf die unmittelbare Ersetzung" f.acquisition.acquired.time o.occurred.time true refs]
     | .later person basis transfer verified => .all [
        .check "Der bezeichnete weitere Empfänger ist eine andere Person" (!person.isEmpty && person == o.person && person != m.possessor),
        c.observe transfer (match basis with
          | .assignedAgain => "Scheininhaber hat dieselbe Forderung nochmals abgetreten"
          | .transferredByCourt => "Dieselbe Forderung wurde dem Dritten gerichtlich überwiesen"
          | .acknowledgedStatutoryTransfer => "Scheininhaber hat dem Dritten gegenüber einen gesetzlichen Übergang anerkannt")
          c.asOf refs,
        ordering "Weitere Zuordnung folgt auf die unmittelbare Ersetzung" f.acquisition.acquired.time transfer.time true refs,
        ordering "Schuldnervorgang folgt auf die weitere Zuordnung" transfer.time o.occurred.time true refs,
        .fact "Zuordnungsakt und Beteiligte entsprechen der bezeichneten Alternative des § 408" verified refs]),
    (match o.occurred.time with
     | some t => .deny (f.learnedBy t)
     | none => .fact "Kenntnisstand zum maßgeblichen Zeitpunkt ist festgestellt" .unknown refs),
    match o.kind with
    | .judgment => .all [
      c.observe o.finalJudgment "Rechtskräftiges Urteil über die Forderung ergangen" c.asOf refs,
      ordering "Rechtskraft folgt auf Rechtshängigkeit dieses Rechtsstreits" o.occurred.time o.finalJudgment.time true refs,
      .fact "Urteil betrifft die Forderung in diesem Rechtsstreit" o.finalJudgmentAboutThisClaim refs]
    | _ => .top]

structure Facts where
  receipt : Context
  setoff : Option Setoff := none
  operation : Option Operation := none
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let q := f.receipt
  let c := q.matter.context
  let known := q.learnedBy c.asOf
  [branch "surrogate-claim-attributed-independently-of-notice" q.receivable
    "Die Surrogatforderung gehört zur Erbschaft."
    [replacementId] q.scope q.acquisition.acquired.time,
   branch "debtor-must-recognize-attribution-after-knowledge" q.debtor
    "Der bestimmte Schuldner muss die Zugehörigkeit der Forderung zur Erbschaft ab Kenntnis gegen sich gelten lassen."
    [debtorKnowledgeId] (.all [q.scope, known]) (match q.knowledge with | .learned e _ => e.time | _ => none),
   branch "estate-attribution-not-opposable-before-debtor-knowledge" q.debtor
    "Bis zur Kenntnis muss dieser Schuldner die Zugehörigkeit der Forderung zur Erbschaft für sich nicht gegen sich gelten lassen."
    [debtorKnowledgeId] (.all [q.scope, .deny known])] ++
  f.setoff.elim [] (fun r => [branch "debtor-setoff-protected" q.receivable
    "Die Gegenforderung bleibt für die konkrete Aufrechnung analog § 406 gegenüber dem Erben berücksichtigungsfähig."
    [debtorAnalogyId] (q.setoffProtected r)]) ++
  f.operation.elim [] (fun o => [branch "debtor-operation-protected" q.receivable
    (match o.kind with
     | .discharge => "Die geschützte Leistung ist im entsprechenden Umfang gegenüber dem Erben wirksam."
     | .transaction => "Der Erbe muss das geschützte Rechtsgeschäft über die Forderung gegen sich gelten lassen."
     | .judgment => "Der Erbe muss das rechtskräftige Urteil über dieselbe Forderung gegen sich gelten lassen.")
    [debtorAnalogyId] (q.operationProtected o)
    (if let .judgment := o.kind then o.finalJudgment.time else o.occurred.time)])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.receipt.matter.context f.findings
    ["Die Zugehörigkeit zur Erbschaft, ihr Schutz gegenüber dem Schuldner und die entsprechenden Schuldnerschutzfälle der §§ 406–408 sind eigenständige Fragen. Bestand und Fälligkeit sowie die sonstigen Voraussetzungen jeder Forderung und Rechtshandlung sind rechtsgeprüfte Eingaben."]

end Debtor

structure UseRecord where
  classification : Objects.YieldFacts
  drawn : Observed := {}
  drawnBy : String
  fruitOwnership : Evidence := .unknown
  deriving Repr

def yieldQualifies (r : Recovery) (y : Objects.YieldFacts) (kinds : List String) : Guard := .all [
  .check "Nutzung ist dem tatsächlich erfassten Erbschaftsgegenstand zugeordnet" (r.item.id == y.origin),
  (match r.item.kind, y.originKind with
   | .thing _, .thing | .receivable _, .right | .otherRight, .right => .top
   | _, .disputed => .fact "Rechtsnatur der Nutzungsgrundlage widersprüchlich eingeordnet" .disputed [drawnUsesId]
   | .unknown, _ | _, .unknown => .fact "Rechtsnatur der Nutzungsgrundlage ist festgestellt" .unknown [drawnUsesId]
   | _, _ => .bottom),
  .any (((Objects.yieldRules y).filter (fun b => kinds.contains b.id)).map Branch.guard)]

def UseRecord.qualified (u : UseRecord) (r : Recovery) : Guard := .all [
  .check "Die bezeichnete Nutzung ist vom geprüften Erbschaftsbesitzer gezogen" (u.drawnBy == r.matter.possessor),
  r.matter.context.observe u.drawn "Die Nutzung wurde tatsächlich gezogen"
    r.matter.context.asOf [drawnUsesId],
  (match u.drawn.time with
   | some t => r.scope t
   | none => .fact "Erbschaftsbezug des Nutzungsgegenstands bei Ziehung zeitlich geprüft" .unknown [drawnUsesId]),
  yieldQualifies r u.classification ["fruit-is-benefit", "use-provides-benefit"]]

def UseRecord.findings (u : UseRecord) (r : Recovery) : List (Branch String) :=
  [branch "drawn-estate-use-must-be-returned" u.classification.yieldItem
    "Der Erbschaftsbesitzer schuldet dem Erben die Herausgabe der tatsächlich gezogenen Nutzung."
    [drawnUsesId] (u.qualified r) u.drawn.time,
   branch "estate-possessors-owned-fruit-still-returnable" u.classification.yieldItem
    "Die Herausgabepflicht erfasst diese Frucht auch nach dem festgestellten Eigentumserwerb des Erbschaftsbesitzers."
    [ownedFruitId] (.all [u.qualified r,
      yieldQualifies r u.classification ["material-fruit", "fruit-of-right", "fruit-of-legal-relationship"],
      .fact "Erbschaftsbesitzer hat Eigentum an dieser gezogenen Frucht erworben" u.fruitOwnership [ownedFruitId]]) u.drawn.time]

inductive ReturnObject where
  | receivedAsset
  | drawnUse (record : UseRecord)
  deriving Repr

def ReturnObject.subject (k : ReturnObject) (r : Recovery) : String := match k with
  | .receivedAsset => r.item.id
  | .drawnUse u => u.classification.yieldItem

def ReturnObject.ground (k : ReturnObject) (r : Recovery) : Guard := match k with
  | .receivedAsset => r.scope r.matter.context.asOf
  | .drawnUse u => u.qualified r

def ReturnObject.since (k : ReturnObject) (r : Recovery) : Option Tick := match k with
  | .receivedAsset => r.since
  | .drawnUse u => u.drawn.time

structure EnrichmentBalance where
  objectId : String
  fullValue : Option Nat := none
  stillEnriched : Option Nat := none
  amountsLegallyVerified : Evidence := .unknown
  ordinaryReductionAvailable : Evidence := .unknown
  returnsOtherBenefits : Evidence := .unknown
  deriving Repr

def EnrichmentBalance.cappedValue (b : EnrichmentBalance) : Option Nat := do
  let value ← b.fullValue
  let remaining ← b.stillEnriched
  some (min value remaining)

structure EnrichmentFacts where
  recovery : Recovery
  object : ReturnObject
  ability : Ability
  balance : Option EnrichmentBalance := none
  deriving Repr

def EnrichmentFacts.applies (f : EnrichmentFacts) : Guard :=
  let r := f.recovery
  .all [(f.object.ground r), f.ability.impossible r.matter,
    match f.ability with
    | .cannotReturn loss _ => ordering "Herausgabe wurde erst ab Erlangung dieses Gegenstands unmöglich"
        (f.object.since r) loss.time false [enrichmentId]
    | _ => .top]

def EnrichmentFacts.findings (f : EnrichmentFacts) : List (Branch String) :=
  let subject := f.object.subject f.recovery
  let base := f.applies
  [branch "enrichment-rules-govern-impossible-return" subject
    "Soweit konkrete Herausgabe unmöglich ist, bestimmen die Vorschriften über die Herausgabe ungerechtfertigter Bereicherung den Anspruch."
    [enrichmentId] base] ++
    f.balance.elim [] fun b =>
      let checked := Guard.all [base, .check "Berechnung gehört zu genau diesem Gegenstand" (b.objectId == subject),
        .fact "Rechtlich ermittelter Wert und noch vorhandene Bereicherung sind für denselben Ausschnitt geprüft"
          b.amountsLegallyVerified [enrichmentId]]
      let regular := Guard.all [checked, .fact "Die Beschränkung auf die noch vorhandene Bereicherung ist anwendbar"
        b.ordinaryReductionAvailable [enrichmentId, surplusEnrichmentId, specialEnrichmentId, enrichmentKnowledgeId]]
      [branch "ordinary-net-enrichment-value" subject
        (match b.cappedValue with
         | some amount => s!"Im abgegrenzten gewöhnlichen Bereicherungspfad beträgt der Wertersatz {amount} Rechnungseinheiten."
         | none => "Der Wertersatz im gewöhnlichen Bereicherungspfad bleibt der Höhe nach offen.")
        [enrichmentId, valueEnrichmentId] (.all [regular,
          if b.cappedValue.isSome then .top else .fact "Wert und Restbereicherung sind beziffert" .unknown [enrichmentId]]),
       branch "other-enrichment-returns-qualified" subject
        "Gezogene Nutzungen oder Ersatzpositionen sind im gesondert bezeichneten Umfang nach dem Bereicherungsmaßstab zu berücksichtigen."
        [enrichmentId, otherEnrichmentId] (.all [checked, .fact "Anderweitige Bereicherungspositionen sind gesondert rechtlich festgestellt"
          b.returnsOtherBenefits [enrichmentId]])]

namespace Heightened

structure Litigation where
  claim : String
  party : String
  estate : String
  pendency : Observed := {}
  legallyPending : Evidence := .unknown
  deriving Repr

structure LaterKnowledge where
  learned : Observed := {}
  knowsLackOfInheritanceRight : Evidence := .unknown
  deriving Repr

structure AssociatedPendency where
  claim : String
  appliesToThisRecoveryRelation : Guard
  deriving Repr

structure History where
  litigation : Option Litigation := none
  pendencyDossierComplete : Evidence := .unknown
  initialBadFaith : Evidence := .unknown
  later : Option LaterKnowledge := none
  knowledgeDossierComplete : Evidence := .unknown
  associatedPendency : Option AssociatedPendency := none
  deriving Repr

structure Anchor where
  source : String
  guard : Guard
  begins : Option Tick
  deriving Repr

def Anchor.effectId (a : Anchor) (base : String) : String :=
  if a.source == initialBadFaithId then base ++ "-initial-bad-faith"
  else if a.source == laterKnowledgeId then base ++ "-later-knowledge"
  else base ++ "-pendency"

def History.triggers (h : History) (r : Recovery) (event : Tick) (strict : Bool)
    (basis : String) : List Anchor :=
  let m := r.matter
  let t := some event
  let furtherPendency := if h.pendencyDossierComplete == .yes then Guard.bottom
    else unresolved "Rechtshängigkeit bis zum Vorgang vollständig geprüft" h.pendencyDossierComplete [basis]
  let litigated := Guard.any [furtherPendency, h.litigation.elim .bottom (fun l =>
    let standard := l.claim == m.recovery || h.associatedPendency.isNone
    let partiesMatch := l.party == m.possessor && l.estate == m.context.estate
    let identity := if standard then Guard.check "Rechtshängiger Erbschaftsanspruch, Erbschaftsbesitzer und Nachlass sind dieselben"
        (l.claim == m.recovery && partiesMatch)
      else h.associatedPendency.elim .bottom (fun a => .all [
        .check "Rechtshängiger Einzelanspruch, Erbschaftsbesitzer und Nachlass sind dem Verweis zugeordnet"
          (!a.claim.isEmpty && l.claim == a.claim && partiesMatch), a.appliesToThisRecoveryRelation])
    let subject := if standard then "Erbschaftsanspruch" else "Einzelanspruch"
    let pendency := if standard then "Rechtshängigkeit des Erbschaftsanspruchs eingetreten"
      else "Rechtshängigkeit des vom Verweis erfassten Einzelanspruchs eingetreten"
    .all [identity, m.context.observe l.pendency pendency m.context.asOf [basis],
      .fact s!"{subject} war rechtlich wirksam gegen den bezeichneten Besitzer rechtshängig"
        l.legallyPending [basis],
      ordering "Schärferer Maßstab erfasst den konkreten Vorgang ab Rechtshängigkeit"
        l.pendency.time t strict [basis]])]
  let initial := Guard.all [
    .fact "Bei Beginn dieses Erbschaftsbesitzes war der Erbschaftsbesitzer nicht gutgläubig"
      h.initialBadFaith [initialBadFaithId],
    ordering "Schärferer Maßstab erfasst den Vorgang ab dem belegten Beginn des Erbschaftsbesitzes"
      r.entry.obtained.time t strict [initialBadFaithId]]
  let furtherKnowledge := if h.knowledgeDossierComplete == .yes then Guard.bottom
    else unresolved "Spätere Kenntnis vom fehlenden Erbrecht bis zum Vorgang vollständig geprüft"
      h.knowledgeDossierComplete [laterKnowledgeId]
  let late := Guard.any [furtherKnowledge, h.later.elim .bottom (fun k => .all [
      m.context.observe k.learned "Erbschaftsbesitzer hat tatsächliche Kenntnis erlangt" m.context.asOf [laterKnowledgeId],
      ordering "Erbschaftsbesitz begann vor der späteren Kenntnis"
        r.entry.obtained.time k.learned.time true [laterKnowledgeId],
      .fact "Erbschaftsbesitzer weiß, dass ihm das beanspruchte Erbrecht fehlt"
        k.knowsLackOfInheritanceRight [laterKnowledgeId],
      ordering "Schärferer Maßstab erfasst diesen Vorgang ab dem späteren Wissen"
        k.learned.time t strict [laterKnowledgeId]])]
  [⟨basis, litigated, h.litigation.bind (·.pendency.time)⟩,
   ⟨initialBadFaithId, initial, r.entry.obtained.time⟩,
   ⟨laterKnowledgeId, late, h.later.bind (·.learned.time)⟩]

def History.applies (h : History) (r : Recovery) (event : Tick) (strict : Bool) (basis : String) : Guard :=
  .any ((h.triggers r event strict basis).map (·.guard))

inductive HarmKind where
  | deterioration | loss | otherwiseUnableToReturn | other | unsettled
  deriving Repr

structure Harm where
  id : String
  item : String
  action : Observed := {}
  kind : HarmKind := .unsettled
  causedDamage : Evidence := .unknown
  culpable : Evidence := .unknown
  widerDelayCompensationVerified : Evidence := .unknown
  deriving Repr

def Harm.base (f : Harm) (r : Recovery) : Guard := .all [
  .check "Schaden und betroffene Sache sind diesem Erbschaftsanspruch zugeordnet" (!f.id.isEmpty && f.item == r.item.id),
  r.item.thing [litigationDamageId],
  r.matter.context.observe f.action "Zeitpunkt von Verschlechterung, Untergang oder sonstiger Unmöglichkeit festgestellt"
    r.matter.context.asOf [litigationDamageId],
  (match f.action.time with
   | some t => r.scope t
   | none => .fact "Erbschaftszuordnung zum schadensstiftenden Zeitpunkt geprüft" .unknown [litigationDamageId]),
  (match f.kind with
   | .deterioration | .loss | .otherwiseUnableToReturn => .top
   | .other => .bottom
   | .unsettled => .fact "Einschlägige Schadensart festgestellt" .unknown [litigationDamageId]),
  .fact "Der bezeichnete Schaden entstand gerade durch diese Verschlechterung, diesen Untergang oder diese Unmöglichkeit"
    f.causedDamage [litigationDamageId]]

def Harm.findings (f : Harm) (r : Recovery) (h : History) : List (Branch String) :=
  let begins := f.action.time
  let guards := match begins with
    | some t => h.triggers r t false litigationDamageId
    | none => [⟨litigationDamageId, .fact "Zeitlicher Beginn der Haftung für dieses Ereignis geklärt" .unknown [litigationDamageId], none⟩]
  guards.map (fun a =>
    branch (a.effectId "heightened-property-damage") f.id
      "Der Erbschaftsbesitzer schuldet Ersatz des durch die schuldhafte Sachverschlechterung, den Untergang oder die Unmöglichkeit verursachten Schadens nach dem entsprechenden Eigentümer-Besitzer-Maßstab."
      ([litigationDamageId, a.source].eraseDups) (.all [f.base r, a.guard,
        .fact "Genau der bezeichnete Vorgang wurde schuldhaft verursacht" f.culpable
          [OwnershipClaims.litigationDamageSource]]) begins) ++
  [branch "further-delay-liability-remains" f.id
    "Eine weitergehende Haftung wegen Verzugs bleibt für diesen gesondert geprüften Schaden bestehen."
    [delayId] (.all [r.scope r.matter.context.asOf,
      .check "Weitergehende Verzugshaftung ist demselben Gegenstand und Schaden zugeordnet"
        (!f.id.isEmpty && f.item == r.item.id),
      r.matter.context.observe f.action "Schadensereignis für die Verzugshaftung ist belegt" r.matter.context.asOf [delayId],
      (match f.action.time with
       | some t => r.scope t
       | none => .fact "Betroffener Gegenstand bei Eintritt des Verzugsschadens zugeordnet" .unknown [delayId]),
      .fact "Weitergehende Haftung wegen Verzugs ist nach eigenen Tatbestandsvoraussetzungen festgestellt"
        f.widerDelayCompensationVerified [delayId]]) begins]

structure OmittedUse where
  classification : Objects.YieldFacts
  periodEnd : Observed := {}
  obtainableByProperManagement : Evidence := .unknown
  notTaken : Evidence := .unknown
  culpablyOmitted : Evidence := .unknown
  deriving Repr

def usesFindings (r : Recovery) (h : History) (u : Option UseRecord) (v : Option OmittedUse) : List (Branch String) :=
  let m := r.matter
  let refs := [litigationUsesId]
  let triggers := fun event => match event with
    | some t => h.triggers r t true litigationUsesId
    | none => [⟨litigationUsesId, .fact "Zeitpunkt des gezogenen oder ausgefallenen Nutzens bekannt" .unknown refs, none⟩]
  u.elim [] (fun u =>
    (triggers u.drawn.time).map fun a => branch (a.effectId "heightened-drawn-property-use") u.classification.yieldItem
      "Die während des verschärften Zeitabschnitts aus der Sache gezogene Nutzung ist nach dem entsprechenden Eigentümer-Besitzer-Maßstab herauszugeben."
      ([litigationUsesId, a.source].eraseDups)
      (.all [r.item.thing refs, u.qualified r, a.guard]) u.drawn.time) ++
  v.elim [] (fun v =>
    (triggers v.periodEnd.time).map fun a => branch (a.effectId "heightened-compensation-for-omitted-use") v.classification.yieldItem
      "Die schuldhaft nicht gezogene, bei ordnungsmäßiger Wirtschaft mögliche Nutzung aus der Sache ist zu ersetzen."
      ([litigationUsesId, a.source].eraseDups) (.all [
        r.item.thing refs, m.context.observe v.periodEnd "Maßgeblicher Zeitpunkt für die ausgefallene Nutzung"
          m.context.asOf refs,
        (match v.periodEnd.time with
         | some t => r.scope t
         | none => .fact "Sache beim maßgeblichen Ausfall zur Erbschaft gehörig" .unknown refs),
        yieldQualifies r v.classification ["fruit-is-benefit", "use-provides-benefit"],
        .fact "Nutzung war nach den Regeln ordnungsmäßiger Wirtschaft möglich" v.obtainableByProperManagement
          [OwnershipClaims.omittedUseSource],
        .fact "Die wirtschaftlich mögliche Nutzung wurde nicht gezogen" v.notTaken refs,
        .fact "Erbschaftsbesitzer hat genau diesen Nutzungsausfall schuldhaft verursacht" v.culpablyOmitted refs,
        a.guard]) v.periodEnd.time)

end Heightened

namespace Expenses

inductive Category where
  | onSpecificThing (thing : String)
  | estateCharge (id : String) (legallyEstateCharge : Evidence)
  | estateDebt (debt : EstateLiabilities.Debt)
  | other | unsettled
  deriving Repr

structure Payment where
  id : String
  estate : String
  person : String
  incurred : Observed := {}
  units : Option Nat := none
  amountAndPurposeConfirmed : Evidence := .unknown
  category : Category := .unsettled
  deriving Repr

def Payment.incurredByHolder (p : Payment) (r : Recovery) : Guard :=
  let m := r.matter
  .all [(r.entry.holder m m.context.asOf),
    .check "Aufwendung betrifft den bezeichneten Nachlass und stammt vom Erbschaftsbesitzer"
      (!p.id.isEmpty && p.estate == m.context.estate && p.person == m.possessor),
    m.context.observe p.incurred "Der Erbschaftsbesitzer hat die konkrete Aufwendung tatsächlich gemacht"
      m.context.asOf [costId],
    ordering "Aufwendung erfolgte ab Beginn des Erbschaftsbesitzes" r.entry.obtained.time p.incurred.time false [costId],
    .fact "Betrag und Zweck der festgestellten Aufwendung sind rechtlich hinreichend bestimmt"
      p.amountAndPurposeConfirmed [costId]]

def Payment.commonBurden (p : Payment) (r : Recovery) : Guard := match p.category with
  | .estateCharge id fits => .all [
    .check "Die bezeichnete Last ist identifizierbar" !id.isEmpty,
    .fact "Die bezahlte Last ist eine Last gerade dieser Erbschaft" fits [includedCostsId]]
  | .estateDebt debt => debt.inEstate r.matter.context r.matter.heir
  | .unsettled => .fact "Art der Verwendungen und Nachlassbezug geklärt" .unknown [includedCostsId]
  | _ => .bottom

def Payment.within2022 (p : Payment) (r : Recovery) : Guard := match p.category with
  | .onSpecificThing thing => .all [
    .check "Verwendung ist gerade auf die bezeichnete Sache gemacht" (thing == r.item.id),
    ordering "Ausgabe betrifft eine vom Erbschaftsbesitzer schon erlangte Sache"
      r.since p.incurred.time false [costId]]
  | .estateCharge _ _ | .estateDebt _ => p.commonBurden r
  | .unsettled => .fact "Aufwendung ist rechtlich als Verwendung eingeordnet" .unknown [costId]
  | .other => .bottom

structure Offset where
  units : Option Nat := none
  authorizedCoverageFrom2021 : Evidence := .unknown
  sameExpensePosition : Evidence := .unknown
  deriving Repr

structure WiderClaim where
  notSpentOnSingleThing : Evidence := .unknown
  independentRule : String
  additionalUnits : Option Nat := none
  generalRequirementsAndWiderExtentVerified : Evidence := .unknown
  deriving Repr

inductive HeightenedQualification where
  | necessary (requirementsOfManagementWithoutMandate : Evidence)
  | merelyUseful
  | otherOwnerPossessorRule (provision : String) (qualified : Evidence)
  | unsettled
  deriving Repr

def HeightenedQualification.allowsReplacement : HeightenedQualification → Guard
  | .necessary fits => .fact "Notwendige Verwendung ist nach den Vorschriften über Geschäftsführung ohne Auftrag ersatzfähig"
      fits [OwnershipExpenseClaims.mandateSource]
  | .merelyUseful => .bottom
  | .otherOwnerPossessorRule norm fits => .all [
    .check "Weitere für den Zeitabschnitt maßgebliche Eigentümer-Besitzer-Regel ist konkret bezeichnet" !norm.isEmpty,
    .fact "Anspruchsvoraussetzungen der bezeichneten weiteren Regel sind für diese Aufwendung geprüft"
      fits [litigationUsesId]]
  | .unsettled => .fact "Entsprechende Eigentümer-Besitzer-Regel für diese Aufwendung ist geprüft" .unknown [litigationUsesId]

structure Review where
  recovery : Recovery
  history : Heightened.History
  payment : Payment
  offset : Offset := {}
  costCanBeAllocatedToThisRestitution : Evidence := .unknown
  wider : Option WiderClaim := none
  afterTightening : HeightenedQualification := .unsettled
  heightenedOutstandingAmount : Option Nat := none
  heightenedAmountVerified : Evidence := .unknown
  deriving Repr

def Review.amount (f : Review) : Option Nat := do
  let amount ← f.payment.units
  let credited ← f.offset.units
  if credited ≤ amount then some (amount - credited) else none

def Review.heightened (f : Review) : Guard :=
  match f.payment.incurred.time with
  | some t => f.history.applies f.recovery t false litigationUsesId
  | none => .fact "Zeitlicher Maßstab für die Verwendung feststellbar" .unknown [litigationUsesId]

def Review.unadjusted (f : Review) : Guard := .all [
  f.payment.incurredByHolder f.recovery,
  f.recovery.scope f.recovery.matter.context.asOf,
  f.recovery.item.thing [costId], f.payment.within2022 f.recovery,
  .fact "Ersatzposition ist diesem Herausgabeausschnitt rechtlich zugeordnet"
    f.costCanBeAllocatedToThisRestitution [costId]]

def Review.base (f : Review) : Guard := .all [
  f.unadjusted, .deny f.heightened,
  .fact "Anrechnung auf nach § 2021 geschuldete Bereicherung ist berechnet, auch bei festgestellter fehlender Deckung"
    f.offset.authorizedCoverageFrom2021 [costId],
  .fact "Betrag der Anrechnung betrifft dieselbe Verwendungsposition" f.offset.sameExpensePosition [costId],
  match f.payment.units, f.offset.units with
  | some total, some credited =>
    if credited ≤ total then .check s!"Von {total} Einheiten Verwendungsbetrag deckt die Anrechnung {credited}" true
    else .fact "Anrechnung übersteigt den Betrag derselben Verwendung" .disputed [costId]
  | _, _ => .fact "Betrag und Deckung durch Anrechnung sind beziffert" .unknown [costId]]

def Review.available (f : Review) : Guard := .all [
  f.base,
  match f.amount with
  | some n => .check "Nach Anrechnung verbleibt ein positiver Ersatzbetrag" (0 < n)
  | none => .fact "Nach Anrechnung verbleibender Ersatzbetrag festgestellt" .unknown [costId]]

def Review.heightenedClaim (f : Review) : Guard :=
  .all [f.unadjusted, f.heightened, f.afterTightening.allowsReplacement]

def Review.proceduralClaim (f : Review) : Guard := .any [f.available,
  .all [f.heightenedClaim,
    .fact "Nach dem verschärften Eigentümer-Besitzer-Maßstab verbleibender Anspruch ist im bezeichneten Umfang gesondert berechnet"
      f.heightenedAmountVerified [litigationUsesId],
    match f.heightenedOutstandingAmount with
    | some n => .check "Der nach dem verschärften Maßstab verbleibende Anspruch ist positiv" (0 < n)
    | none => .fact "Verbleibender Anspruch nach verschärftem Maßstab beziffert" .unknown [litigationUsesId]]]

def Payment.notSpentOnSingleThing (p : Payment) (w : WiderClaim) : Guard :=
  let label := "Die Aufwendung wurde nicht auf eine einzelne Sache gemacht"
  match p.category with
  | .onSpecificThing _ =>
    .fact label (if w.notSpentOnSingleThing == .yes || w.notSpentOnSingleThing == .disputed then .disputed else .no)
      [independentCostsId]
  | _ => .fact label w.notSpentOnSingleThing [independentCostsId]

def Review.findings (f : Review) : List (Branch String) :=
  let r := f.recovery
  let m := r.matter
  let t := f.payment.incurred.time
  [branch "uncovered-expense-conditional-on-return" r.item.id
    (match f.amount with
     | some units => s!"Die Herausgabepflicht besteht für diesen Ausschnitt nur gegen Ersatz der noch ungedeckten {units} Rechnungseinheiten."
     | none => "Herausgabe und Höhe des ungedeckten Verwendungsersatzes sind unter § 2022 Abs. 1 gemeinsam zu prüfen.")
    [costId] f.available,
   branch "estate-expense-corresponding-owner-procedures" f.payment.id
    "Für den geprüften Verwendungsersatz gelten die §§ 1000–1003 entsprechend."
    [costProceduresId] f.available,
   branch "estate-charge-or-debt-payment-counts-as-expense" f.payment.id
    "Die konkrete Aufwendung zur Bestreitung einer Erbschaftslast oder zur Berichtigung einer Nachlassverbindlichkeit zählt als Verwendung."
    [includedCostsId] (.all [f.payment.incurredByHolder r, f.payment.commonBurden r]) t,
   branch "owner-possessor-expense-standard-applies-after-shift" f.payment.id
    "Für den Ersatz dieser Verwendung an der Sache gilt der entsprechende Maßstab für Eigentümer und Besitzer nach Haftungsverschärfung."
    [litigationUsesId] (.all [f.unadjusted, f.heightened]) t,
   branch "expense-reimbursable-under-heightened-owner-standard" f.payment.id
    "Für die konkrete Verwendung ist nach dem entsprechend angewandten Maßstab eine Ersatzpflicht festgestellt."
    [litigationUsesId] f.heightenedClaim t] ++
    f.wider.elim [] fun w => [branch "wider-expense-claim-preserved" f.payment.id
      "Der nach der bezeichneten allgemeinen Vorschrift weitergehende Anspruch des Erbschaftsbesitzers bleibt erhalten."
      [independentCostsId] (.all [f.payment.incurredByHolder r,
        .check "Die allgemeine Anspruchsgrundlage ist bezeichnet" !w.independentRule.isEmpty,
        f.payment.notSpentOnSingleThing w,
        .fact "Anspruchsgrundlage, Tatbestandsmerkmale und weitergehender Umfang sind eigenständig geprüft"
          w.generalRequirementsAndWiderExtentVerified [independentCostsId],
        match w.additionalUnits with
        | some n => .check "Bezifferter weitergehender Anspruch ist positiv" (0 < n)
        | none => .fact ("Weitergehender Anspruch gegenüber " ++ m.heir.heir ++ " beziffert") .unknown [independentCostsId]]) t]

structure Action where
  expense : String := ""
  thing : String := ""
  actor : String := ""
  event : Observed := {}
  lawfullyConcernsThisPosition : Evidence := .unknown
  deriving Repr

def Action.absent : Action := { event := .absent }

def Action.qualified (a : Action) (f : Review) (person : String) (t : Tick) (label : String)
    (source : String) : Guard :=
  if a.event.occurred == .yes && (a.expense != f.payment.id || a.thing != f.recovery.item.id || a.actor != person) then
    .fact "Nachweis zu derselben Verwendung, derselben Sache und der zuständigen Person vorgelegt" .disputed [source]
  else .all [a.event.byTime label t [source],
    (if a.event.occurred == .yes && a.lawfullyConcernsThisPosition == .no then
       .fact "Fehlerhafter Nachweis klärt andere mögliche Verfahrenshandlungen nicht" .unknown [source]
     else .fact "Rechtswirksamkeit und genauer Bezug des Vorgangs sind gesondert beurteilt"
       a.lawfullyConcernsThisPosition [source]),
    ordering "Die konkret ersetzte Verwendung wurde spätestens bei diesem Vorgang gemacht"
      f.payment.incurred.time a.event.time false [source]]

inductive ExpiryPeriod where
  | oneMonth | sixMonths | unsettled
  deriving BEq, Repr

structure Procedure where
  holdsThingAtAssessment : Evidence := .unknown
  acquisitionThroughIntentionalTort : Evidence := .unknown
  satisfaction : Action := {}
  regainedByHeir : Action := {}
  expressApproval : Action := {}
  reservationOffer : Action := {}
  reservationAccepted : Action := {}
  gaveBackByHeir : Action := {}
  releasedToHeir : Action := {}
  broughtToCourt : Action := {}
  expiryPeriod : ExpiryPeriod := .unsettled
  expiryClock : Clock := {}
  deriving Repr

def Procedure.expressApproved (p : Procedure) (f : Review) (t : Tick) : Guard :=
  p.expressApproval.qualified f f.recovery.matter.heir.heir t "Erbe hat die konkrete Verwendung genehmigt"
    OwnershipExpenseClaims.claimReadySource

def Procedure.deemedApproved (p : Procedure) (f : Review) (t : Tick) : Guard :=
  let m := f.recovery.matter
  let src := OwnershipExpenseClaims.assumedApprovalSource
  .all [p.reservationOffer.qualified f m.possessor t "Sache unter Vorbehalt dieses Anspruchs angeboten" src,
    p.reservationAccepted.qualified f m.heir.heir t "Erbe nimmt die unter Vorbehalt angebotene Sache an" src,
    ordering "Annahme folgt auf Angebot unter Vorbehalt"
      p.reservationOffer.event.time p.reservationAccepted.event.time true [src]]

def Procedure.approved (p : Procedure) (f : Review) (t : Tick) : Guard :=
  .any [p.expressApproved f t, p.deemedApproved f t]

def Procedure.regained (p : Procedure) (f : Review) (t : Tick) : Guard :=
  p.regainedByHeir.qualified f f.recovery.matter.heir.heir t "Erbe hat die betreffende Sache wiedererlangt"
    OwnershipExpenseClaims.claimReadySource

def Procedure.returnedBeforeApproval (p : Procedure) (f : Review) : Guard :=
  let m := f.recovery.matter
  let src := OwnershipExpenseClaims.returnedSource
  .all [p.gaveBackByHeir.qualified f m.heir.heir m.context.asOf "Erbe hat die wiedererlangte Sache zurückgegeben" src,
    match p.gaveBackByHeir.event.time with
    | some t => .all [p.regained f t, .deny (p.approved f t)]
    | none => .fact "Zeit des Rückgabevorgangs vor der Genehmigung geklärt" .unknown [src],
    ordering "Wiedererlangung ging der Rückgabe voraus" p.regainedByHeir.event.time p.gaveBackByHeir.event.time true [src]]

def Procedure.expiry (p : Procedure) (f : Review) : Guard :=
  let m := f.recovery.matter
  let src := OwnershipExpenseClaims.claimsExpireSource
  .all [p.releasedToHeir.qualified f m.possessor m.context.asOf "Erbschaftsbesitzer hat die Sache dem Erben herausgegeben" src,
    (match f.recovery.item.kind, p.expiryPeriod with
     | .thing thing, .oneMonth => thing.isKind .movable src
     | .thing thing, .sixMonths => thing.isKind .land src
     | _, _ => .fact "Richtige Monatsdauer für den im Modell erfassten Gegenstand festgestellt" .unknown [src]),
    match p.releasedToHeir.event.time with
    | none => .fact "Kalenderbeleg ist an die Herausgabe der Sache gebunden" .unknown [src]
    | some start =>
      let endTime := p.expiryClock.boundary start
      .all [p.expiryClock.explained start "Ausschlussfrist nach § 1002, einschließlich entsprechender Schutzzeiten" [src],
        match endTime with
        | some t => .all [.check "Ablaufgrenze wird im geprüften Zeitraum erreicht" (t ≤ m.context.asOf),
          .deny (.any [p.approved f (t - 1),
            p.broughtToCourt.qualified f m.possessor (t - 1) "Fristgerechte gerichtliche Geltendmachung durch den Erbschaftsbesitzer" src])]
        | none => .fact "Rechtlich bestimmte Ablaufgrenze für diese Sache geklärt" .unknown [src]]]

def Procedure.active (p : Procedure) (f : Review) : Guard :=
  let m := f.recovery.matter
  .all [f.proceduralClaim, .deny (p.returnedBeforeApproval f), .deny (p.expiry f),
    .deny (p.satisfaction.qualified f m.heir.heir m.context.asOf "Erbe hat den verbleibenden Anspruch vollständig erfüllt"
      OwnershipExpenseClaims.retentionSource)]

structure RequestRound where
  demand : Action
  amount : Option Nat := none
  firstAfterDeadline : Option Tick := none
  reasonableDeadlineVerified : Evidence := .unknown
  disputed : Action := {}
  deriving Repr

def RequestRound.valid (r : RequestRound) (f : Review) : Guard :=
  let m := f.recovery.matter
  let src := OwnershipExpenseClaims.demandSource
  .all [r.demand.qualified f m.possessor m.context.asOf "Erbschaftsbesitzer fordert zur Genehmigung auf" src,
    .fact "Angemessenheit und Wirksamkeit der gesetzten Frist sind gesondert geprüft" r.reasonableDeadlineVerified [src],
    (match r.amount with
     | some n => .check "Aufforderung gibt einen positiven Ersatzbetrag an" (0 < n)
     | none => .fact "Konkreter verlangter Betrag in der Aufforderung angegeben" .unknown [src]),
    ordering "Ablaufgrenze nach Zugang der Aufforderung" r.demand.event.time r.firstAfterDeadline true [src]]

def RequestRound.elapsed (r : RequestRound) (f : Review) : Guard :=
  match r.firstAfterDeadline with
  | some t => .check "Angemessen gesetzte Frist bei Bewertung bereits verstrichen" (t ≤ f.recovery.matter.context.asOf)
  | none => .fact "Ablauf der angemessenen Frist geklärt" .unknown [OwnershipExpenseClaims.realizationSource]

def RequestRound.effectBeforeDeadline (r : RequestRound) (f : Review) (p : Procedure) : Guard :=
  match r.firstAfterDeadline with
  | some t => p.approved f (t - 1)
  | none => .fact "Genehmigung vor Ablauf der gesetzten Frist festgestellt" .unknown [OwnershipExpenseClaims.approvalBarSource]

def RequestRound.contested (r : RequestRound) (f : Review) : Guard :=
  let src := OwnershipExpenseClaims.renewedDemandSource
  match r.firstAfterDeadline with
  | some t => .all [r.disputed.qualified f f.recovery.matter.heir.heir (t - 1) "Erbe bestreitet vor Fristablauf den Anspruch" src,
    ordering "Anspruch wurde nach Zugang der Aufforderung bestritten" r.demand.event.time r.disputed.event.time false [src]]
  | none => .fact "Rechtzeitiges Bestreiten ist festgestellt" .unknown [src]

structure Realization where
  first : RequestRound
  finalDecision : Action := {}
  finalAmount : Option Nat := none
  renewed : Option RequestRound := none
  enforcementRouteVerified : Evidence := .unknown
  deriving Repr

def Realization.guards (l : Realization) (f : Review) (p : Procedure) : Guard × Guard :=
  let m := f.recovery.matter
  let src := OwnershipExpenseClaims.renewedDemandSource
  let core := Guard.all [p.active f, l.first.valid f, l.first.elapsed f,
    (match f.recovery.item.kind with
     | .thing thing => .any [thing.isKind .movable costProceduresId, thing.isKind .land costProceduresId]
     | _ => .bottom),
    .fact "Sache ist noch beim Erbschaftsbesitzer" p.holdsThingAtAssessment [costProceduresId],
    .fact "Einschlägiger Befriedigungsweg ist wegen Gegenstand und Vollstreckungsgegenstand qualifiziert"
      l.enforcementRouteVerified [costProceduresId]]
  let first := Guard.all [core, .deny (l.first.contested f), .deny (l.first.effectBeforeDeadline f p)]
  let renewed := l.renewed.elim (.fact "Rechtskräftige Betragsfeststellung und erneute Aufforderung sind geklärt" .unknown [src])
    fun round => .all [core, l.first.contested f, .deny (l.first.effectBeforeDeadline f p),
      l.finalDecision.qualified f "Gericht" m.context.asOf "Verlangter Verwendungsbetrag wurde rechtskräftig festgestellt" src,
      .fact "Erneute Aufforderung bezeichnet den rechtskräftig festgestellten Betrag"
        (match l.finalAmount, round.amount with | some a, some b => if a == b then .yes else .no | _, _ => .unknown) [src],
      ordering "Rechtskräftige Betragsfeststellung erfolgte nach dem rechtzeitigen Bestreiten"
        l.first.disputed.event.time l.finalDecision.event.time true [src],
      ordering "Erneute Aufforderung folgt auf die rechtskräftige Feststellung"
        l.finalDecision.event.time round.demand.event.time true [src],
      round.valid f, round.elapsed f, .deny (round.effectBeforeDeadline f p)]
  (first, renewed)

def Procedure.findings (p : Procedure) (f : Review) (l : Option Realization) : List (Branch String) :=
  let m := f.recovery.matter
  let subject := f.payment.id
  let t := m.context.asOf
  let active := p.active f
  let refs := if f.heightened.established then [litigationUsesId]
      else if f.heightened.established false then [costProceduresId]
      else [costProceduresId, litigationUsesId]
  [branch "estate-holder-may-retain-until-expenses-reimbursed" subject
    "Der Erbschaftsbesitzer kann die Sache bis zum Ersatz des verbleibenden Verwendungsbetrags zurückbehalten."
    refs (.all [active, .fact "Erbschaftsbesitzer hat die bezeichnete Sache noch inne" p.holdsThingAtAssessment refs,
      .deny (.fact "Sache wurde durch vorsätzlich begangene unerlaubte Handlung erlangt"
        p.acquisitionThroughIntentionalTort [OwnershipExpenseClaims.intentionalTortSource])]),
   branch "estate-holder-no-retention-after-intentional-tort" subject
    "Wegen vorsätzlich unerlaubter Besitzerlangung steht das Zurückbehaltungsrecht an der Sache nicht zu."
    refs (.all [f.proceduralClaim, .fact "Erbschaftsbesitzer hat die bezeichnete Sache noch inne" p.holdsThingAtAssessment refs,
      .fact "Sache wurde durch vorsätzlich begangene unerlaubte Handlung erlangt" p.acquisitionThroughIntentionalTort refs]),
   branch "expense-claim-assertable-after-recovery-or-approval" subject
    "Der offene Verwendungsanspruch ist wegen Wiedererlangung der Sache oder Genehmigung geltend machbar."
    refs (.all [active, .any [p.regained f t, p.approved f t]]),
   branch "expense-release-by-return-before-approval" subject
    "Der Erbe hat sich durch Rückgabe der wiedererlangten Sache vor Genehmigung vom Ersatzanspruch befreit."
    refs (.all [f.proceduralClaim, p.returnedBeforeApproval f]) p.gaveBackByHeir.event.time,
   branch "expense-approval-by-reserved-acceptance" subject
    "Annahme der unter Vorbehalt angebotenen Sache gilt als Genehmigung des bezeichneten Verwendungsanspruchs."
    refs (.all [f.proceduralClaim, p.deemedApproved f t]) p.reservationAccepted.event.time,
   branch "expense-claim-extinguished-at-post-return-deadline" subject
    "Der Verwendungsanspruch ist nach Herausgabe mit Ablauf der rechtlich bestimmten Ausschlussfrist erloschen."
    refs (.all [f.proceduralClaim, p.expiry f]) p.expiryClock.firstAfter] ++
  l.elim [] (fun l =>
    let (first, renewed) := l.guards f p
    let route := match f.recovery.item.kind with
      | .thing thing => match thing.kind with
        | .land => "durch Zwangsvollstreckung in das unbewegliche Vermögen"
        | .movable => "durch Pfandverkauf der beweglichen Sache"
        | _ => "auf dem hierfür rechtlich bestimmten Weg"
      | _ => "auf dem hierfür rechtlich bestimmten Weg"
    [branch "expense-realization-after-uncontested-demand" subject
      ("Nach unbestrittener Fristsetzung ohne Genehmigung darf der Erbschaftsbesitzer " ++ route ++ " Befriedigung suchen.")
      refs first l.first.firstAfterDeadline,
     branch "expense-realization-after-judgment-and-renewal" subject
      ("Nach rechtzeitigem Bestreiten, rechtskräftiger Betragsfeststellung und erneuter Frist darf der Erbschaftsbesitzer " ++ route ++ " Befriedigung suchen.")
      refs renewed (l.renewed.bind (·.firstAfterDeadline))])

end Expenses

inductive ActualHeirControl where
  | took (person : String) (thing : String) (event : Observed) (actualAndLegallyRelevant : Evidence)
  | noneThrough (through : Tick) (confirmed : Evidence)
  | unsettled
  | disputed
  deriving Repr

def ActualHeirControl.before (f : ActualHeirControl) (m : Matter) (thing : Asset)
    (event : Option Tick) (refs : List String) : Guard := match f, event with
  | .took person item whenControl verified, some t =>
    if person != m.heir.heir || item != thing.id then
      .fact "Nachweis der ersten tatsächlichen Besitzergreifung betrifft die richtige Person und Sache" .unknown refs
    else if verified != .yes || whenControl.occurred != .yes then
      unresolved "Erste rechtlich einschlägige tatsächliche Besitzergreifung ist festgestellt"
        (if verified == .disputed || whenControl.occurred == .disputed then .disputed else .unknown) refs
    else .all [
      whenControl.byTime "Vorgang war erste einschlägige tatsächliche Besitzergreifung des Erben"
        (max m.context.asOf (whenControl.time.getD m.context.asOf)) refs,
      ordering "Erste tatsächliche Besitzergreifung durch den Erben war früher"
        whenControl.time (some t) true refs]
  | .noneThrough untilTime .yes, some t => if t ≤ untilTime then .bottom else
      .fact "Tatsächliche Besitzergreifung nach Ende des Aktenzeitraums ungeklärt" .unknown refs
  | .noneThrough _ e, _ => unresolved "Tatsächliche Besitzergreifung durch den Erben vollständig geklärt" e refs
  | .disputed, _ => .fact "Tatsächliche Besitzergreifung des Erben widersprüchlich festgestellt" .disputed refs
  | _, _ => .fact "Tatsächliche Besitzergreifung des Erben im maßgeblichen Zeitpunkt festgestellt" .unknown refs

namespace Tort

structure Facts where
  recovery : Recovery
  acquiredByCrime : Evidence := .unknown
  acquiredByForbiddenSelfHelp : Evidence := .unknown
  holderGoodFaithAtAcquisition : Evidence := .unknown
  heirControl : ActualHeirControl := .unsettled
  damageId : String := ""
  requirementsOfTortDamages : Evidence := .unknown
  deriving Repr

def Facts.byCrime (f : Facts) : Guard :=
  .fact "Die bezeichnete Person erlangte gerade den Erbschaftsgegenstand durch eine Straftat"
    f.acquiredByCrime [tortId]

def Facts.selfHelp (f : Facts) : Guard := .all [
  f.recovery.item.thing [tortId],
  .fact "Gerade diese Sache erlangte der Erbschaftsbesitzer durch verbotene Eigenmacht"
    f.acquiredByForbiddenSelfHelp [tortId]]

def Facts.selfHelpLiability (f : Facts) : Guard :=
  let r := f.recovery
  let src := [goodFaithExceptionId]
  .all [f.selfHelp, .any [
    .deny (.fact "Erbschaftsbesitzer war bei Erlangung der Sache gutgläubig"
      f.holderGoodFaithAtAcquisition src),
    f.heirControl.before r.matter r.item r.since src]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let r := f.recovery
  let m := r.matter
  let base := r.scope m.context.asOf
  let byCrime := Guard.all [base, f.byCrime]
  let bySelfHelp := Guard.all [base, f.selfHelpLiability]
  [branch "estate-tort-law-applies-after-crime" r.item.id
    "Für den durch die Straftat erlangten Erbschaftsgegenstand gilt der Schadensersatzmaßstab des Deliktsrechts."
    [tortId] byCrime r.since,
   branch "estate-tort-law-applies-after-forbidden-self-help" r.item.id
    "Für die durch verbotene Eigenmacht erlangte Sache sind die deliktsrechtlichen Schadensersatzvorschriften anwendbar."
    [tortId, goodFaithExceptionId] bySelfHelp r.since,
   branch "good-faith-bars-self-help-liability-without-prior-actual-control" r.item.id
    "Der gute Glaube sperrt den Deliktspfad wegen verbotener Eigenmacht, da der Erbe die Sache vorher nachweislich noch nicht tatsächlich in Besitz genommen hatte."
    [goodFaithExceptionId] (.all [base, f.selfHelp,
      .fact "Erbschaftsbesitzer war für diesen Vorgang gutgläubig" f.holderGoodFaithAtAcquisition [goodFaithExceptionId],
      .deny (f.heirControl.before m r.item r.since [goodFaithExceptionId])]) r.since,
   branch "concrete-tort-damages-owed" f.damageId
    "Für den bezeichneten Schaden sind die weiteren Voraussetzungen des einschlägigen Deliktsanspruchs erfüllt."
    [tortId] (.all [.any [byCrime, bySelfHelp],
      .check "Der gesondert geprüfte Deliktsschaden ist bezeichnet" !f.damageId.isEmpty,
      .fact "Rechtsverletzung, Verschulden, Schaden und Zurechnung sind für diesen Deliktsanspruch geprüft"
        f.requirementsOfTortDamages [tortId]])]

end Tort

namespace Prescription

inductive RecoveryLimitation where
  | notYet (verified : Evidence)
  | expired (firstExpired : Observed) (verified : Evidence)
  | unsettled
  | disputed
  deriving Repr

structure Facts where
  recovery : Recovery
  possessesAsEstateProperty : Evidence := .unknown
  invocationConcernsThing : Evidence := .unknown
  limitation : RecoveryLimitation := .unsettled
  prescriptionOtherwiseEstablished : Evidence := .unknown
  deriving Repr

def Facts.barredByLimitation (f : Facts) : Guard :=
  let c := f.recovery.matter.context
  match f.limitation with
  | .notYet .yes => .bottom
  | .notYet e => unresolved "Verjährung gerade des bezeichneten Erbschaftsanspruchs bis Bewertungszeitpunkt geprüft" e [prescriptionId]
  | .expired e .yes => if e.occurred == .yes then
      c.observe e "Die Verjährung dieses Erbschaftsanspruchs ist bis zur Bewertung eingetreten" c.asOf [prescriptionId]
    else unresolved "Zeitpunkt der konkret festgestellten Verjährung ist geklärt" e.occurred [prescriptionId]
  | .expired _ e => unresolved "Verjährungsstand ist einschließlich Entstehung, Dauer und Hemmung geprüft" e [prescriptionId]
  | .unsettled => .fact "Rechtlich geprüfte Verjährung dieses Erbschaftsanspruchs festgestellt" .unknown [prescriptionId]
  | .disputed => .fact "Verjährung dieses Erbschaftsanspruchs widersprüchlich festgestellt" .disputed [prescriptionId]

def Facts.scope (f : Facts) : Guard :=
  let r := f.recovery
  .all [r.scope r.matter.context.asOf, r.item.thing [prescriptionId],
    .fact "Erbschaftsbesitzer hat die bezeichnete Sache noch als zur Erbschaft gehörend in Besitz"
      f.possessesAsEstateProperty [prescriptionId],
    .fact "Berufung auf Ersitzung betrifft dieselbe Sache gegenüber diesem Erben"
      f.invocationConcernsThing [prescriptionId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let subj := f.recovery.item.id
  [branch "cannot-rely-on-prescription-against-this-heir" subj
    "Der Erbschaftsbesitzer kann sich gegenüber diesem Erben bis zur Verjährung des Erbschaftsanspruchs nicht auf die Ersitzung der Sache berufen."
    [prescriptionId] (.all [f.scope, .deny f.barredByLimitation]),
   branch "prescription-defense-no-longer-excluded-by-2026" subj
    "Mit Verjährung des bezeichneten Erbschaftsanspruchs ist die spezielle Berufungssperre aus § 2026 nicht mehr einschlägig."
    [prescriptionId] (.all [f.scope, f.barredByLimitation]),
   branch "independent-prescription-requirements-established" subj
    "Die von § 2026 verschiedenen Voraussetzungen der geltend gemachten Ersitzung sind eigenständig festgestellt."
    [prescriptionId] (.all [f.scope,
      .fact "Voraussetzungen der geltend gemachten Ersitzung für Person, Sache und Zeitraum sind eigenständig belegt"
        f.prescriptionOtherwiseEstablished [prescriptionId]])]

end Prescription

namespace Disclosure

structure Delivery where
  actor : String
  estate : String
  recipient : String
  statement : Observed := {}
  coveredEstateContent : Evidence := .unknown
  coveredWhereabouts : Evidence := .unknown
  deriving Repr

structure ThirdPartyControl where
  item : Asset
  tookActualControl : Observed := {}
  tookBy : String
  verificationOfActualControl : Evidence := .unknown
  itemBelongedToEstate : Evidence := .unknown
  notAnEstatePossessor : Evidence := .unknown
  heirControl : ActualHeirControl := .unsettled
  deriving Repr

def ThirdPartyControl.qualified (f : ThirdPartyControl) (m : Matter) (time : Tick) : Guard :=
  let refs := [otherHolderDisclosureId]
  .all [m.checked time refs, f.item.checked m refs, f.item.thing refs,
    .check "Inbesitznahme betrifft dieselbe andere Person und denselben Nachlass"
      (!f.tookBy.isEmpty && f.tookBy == m.possessor),
    m.context.observe f.tookActualControl "Andere Person hat Sache aus dem Nachlass in Besitz genommen" time refs,
    .fact "Festgestellt ist eine konkrete tatsächliche Inbesitznahme" f.verificationOfActualControl refs,
    .fact "Die bezeichnete Sache gehörte zum Nachlass" f.itemBelongedToEstate refs,
    .fact "Die andere Person ist tatsächlich kein Erbschaftsbesitzer" f.notAnEstatePossessor refs,
    .deny (f.heirControl.before m f.item f.tookActualControl.time refs)]

structure Facts where
  matter : Matter
  holder : Option PossessionOrigin := none
  other : Option ThirdPartyControl := none
  delivered : Option Delivery := none
  deriving Repr

def Facts.findings (f : Facts) : List (Branch String) :=
  let m := f.matter
  let regular := f.holder.elim .bottom (·.holder m m.context.asOf)
  let other := f.other.elim .bottom (·.qualified m m.context.asOf)
  let scope := s!"{m.possessor} gegenüber {m.heir.heir}"
  (f.holder.elim [] fun _ => [branch "estate-possessor-must-disclose-estate-and-whereabouts" scope
    "Erbschaftsbesitzer muss dem Erben über den Bestand der Erbschaft und den Verbleib der Erbschaftsgegenstände Auskunft erteilen."
    [disclosureId] regular]) ++
  (f.other.elim [] fun o => [branch "early-third-party-possessor-must-disclose" scope
    "Die andere Person schuldet wegen der zeitlich früheren Inbesitznahme dieselbe Auskunft über Bestand und Verbleib."
    [otherHolderDisclosureId] other o.tookActualControl.time]) ++
  (f.delivered.elim [] fun d => [branch "estate-disclosure-has-been-provided" scope
    "Die Auskunft gegenüber dem Erben über Bestand und Verbleib ist im abgegrenzten Fall erteilt worden."
    [disclosureId, otherHolderDisclosureId] (.all [
      (match d.statement.time with
       | some t => .any [f.holder.elim .bottom (·.holder m t), f.other.elim .bottom (·.qualified m t)]
       | none => .fact "Auskunft erfolgte ab Beginn der bezeichneten Auskunftspflicht" .unknown [disclosureId]),
      .check "Auskunft ist dem Erben dieses Nachlasses von der auskunftspflichtigen Person erteilt"
        (d.actor == m.possessor && d.recipient == m.heir.heir && d.estate == m.context.estate),
      m.context.observe d.statement "Konkrete Auskunft ist erteilt" m.context.asOf [disclosureId],
      .fact "Bestand der Erbschaft ist im geschuldeten Umfang beantwortet" d.coveredEstateContent [disclosureId],
      .fact "Verbleib der Erbschaftsgegenstände ist im geschuldeten Umfang beantwortet"
        d.coveredWhereabouts [disclosureId]]) d.statement.time])

def Facts.toPackageCase (f : Facts) : PackageCase :=
  packageCase f.matter.context f.findings
    ["Auskunftspflicht und Auskunftserteilung sind getrennt. Bei § 2027 Abs. 2 zählt die tatsächliche Besitzergreifung durch den Erben, die erbrechtliche Besitznachfolge nach § 857 allein belegt sie nicht."]

end Disclosure

structure Assessment where
  recovery : Recovery
  ability : Ability := .unsettled
  uses : Option UseRecord := none
  value : Option EnrichmentBalance := none
  applyEnrichmentToUse : Bool := false
  history : Heightened.History := {}
  omitted : Option Heightened.OmittedUse := none
  harm : Option Heightened.Harm := none
  deriving Repr

def Assessment.findings (f : Assessment) : List (Branch String) :=
  let r := f.recovery
  let k := if f.applyEnrichmentToUse then f.uses.map ReturnObject.drawnUse else some .receivedAsset
  r.findings (if f.applyEnrichmentToUse then .unsettled else f.ability) ++
  (f.uses.elim [] (·.findings r)) ++
  (k.elim [branch "enrichment-rules-govern-impossible-return" r.item.id
      "Die Bereicherungsfolge für eine nicht herausgebbare Nutzung erfordert deren konkrete Identifikation."
      [enrichmentId] (.fact "Betroffene tatsächlich gezogene Nutzung ist bezeichnet" .unknown [enrichmentId])]
    fun k => EnrichmentFacts.findings ⟨r, k, f.ability, f.value⟩) ++
  Heightened.usesFindings r f.history f.uses f.omitted ++
  f.harm.elim [] (·.findings r f.history)

def Assessment.toPackageCase (f : Assessment) : PackageCase :=
  packageCase f.recovery.matter.context f.findings
    ["§ 2018 bezieht sich auf das Erlangte aus einer in Wirklichkeit fehlenden Erbenstellung. Einwendung gegen konkrete Herausgabe, Bereicherungsersatz, Haftungsverschärfung und Ansprüche aus Eigentum haben eigene Tatbestände."]

namespace Examples

private def ctx (id description : String) : Estate := ⟨id, description, "E", "Nachlass N", 3, 100, .yes, .yes⟩
private def holder : String := "B"
private def heir : Party := ⟨"H", .yes⟩
private def matter (id description : String) : Matter := ⟨ctx id description, heir, holder, "Erbschaftsanspruch E", .yes⟩
private def car : Asset := ⟨"Wagen W", "Nachlass N", .thing ⟨"Wagen W", .movable⟩⟩
private def farm : Asset := ⟨"Obstgrundstück", "Nachlass N", .thing ⟨"Obstgrundstück", .land⟩⟩
private def means : Asset := ⟨"Kaufgeld K", "Nachlass N", .otherRight⟩
private def debt : Asset := ⟨"Surrogatforderung F", "Nachlass N", .receivable "D"⟩
private def origin (a : Asset := car) : PossessionOrigin := ⟨a, holder, .at 7, .yes, .yes, .yes⟩
private def actual (id description : String) (a : Asset := car) : Recovery := ⟨matter id description, origin a, .original⟩
private def calm : Heightened.History := { pendencyDossierComplete := .yes, initialBadFaith := .no, knowledgeDossierComplete := .yes }
private def review (id description : String) (a : Asset := car) : Assessment :=
  { recovery := actual id description a, ability := .canReturn .yes, history := calm }

private def apparent := review "E2018-recovery-for-actual-heir"
  "B erhielt den Wagen aus dem Nachlass, weil er sich für den Erben hielt. Das dafür angenommene eigene Erbrecht besteht nicht und der wirkliche Erbe H ist zur Geltendmachung befugt."
private def mereControl : Assessment := {
  review "E2018-possession-without-claim-to-inheritance"
    "B nahm den Wagen aus einem eigenen Vertragsverhältnis in Besitz. Ein Bezug zu einem beanspruchten Erbrecht ist ausdrücklich verneint." with
  recovery := { actual "E2018-possession-without-claim-to-inheritance" "Kein Erwerb kraft beanspruchten Erbrechts" with
    entry := { origin car with cameByClaimingOwnInheritance := .no } } }
private def allegedRightOpen : Assessment := {
  review "E2018-actual-inheritance-right-open" "Es ist noch nicht geklärt, ob B entgegen der Auffassung von H selbst im fraglichen Umfang Erbe ist." with
  recovery := { actual "E2018-actual-inheritance-right-open" "Rechtsstellung von B offen" with
    entry := { origin car with lacksAssertedInheritanceRight := .unknown } } }

private def itemSurrogate : Surrogation := ⟨farm, means, holder, .at 13, .yes, .yes, .yes⟩
private def replacement : Assessment := {
  review "E2019-item-bought-with-estate-money" "B kauft das Grundstück aus rechtlich zugeordneten Mitteln der Erbschaft." with
  recovery := ⟨matter "E2019-item-bought-with-estate-money" "Grundstück wurde rechtsgeschäftlich mit Erbschaftsmitteln erworben.",
    origin means, .surrogate itemSurrogate⟩ }
private def mixedFundsUnresolved : Assessment := {
  replacement with
  recovery := ⟨matter "E2019-mixed-sources-unresolved" "B kauft aus einem Konto mit Nachlass- und Privatmitteln. Die konkrete Zuordnung zur Erbschaft ist offen.",
    origin means, .surrogate { itemSurrogate with legallyAllocatedToTracedMeans := .unknown }⟩ }

private def receivable (id description : String) (know : Debtor.Knowledge) : Debtor.Context :=
  ⟨matter id description, origin means, ⟨debt, means, holder, .at 13, .yes, .yes, .yes⟩, "D", debt.id, know⟩
private def payoff : Debtor.Operation := {
  kind := .discharge
  recipient := .originalHolder
  person := holder
  debtor := "D"
  receivable := debt.id
  occurred := .at 25
  transactionOrPendencyVerified := .yes }
private def paidBeforeKnowledge : Debtor.Facts := {
  receipt := receivable "E2019-debtor-pays-before-knowledge"
    "D hat bei t=25 vor Kenntnis der Zuordnung an B geleistet. Die früheste tatsächliche Kenntnis der Zugehörigkeit zur Erbschaft trat bei t=30 ein." (.learned (.at 30) .yes)
  operation := some payoff }
private def paidAfterKnowledge : Debtor.Facts := {
  receipt := receivable "E2019-debtor-pays-after-knowledge" "D leistet bei t=25 an B, obwohl D von der Zugehörigkeit zur Erbschaft seit t=20 weiß."
    (.learned (.at 20) .yes)
  operation := some payoff }
private def debtorKnowledgeOpen : Debtor.Facts := {
  receipt := receivable "E2019-debtor-knowledge-open" "Die Forderung ist der Erbschaft zugeordnet. Ob D die Zuordnung vor seiner Leistung kannte, ist offen." .unsettled
  operation := some payoff }
private def invalidNoticeEvidence : Debtor.Facts := {
  receipt := receivable "E2019-rejected-notice-is-no-complete-knowledge-record"
    "Der vorgelegte Hinweis von t=20 belegt keine tatsächliche Kenntnis der Zuordnung. Der tatsächliche Kenntnisstand von D bei der Leistung bleibt ungeklärt." (.learned (.at 20) .no)
  operation := some payoff }
private def beforeDebtorKnowledge : Debtor.Facts := {
  receipt := receivable "E2019-attribution-before-knowledge" "D kennt die Zugehörigkeit nach vollständig belegter Geschichte im abgefragten Zeitpunkt nicht." (.noneThrough 100 .yes) }
private def creditorDefense : Debtor.Setoff := ⟨"Gegenforderung G", holder, .at 15, .at 22, some 40, .yes⟩
private def offsetPreserved : Debtor.Facts := {
  receipt := receivable "E2019-debtor-offset-before-knowledge" "D erwarb seine Gegenforderung vor Kenntnis und sie wurde vor der Nachlassforderung fällig. Sonstige Voraussetzungen der Aufrechnung sind erfüllt." (.learned (.at 20) .yes)
  setoff := some creditorDefense }
private def offsetMaturityBars : Debtor.Facts := {
  receipt := receivable "E2019-debtor-offset-matures-too-late" "D erwarb die Gegenforderung vorher. Sie wurde erst nach Kenntnis der Zuordnung und später als die Nachlassforderung fällig." (.learned (.at 20) .yes)
  setoff := some { creditorDefense with counterclaimMatured := .at 42 } }
private def offsetAcquisitionBars : Debtor.Facts := {
  receipt := receivable "E2019-counterclaim-acquired-with-knowledge" "D hatte beim Erwerb der Gegenforderung bereits Kenntnis von der Nachlasszuordnung." (.learned (.at 14) .yes)
  setoff := some creditorDefense }
private def secondCreditorPayment : Debtor.Facts := {
  receipt := receivable "E2019-second-assignment-protects-debtor" "B hat die Forderung nach dem Surrogaterwerb nochmals an X abgetreten. D leistet bei t=25 an X, ohne die Zuordnung der Forderung zur Erbschaft zu kennen." (.noneThrough 100 .yes)
  operation := some { payoff with recipient := .later "X" .assignedAgain (.at 19) .yes, person := "X" } }
private def judgmentBeforeKnowledge : Debtor.Facts := {
  receipt := receivable "E2019-final-judgment-knowledge-at-pendency"
    "D kannte die Zugehörigkeit bei Rechtshängigkeit bei t=25 nicht. Vor Rechtskraft des Urteils bei t=43 erlangte D bei t=33 Kenntnis." (.learned (.at 33) .yes)
  operation := some { payoff with kind := .judgment, finalJudgment := .at 43, finalJudgmentAboutThisClaim := .yes } }
private def judicialTransfer : Debtor.Facts := {
  receipt := receivable "E2019-court-transfer-and-transaction" "Die Forderung wird X bei t=19 gerichtlich überwiesen. D schließt mit X bei t=25 ohne Kenntnis der Zugehörigkeit ein konkret geprüftes Geschäft." (.noneThrough 100 .yes)
  operation := some { payoff with recipient := .later "X" .transferredByCourt (.at 19) .yes, person := "X", kind := .transaction } }

private def fruit : Objects.YieldFacts := {
  yieldItem := "Geerntete Äpfel"
  origin := farm.id
  originKind := .thing
  naturalProductOfThing := .yes }
private def ownedFruit : UseRecord := ⟨fruit, .at 16, holder, .yes⟩
private def fruitReturn : Assessment := {
  review "E2020-owned-fruit-returned-by-possessor"
    "B hat auf dem Nachlassgrundstück Äpfel geerntet. Sein Eigentumserwerb an den Früchten ist rechtlich belegt." farm with uses := some ownedFruit }
private def unexplainedUse : Assessment := {
  review "E2020-drawing-use-open" "Die Äpfel wurden auf dem Grundstück festgestellt. Ob B sie tatsächlich gezogen hat, steht nicht fest." farm with
  uses := some { ownedFruit with drawn := {} } }
private def consumed (id description : String) (remaining : Option Nat) : Assessment := {
  review id description with
  ability := .cannotReturn (.at 15) .yes
  value := some ⟨car.id, some 80, remaining, .yes, .yes, .no⟩ }
private def netValue := consumed "E2021-restitution-in-kind-impossible-net-value"
  "Der Wagen ging nach Erlangung unter. Befund zu Wert und verbleibender Bereicherung lautet 80 und 35 Einheiten im gewöhnlichen Bereicherungspfad." (some 35)
private def noNetValue := consumed "E2021-complete-loss-of-enrichment"
  "Ersetzbarer Wert ist rechtlich geprüft. Die noch vorhandene Bereicherung ist im anwendbaren gewöhnlichen Bereicherungspfad mit null belegt." (some 0)
private def balancesOpen := consumed "E2021-only-regime-known" "Die Rückgabe ist unmöglich. Die Höhe der noch vorhandenen Bereicherung ist ungeklärt." none
private def usesConsumed : Assessment := {
  review "E2021-enrichment-for-consumed-fruits" "B hat die gezogenen Früchte verbraucht. Im geprüften gewöhnlichen Bereicherungspfad sind Wert 30 und Rest 20 bekannt." farm with
  uses := some ownedFruit
  applyEnrichmentToUse := true
  ability := .cannotReturn (.at 19) .yes
  value := some ⟨fruit.yieldItem, some 30, some 20, .yes, .yes, .no⟩ }
private def eventPredatesReceipt : Assessment := {
  consumed "E2021-loss-before-receipt" "Der einzige vorgebrachte Untergang liegt vor der Erlangung des Wagens. Ein späterer Untergang ist nicht festgestellt." (some 25) with
  ability := .cannotReturn (.at 5) .yes }

private def outlay (id description : String) (a : Asset := car) : Expenses.Review := {
  recovery := actual id description a
  history := calm
  payment := ⟨"Ausgabe P", "Nachlass N", holder, .at 17, some 50, .yes, .onSpecificThing a.id⟩
  offset := ⟨some 20, .yes, .yes⟩
  costCanBeAllocatedToThisRestitution := .yes }
private def baseCosts := outlay "E2022-all-expenses-net-of-enrichment"
  "Die vor Rechtshängigkeit getätigte Ausgabe umfasst eine zugeordnete, rechtlich überprüfte Verschönerung. Von 50 Einheiten deckt die Anrechnung nach § 2021 schon 20."
private def fullyOffset : Expenses.Review := {
  outlay "E2022-no-reimbursement-for-covered-expense" "Die rechtlich wirksame Anrechnung deckt die gesamten 50 Einheiten derselben Ausgabe." with
  offset := ⟨some 50, .yes, .yes⟩ }
private def estateDebtCosts : Expenses.Review := {
  outlay "E2022-decedent-debt-payment-as-expense-and-wider-claim"
    "B hat die bezeichnete Erblasserschuld tatsächlich bezahlt. Für die nicht auf eine einzelne Sache gemachte Aufwendung sind die Voraussetzungen eines gesetzlich weitergehenden Anspruchs ausdrücklich festgestellt." with
  payment := { baseCosts.payment with category := .estateDebt ⟨"Schuld D", "Nachlass N", "H", "G", .decedent, .yes⟩ }
  wider := some ⟨.yes, "§ 683 Satz 1 in Verbindung mit § 670 BGB", some 12, .yes⟩ }
private def estateChargeCosts : Expenses.Review := {
  outlay "E2022-payment-of-estate-charge" "B hat eine rechtlich zugeordnete Last der Erbschaft bezahlt." with
  payment := { baseCosts.payment with category := .estateCharge "Last L" .yes } }
private def contradictoryExpenseScope : Expenses.Review := {
  outlay "E2022-specific-expense-alleged-as-wider-general-expense"
    "B gab den Betrag nach belegter Akte gerade für den Wagen aus. Zugleich wird dieselbe Ausgabe für einen weitergehenden Ersatz als keinem Einzelgegenstand zugeordnet bezeichnet." with
  wider := some ⟨.yes, "§ 670 BGB", some 12, .yes⟩ }

private def absence := Expenses.Action.absent
private def procedure : Expenses.Procedure := {
  holdsThingAtAssessment := .yes
  acquisitionThroughIntentionalTort := .no
  satisfaction := absence
  regainedByHeir := absence
  expressApproval := absence
  reservationOffer := absence
  reservationAccepted := absence
  gaveBackByHeir := absence
  releasedToHeir := absence
  broughtToCourt := absence }
private def unauthorizedRetention := outlay "E2022-no-retention-after-intentional-tort"
  "Es besteht ein ungedeckter Ersatzposten. B hat die Sache jedoch durch vorsätzliche unerlaubte Handlung erlangt."
private def action (person : String) (time : Tick) (thing : String := car.id) : Expenses.Action :=
  ⟨baseCosts.payment.id, thing, person, .at time, .yes⟩
private def reservedApproval : Expenses.Procedure := {
  procedure with
  holdsThingAtAssessment := .no
  regainedByHeir := action "H" 32
  reservationOffer := action holder 28
  reservationAccepted := action "H" 32 }
private def ownerReturns : Expenses.Procedure := {
  procedure with regainedByHeir := action "H" 30, gaveBackByHeir := action "H" 40 }
private def expiredCosts : Expenses.Procedure := {
  procedure with
  holdsThingAtAssessment := .no
  regainedByHeir := action "H" 28
  releasedToHeir := action holder 28
  expiryPeriod := .oneMonth
  expiryClock := ⟨some 28, some 59, .yes⟩ }
private def demandRound : Expenses.RequestRound := ⟨action holder 21, some 30, some 28, .yes, absence⟩
private def realization : Expenses.Realization := { first := demandRound, enforcementRouteVerified := .yes }
private def challengedRealization : Expenses.Realization := {
  first := { demandRound with disputed := action "H" 24 }
  finalDecision := action "Gericht" 35
  finalAmount := some 27
  renewed := some ⟨action holder 40, some 27, some 52, .yes, absence⟩
  enforcementRouteVerified := .yes }
private def costsCase (case : Expenses.Review) (p : Option Expenses.Procedure := none)
    (l : Option Expenses.Realization := none) : PackageCase :=
  packageCase case.recovery.matter.context (case.findings ++ p.elim [] (·.findings case l))
    ["Verwendung, Anrechnung, Höhe, Recht zur Zurückbehaltung und gerichtliche Geltendmachung werden getrennt geprüft. Rechtlich errechnete Ausschlussfristen und entstandene Entschädigungstatbestände werden als geprüfte Eingaben übernommen."]

private def propertyDamage (t : Tick) (fault : Evidence := .yes) : Heightened.Harm :=
  ⟨"Sachschaden S", car.id, .at t, .deterioration, .yes, fault, .no⟩
private def pending : Heightened.History := {
  calm with litigation := some ⟨"Erbschaftsanspruch E", holder, "Nachlass N", .at 21, .yes⟩ }
private def damageInTime (id description : String) (when : Tick) (history : Heightened.History) (fault : Evidence := .yes) : Assessment := {
  review id description with history, harm := some (propertyDamage when fault) }
private def pendingDamage := damageInTime "E2023-culpable-damage-after-pendency"
  "Der Erbschaftsanspruch ist seit t=21 rechtshängig. Die Sachverschlechterung ist bei t=29 durch B schuldhaft verursacht." 29 pending
private def noFaultDamage := damageInTime "E2023-damage-without-fault"
  "Schaden nach Rechtshängigkeit ist belegt, Verschulden an der konkreten Verschlechterung ist ausgeschlossen." 29 pending .no
private def damageEarlier := damageInTime "E2023-no-retroactive-pendency"
  "Die Verschlechterung geschah bei t=18. Die Rechtshängigkeit trat erst bei t=21 ein." 18 pending
private def harvestedAfterPendency : Assessment := {
  review "E2023-drawn-and-culpably-omitted-fruits" "Nach Rechtshängigkeit bei t=21 zog B bei t=31 tatsächliche Nutzungen. Weitere, gesondert bezeichnete Erträge ließ B bei t=34 schuldhaft ausfallen." farm with
  history := pending
  uses := some { ownedFruit with drawn := .at 31 }
  omitted := some ⟨{ fruit with yieldItem := "Ausgefallene weitere Ernte" }, .at 34, .yes, .yes, .yes⟩ }
private def usefulAfterPendency : Expenses.Review := {
  outlay "E2023-useful-expense-just-after-pendency" "B hat eine bloß nützliche Ausgabe für den Wagen nach Rechtshängigkeit getätigt." with
  history := pending
  payment := { baseCosts.payment with incurred := .at 25 }
  afterTightening := .merelyUseful }
private def necessaryAfterPendency : Expenses.Review := {
  outlay "E2023-necessary-expense-after-pendency" "B hat nach Rechtshängigkeit eine notwendige Verfügung über die Sache getroffen. Die Voraussetzungen für Ersatz nach Geschäftsführung ohne Auftrag sind für diese Aufwendung geprüft." with
  history := pending
  payment := { baseCosts.payment with incurred := .at 25 }
  afterTightening := .necessary .yes
  heightenedOutstandingAmount := some 24
  heightenedAmountVerified := .yes }
private def necessaryAfterPendencyUnpriced : Expenses.Review := {
  outlay "E2023-heightened-expense-amount-for-procedure-open"
    "Der Ersatz für eine notwendige Verwendung nach Rechtshängigkeit ist geprüft. Welche Höhe für die Ausübung des konkreten Zurückbehaltungsrechts verbleibt, ist offen." with
  history := pending
  payment := { baseCosts.payment with incurred := .at 25 }
  afterTightening := .necessary .yes }
private def unrelatedPendency : Expenses.Review := {
  outlay "E2023-another-claim-does-not-close-pendency-history"
    "Die Partei legt einen Nachweis zu einem anderen Prozess vor. Ob der maßgebliche Erbschaftsanspruch bereits rechtshängig war, ist ungeklärt." with
  history := { calm with
    litigation := some ⟨"Anderer Anspruch", holder, "Nachlass N", .at 12, .yes⟩
    pendencyDossierComplete := .no } }
private def initialBad := damageInTime "E2024-bad-faith-at-estate-possession"
  "B war bei Beginn des Erbschaftsbesitzes bei t=7 nicht gutgläubig. Schaden trat bei t=12 schuldhaft ein." 12 { calm with initialBadFaith := .yes }
private def actualLearning : Heightened.History := { calm with later := some ⟨.at 40, .yes⟩ }
private def damageAfterLearning := damageInTime "E2024-damage-after-actual-knowledge"
  "B erfuhr bei t=40 tatsächlich, dass das beanspruchte Erbrecht fehlt. Schaden trat schuldhaft bei t=50 ein." 50 actualLearning
private def damageBeforeLearning := damageInTime "E2024-later-knowledge-does-not-reach-past"
  "Der Schaden liegt bei t=35, die erste wirkliche Kenntnis vom fehlenden Erbrecht bei t=40. Bei Erwerb war B gutgläubig." 35 actualLearning
private def constructiveOnly := damageInTime "E2024-no-later-shift-for-constructive-knowledge"
  "B war anfangs gutgläubig. Für t=40 ist nur ein Kennenmüssen belegt. Tatsächliche spätere Kenntnis wird verneint." 50
  { calm with later := some ⟨.at 40, .no⟩ }
private def delayOnly : Assessment := {
  damageInTime "E2024-further-delay-remains"
    "Aus einer gesondert geprüften Verzugspflicht folgt Ersatz des bezeichneten kausalen Schadens bei t=35. Kenntnis des fehlenden Erbrechts erlangt B erst später." 35 actualLearning with
  harm := some { propertyDamage 35 with widerDelayCompensationVerified := .yes } }

private def tortCase (id description : String) : Tort.Facts :=
  ⟨actual id description, .no, .yes, .yes, .noneThrough 100 .yes, "Schaden S", .yes⟩
private def selfHelpByGoodFaith := tortCase "E2025-good-faith-self-help-without-actual-control"
  "B erlangt die Sache durch verbotene Eigenmacht in gutem Glauben. H hat den Besitz an der Sache vorher nach vollständig belegter Geschichte nie tatsächlich ergriffen."
private def holderAfterHeir : Tort.Facts := {
  tortCase "E2025-prior-actual-possession-enables-self-help-liability"
    "B erlangt die Sache durch verbotene Eigenmacht bei t=7, nachdem H sie bereits tatsächlich bei t=5 in Besitz genommen hatte." with
  heirControl := .took "H" car.id (.at 5) .yes }
private def badFaithSelfHelp : Tort.Facts := {
  tortCase "E2025-bad-faith-self-help-without-prior-control"
    "B war beim Erwerb der Sache durch verbotene Eigenmacht nicht gutgläubig. Die Sache hatte H zuvor nachweislich noch nicht in Besitz genommen." with
  holderGoodFaithAtAcquisition := .no }
private def crime : Tort.Facts := {
  tortCase "E2025-crime-independent-of-self-help-exception"
    "Die konkrete Erlangung durch eine Straftat ist belegt. Die Haftung soll auch ohne frühere tatsächliche Besitzergreifung des Erben festgestellt werden." with
  acquiredByCrime := .yes
  acquiredByForbiddenSelfHelp := .no }
private def controlOpen : Tort.Facts := {
  tortCase "E2025-actual-possession-of-heir-unresolved"
    "B war bei Erwerb gutgläubig, und verbotene Eigenmacht ist festgestellt. Zur tatsächlichen früheren Besitzergreifung des H fehlen Belege." with
  heirControl := .unsettled }

private def prescriptionCase (id description : String) (lim : Prescription.RecoveryLimitation) : Prescription.Facts :=
  ⟨actual id description, .yes, .yes, lim, .yes⟩
private def prescriptionBar := prescriptionCase "E2026-prescription-not-opposable-before-limitation"
  "B beruft sich für die als zur Erbschaft gehörend besessene Sache auf Ersitzung. Deren Voraussetzungen sind sonst belegt, der konkrete Erbschaftsanspruch ist unverjährt." (.notYet .yes)
private def prescriptionAfter := prescriptionCase "E2026-prescription-bar-ends-on-limitation"
  "Für diese Sache und denselben Erbschaftsanspruch ist die Verjährung bei t=75 eingetreten. Die bezeichneten Ersitzungsvoraussetzungen sind gesondert festgestellt." (.expired (.at 75) .yes)
private def prescriptionOpen := prescriptionCase "E2026-recovery-limitation-unsettled"
  "Ob der konkret maßgebliche Erbschaftsanspruch verjährt ist, steht bei sonst belegten Voraussetzungen der Ersitzung noch nicht fest." .unsettled

private def ordinaryDisclosure : Disclosure.Facts := {
  matter := matter "E2027-estate-possessor-must-disclose"
    "Erbschaftsbesitzer B schuldet H Bestands- und Verbleibsauskunft. B hat die vollständige Auskunft über beide Themen bei t=50 erteilt."
  holder := some (origin car)
  delivered := some ⟨holder, "Nachlass N", "H", .at 50, .yes, .yes⟩ }
private def thirdPartyDisclosure (id description : String) (history : ActualHeirControl) : Disclosure.Facts := {
  matter := matter id description
  other := some ⟨car, .at 12, holder, .yes, .yes, .yes, history⟩ }
private def firstControl := thirdPartyDisclosure "E2027-third-party-acts-before-actual-heir-control"
  "B ist kein Erbschaftsbesitzer, nahm die Nachlasssache aber bei t=12 in Besitz. H hatte den erbrechtlichen Besitz schon beim Erbfall erworben, ergriff tatsächlichen Besitz jedoch erstmals bei t=20."
  (.took "H" car.id (.at 20) .yes)
private def laterControl := thirdPartyDisclosure "E2027-third-party-acts-after-actual-heir-control"
  "B ist kein Erbschaftsbesitzer und nimmt die Sache bei t=12 in Besitz. H hatte sie bei t=8 schon tatsächlich in Besitz genommen."
  (.took "H" car.id (.at 8) .yes)
private def differentThing := thirdPartyDisclosure "E2027-heir-control-of-different-thing"
  "H hat bei t=8 eine andere Sache in Besitz genommen. Zur tatsächlichen Besitzergreifung des hier geprüften Wagens liegt kein Beleg vor."
  (.took "H" farm.id (.at 8) .yes)

private def estateCase (f : Recovery) (finds : List (Branch String)) (limitation : String) : PackageCase :=
  packageCase f.matter.context finds [limitation]

def cases : List PackageCase :=
  [apparent, mereControl, allegedRightOpen, replacement, mixedFundsUnresolved, fruitReturn, unexplainedUse,
    netValue, noNetValue, balancesOpen, usesConsumed, eventPredatesReceipt, pendingDamage, noFaultDamage, damageEarlier,
    harvestedAfterPendency, initialBad, damageAfterLearning, damageBeforeLearning, constructiveOnly, delayOnly].map Assessment.toPackageCase ++
  [paidBeforeKnowledge, paidAfterKnowledge, debtorKnowledgeOpen, invalidNoticeEvidence, beforeDebtorKnowledge, offsetPreserved, offsetMaturityBars,
    offsetAcquisitionBars, secondCreditorPayment, judgmentBeforeKnowledge, judicialTransfer].map Debtor.Facts.toPackageCase ++
  [costsCase baseCosts (some procedure) (some realization),
    costsCase fullyOffset (some procedure),
    costsCase estateDebtCosts (some reservedApproval),
    costsCase estateChargeCosts (some ownerReturns),
    costsCase contradictoryExpenseScope,
    costsCase unauthorizedRetention (some { procedure with acquisitionThroughIntentionalTort := .yes }),
    costsCase (outlay "E2022-expiry-of-expense-claim-after-return" "H erhält die Sache bei t=28. Bis zum rechtlich berechneten Fristablauf bei t=59 gab es weder eine gerichtliche Geltendmachung durch B noch Genehmigung." ) (some expiredCosts),
    costsCase (outlay "E2022-dispute-final-amount-and-renewal" "H bestreitet vor erstem Fristablauf. Gericht stellt den Betrag fest, B fordert erneut wirksam zur Erklärung auf.") (some procedure) (some challengedRealization),
    costsCase usefulAfterPendency, costsCase necessaryAfterPendency (some procedure),
    costsCase necessaryAfterPendencyUnpriced (some procedure), costsCase unrelatedPendency] ++
  [selfHelpByGoodFaith, holderAfterHeir, badFaithSelfHelp, crime, controlOpen].map (fun f =>
    estateCase f.recovery f.findings "§ 2025 ordnet den deliktischen Maßstab zu. Straftat, verbotene Eigenmacht und konkrete deliktische Anspruchsmerkmale werden für den sachlichen Umfang eigens belegt.") ++
  [prescriptionBar, prescriptionAfter, prescriptionOpen].map (fun f =>
    estateCase f.recovery f.findings "Verjährung des konkreten Erbschaftsanspruchs und sonstige Voraussetzungen der Ersitzung sind jeweils eigenständig festgestellt.") ++
  [ordinaryDisclosure, firstControl, laterControl, differentThing].map Disclosure.Facts.toPackageCase

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)

private def supportsAt (rules : List (Branch String)) (id : String) (t : Tick) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established && b.eventAt == some t)

private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)

private def remainsOpen (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
set_option maxRecDepth 8192 in
theorem recoveryAndSurrogatesChecked :
    supports apparent.findings "recovery-against-apparent-unentitled-heir" = true ∧
    supports apparent.findings "recovery-in-kind-outstanding" = true ∧
    refutes mereControl.findings "recovery-against-apparent-unentitled-heir" = true ∧
    remainsOpen allegedRightOpen.findings "recovery-against-apparent-unentitled-heir" = true ∧
    supportsAt replacement.findings "transactional-surrogate-belongs-to-estate" 13 = true ∧
    remainsOpen mixedFundsUnresolved.findings "transactional-surrogate-belongs-to-estate" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1750000 in
theorem debtorDefensesChecked :
    supportsAt paidBeforeKnowledge.findings "surrogate-claim-attributed-independently-of-notice" 13 = true ∧
    supportsAt paidBeforeKnowledge.findings "debtor-must-recognize-attribution-after-knowledge" 30 = true ∧
    supportsAt paidBeforeKnowledge.findings "debtor-operation-protected" 25 = true ∧
    refutes paidAfterKnowledge.findings "debtor-operation-protected" = true ∧
    remainsOpen debtorKnowledgeOpen.findings "debtor-operation-protected" = true ∧
    remainsOpen invalidNoticeEvidence.findings "debtor-operation-protected" = true ∧
    supports beforeDebtorKnowledge.findings "estate-attribution-not-opposable-before-debtor-knowledge" = true ∧
    supports offsetPreserved.findings "debtor-setoff-protected" = true ∧
    refutes offsetMaturityBars.findings "debtor-setoff-protected" = true ∧
    refutes offsetAcquisitionBars.findings "debtor-setoff-protected" = true ∧
    supports secondCreditorPayment.findings "debtor-operation-protected" = true ∧
    supportsAt judgmentBeforeKnowledge.findings "debtor-operation-protected" 43 = true ∧
    supports judicialTransfer.findings "debtor-operation-protected" = true := by decide

theorem EnrichmentBalance.cappedValue_le_still (b : EnrichmentBalance) (left cap : Nat)
    (remaining : b.stillEnriched = some left) (amount : b.cappedValue = some cap) : cap ≤ left := by
  cases valueEq : b.fullValue with
  | none => simp [EnrichmentBalance.cappedValue, valueEq] at amount
  | some value =>
    have h : min value left = cap := by simpa [EnrichmentBalance.cappedValue, valueEq, remaining] using amount
    rw [← h]
    exact Nat.min_le_right _ _

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1750000 in
theorem usesAndUnjustEnrichmentChecked :
    supportsAt fruitReturn.findings "drawn-estate-use-must-be-returned" 16 = true ∧
    supportsAt fruitReturn.findings "estate-possessors-owned-fruit-still-returnable" 16 = true ∧
    remainsOpen unexplainedUse.findings "drawn-estate-use-must-be-returned" = true ∧
    refutes netValue.findings "recovery-in-kind-outstanding" = true ∧
    supports netValue.findings "enrichment-rules-govern-impossible-return" = true ∧
    supports netValue.findings "ordinary-net-enrichment-value" = true ∧
    (netValue.value.bind EnrichmentBalance.cappedValue) = some 35 ∧
    (noNetValue.value.bind EnrichmentBalance.cappedValue) = some 0 ∧
    remainsOpen balancesOpen.findings "ordinary-net-enrichment-value" = true ∧
    supports usesConsumed.findings "enrichment-rules-govern-impossible-return" = true ∧
    remainsOpen eventPredatesReceipt.findings "recovery-in-kind-outstanding" = true ∧
    refutes eventPredatesReceipt.findings "enrichment-rules-govern-impossible-return" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2700000 in
theorem expenseRulesChecked :
    baseCosts.amount = some 30 ∧
    supports baseCosts.findings "uncovered-expense-conditional-on-return" = true ∧
    refutes fullyOffset.findings "uncovered-expense-conditional-on-return" = true ∧
    supports estateDebtCosts.findings "estate-charge-or-debt-payment-counts-as-expense" = true ∧
    supports estateChargeCosts.findings "estate-charge-or-debt-payment-counts-as-expense" = true ∧
    supports estateDebtCosts.findings "wider-expense-claim-preserved" = true ∧
    remainsOpen contradictoryExpenseScope.findings "wider-expense-claim-preserved" = true ∧
    (contradictoryExpenseScope.findings.flatMap (·.guard.premises)).any (·.evidence == .disputed) = true ∧
    supports (procedure.findings baseCosts (some realization)) "estate-holder-may-retain-until-expenses-reimbursed" = true ∧
    supportsAt (procedure.findings baseCosts (some realization)) "expense-realization-after-uncontested-demand" 28 = true ∧
    refutes (({ procedure with acquisitionThroughIntentionalTort := .yes } : Expenses.Procedure).findings baseCosts none)
      "estate-holder-may-retain-until-expenses-reimbursed" = true ∧
    supportsAt (reservedApproval.findings estateDebtCosts none) "expense-approval-by-reserved-acceptance" 32 = true ∧
    supports (reservedApproval.findings estateDebtCosts none) "expense-claim-assertable-after-recovery-or-approval" = true ∧
    supportsAt (ownerReturns.findings estateChargeCosts none) "expense-release-by-return-before-approval" 40 = true ∧
    supportsAt (expiredCosts.findings baseCosts none) "expense-claim-extinguished-at-post-return-deadline" 59 = true ∧
    refutes (procedure.findings baseCosts (some challengedRealization)) "expense-realization-after-uncontested-demand" = true ∧
    supportsAt (procedure.findings baseCosts (some challengedRealization)) "expense-realization-after-judgment-and-renewal" 52 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem heightenedLiabilityChecked :
    supportsAt pendingDamage.findings "heightened-property-damage-pendency" 29 = true ∧
    refutes noFaultDamage.findings "heightened-property-damage-pendency" = true ∧
    refutes damageEarlier.findings "heightened-property-damage-pendency" = true ∧
    supportsAt harvestedAfterPendency.findings "heightened-drawn-property-use-pendency" 31 = true ∧
    supportsAt harvestedAfterPendency.findings "heightened-compensation-for-omitted-use-pendency" 34 = true ∧
    supports usefulAfterPendency.findings "owner-possessor-expense-standard-applies-after-shift" = true ∧
    refutes usefulAfterPendency.findings "expense-reimbursable-under-heightened-owner-standard" = true ∧
    supports necessaryAfterPendency.findings "expense-reimbursable-under-heightened-owner-standard" = true ∧
    remainsOpen unrelatedPendency.findings "uncovered-expense-conditional-on-return" = true ∧
    supportsAt initialBad.findings "heightened-property-damage-initial-bad-faith" 12 = true ∧
    supportsAt damageAfterLearning.findings "heightened-property-damage-later-knowledge" 50 = true ∧
    refutes damageBeforeLearning.findings "heightened-property-damage-later-knowledge" = true ∧
    refutes constructiveOnly.findings "heightened-property-damage-later-knowledge" = true ∧
    supportsAt delayOnly.findings "further-delay-liability-remains" 35 = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem heightenedExpenseProcedureChecked :
  refutes necessaryAfterPendency.findings "uncovered-expense-conditional-on-return" = true ∧
  supports (procedure.findings necessaryAfterPendency none) "estate-holder-may-retain-until-expenses-reimbursed" = true ∧
  remainsOpen (procedure.findings necessaryAfterPendencyUnpriced none) "estate-holder-may-retain-until-expenses-reimbursed" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem tortAndPrescriptionChecked :
    supports selfHelpByGoodFaith.findings "good-faith-bars-self-help-liability-without-prior-actual-control" = true ∧
    refutes selfHelpByGoodFaith.findings "estate-tort-law-applies-after-forbidden-self-help" = true ∧
    supports holderAfterHeir.findings "estate-tort-law-applies-after-forbidden-self-help" = true ∧
    supports badFaithSelfHelp.findings "estate-tort-law-applies-after-forbidden-self-help" = true ∧
    supports crime.findings "concrete-tort-damages-owed" = true ∧
    remainsOpen controlOpen.findings "estate-tort-law-applies-after-forbidden-self-help" = true ∧
    supports prescriptionBar.findings "cannot-rely-on-prescription-against-this-heir" = true ∧
    supports prescriptionAfter.findings "prescription-defense-no-longer-excluded-by-2026" = true ∧
    remainsOpen prescriptionOpen.findings "cannot-rely-on-prescription-against-this-heir" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
theorem disclosureChecked :
    supports ordinaryDisclosure.findings "estate-possessor-must-disclose-estate-and-whereabouts" = true ∧
    supportsAt ordinaryDisclosure.findings "estate-disclosure-has-been-provided" 50 = true ∧
    supports firstControl.findings "early-third-party-possessor-must-disclose" = true ∧
    refutes laterControl.findings "early-third-party-possessor-must-disclose" = true ∧
    remainsOpen differentThing.findings "early-third-party-possessor-must-disclose" = true := by decide

def package : Package :=
  ⟨"inheritance-recovery", "BGB §§ 2018–2027 – Erbschaftsanspruch, Verwendungsersatz und Auskunft", Examples.cases⟩

end GermanLegalLean.BGB.InheritanceRecovery
