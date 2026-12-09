import GermanLegalLean.Statutes.BGB.IntestateSuccession
import GermanLegalLean.Statutes.BGB.InheritanceAcceptance

namespace GermanLegalLean.BGB.TestamentaryDesignations

open InheritanceAcceptance (Observed)
open IntestateSuccession (Share)
open Std.Internal (Rat mkRat)

private def personalId := "bgb.2064.1.personal-execution-of-will"
private def operationId := "bgb.2065.1.1.third-party-cannot-determine-operation"
private def recipientId := "bgb.2065.2.1.third-party-cannot-determine-recipient"
private def objectId := "bgb.2065.2.1.third-party-cannot-determine-benefit-object"
private def legalHeirsId := "bgb.2066.1.designation-of-statutory-heirs-at-death"
private def legalHeirsLaterId := "bgb.2066.2.hypothetical-statutory-heirs-at-later-event"
private def relativesId := "bgb.2067.1.relatives-under-statutory-ratios"
private def relativesLaterId := "bgb.2067.2.hypothetical-statutory-relative-heirs-at-later-event"
private def childrenId := "bgb.2068.1.descendants-of-child-predeceased-at-execution"
private def replacementId := "bgb.2069.1.descendants-replace-beneficiary-lost-after-execution"
private def otherDescendantsId := "bgb.2070.1.unconceived-third-person-descendants-excluded"
private def classId := "bgb.2071.1.classes-and-service-or-business-relations-at-death"
private def poorId := "bgb.2072.1.local-public-poor-fund-with-distribution-charge"
private def ambiguousId := "bgb.2073.1.equal-shares-after-unresolvable-ambiguous-identification"

private def multipleLegateesRef := "bgb.2151.1.1.limited-choice-among-named-legatees-reference"
private def legacySharesRef := "bgb.2153.1.1.apportionment-of-designated-legacy-reference"
private def alternativeLegacyRef := "bgb.2154.1.2.choice-among-legacy-items-reference"
private def legacyPurposeRef := "bgb.2156.1.purpose-bound-legacy-determination-reference"
private def chargePurposeRef := "bgb.2193.1.1.purpose-bound-recipient-of-charge-reference"
private def partitionRef := "bgb.2048.2.third-party-equitable-determination"
private def chargeRef := "bgb.1940.1.charge"
private def stemRef := "bgb.1924.3.1.substitution-by-stem"
private def conditionRef := "bgb.158.1.1.suspensive"
private def startTermRef := "bgb.163.1.term"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs

private def openFact (label : String) (refs : List String) : Guard := fact label .unknown refs

private def missing (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .disputed then .disputed else .unknown) refs

private def before (earlier later : Option Tick) (label : String) (refs : List String) : Guard :=
  match earlier, later with
  | some a, some b => if a == b then openFact (label ++ ". Reihenfolge bei gleicher Zeitmarke ist offen.") refs
    else .check s!"{label}, t={a} < t={b}" (a < b)
  | _, _ => openFact (label ++ ". Beide Zeitpunkte sind festgestellt.") refs

private def distinctNames (names : List String) (minimum : Nat) : Bool :=
  minimum ≤ names.length && names.all (!·.isEmpty) && names.eraseDups.length == names.length

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, g, time⟩

structure Evaluation where
  caseId : String
  description : String
  asOf : Tick
  applicableText : Evidence := .unknown
  deriving Repr

def Evaluation.guard (c : Evaluation) : Guard :=
  fact "Zeitliche Anwendbarkeit der archivierten BGB-Fassung ist für diesen Fall bestimmt" c.applicableText []

def Evaluation.toCase (c : Evaluation) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨c.caseId, c.description, findings, some c.asOf,
    (findings.flatMap (·.guard.premises)).eraseDups, issues⟩

structure Will where
  review : Evaluation
  id : String
  testator : String
  executed : Observed := {}
  deriving Repr

def Will.guard (w : Will) (refs : List String) : Guard :=
  .all [w.review.guard, .check "Erblasser und Testament sind eindeutig bezeichnet" (!w.id.isEmpty && !w.testator.isEmpty),
    w.executed.byTime "Datierte Errichtungshandlung für das bezeichnete Testament festgestellt" w.review.asOf refs]

namespace Execution

inductive Mode where
  | personal (author : String) (declarationWasPersonallyMade : Evidence)
  | representative (actor : String) (declarationWasMadeInPlaceOfTestator : Evidence)
  | unknown | disputed
  deriving Repr

structure Facts where
  will : Will
  sameDeclaration : Evidence := .unknown
  mode : Mode := .unknown
  deriving Repr

def Facts.guard (f : Facts) : Guard := .all [f.will.guard [personalId],
  fact "Die betrachtete Erklärung gehört zu dieser datierten Errichtungshandlung" f.sameDeclaration [personalId]]

def Facts.personal (f : Facts) : Guard := .all [f.guard, match f.mode with
  | .personal author attributed => .all [.check "Erklärende Person ist der Erblasser" (author == f.will.testator),
      fact "Erblasser hat den rechtsgeschäftlichen Erklärungsakt selbst vorgenommen" attributed [personalId]]
  | .representative _ _ => .bottom
  | .unknown => openFact "Persönliche Vornahme oder Handeln eines Stellvertreters ist geklärt" [personalId]
  | .disputed => fact "Art der Vornahme der Erklärung ist streitig" .disputed [personalId]]

def Facts.substituted (f : Facts) : Guard := .all [f.guard, match f.mode with
  | .representative actor attributed => .all [.check "An Stelle des Erblassers hat eine andere Person erklärt"
      (!actor.isEmpty && actor != f.will.testator),
      fact "Dritter hat den Erklärungsakt als Stellvertreter an Stelle des Erblassers vorgenommen" attributed [personalId]]
  | .personal _ _ => .bottom
  | .unknown => openFact "Stellvertretende Vornahme ist geklärt" [personalId]
  | .disputed => fact "Art der Vornahme der Erklärung ist streitig" .disputed [personalId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2064-will-personally-executed" f.will.id
    "Der Erblasser hat die Testamentserklärung persönlich abgegeben. Die persönliche Errichtung ist belegt."
    [personalId] f.personal f.will.executed.time,
   emit "2064-substitute-declaration-cannot-execute-will" f.will.id
    "Die nachgewiesene Erklärung eines Stellvertreters genügt der persönlichen Errichtung des Testaments nicht."
    [personalId] f.substituted f.will.executed.time]

end Execution

namespace Entrustment

inductive Decision where
  | operation | recipient | benefitObject | distribution | unclear | disputed
  deriving BEq, Repr

inductive BenefitKind where
  | legacy | charge | partitionInstruction | other | unclear | disputed
  deriving BEq, Repr

inductive StatutoryBasis where
  | selectNamedLegatee (nominated : List String)
  | apportionNamedLegacy (object : String) (nominated : List String)
  | pickFromLegacyItems (items : List String)
  | fixPurposeLegacyPerformance (purpose : String)
  | selectPurposeChargeRecipient (purpose : String)
  | makeEquitablePartition
  deriving Repr

def StatutoryBasis.source : StatutoryBasis → String
  | .selectNamedLegatee _ => multipleLegateesRef
  | .apportionNamedLegacy .. => legacySharesRef
  | .pickFromLegacyItems _ => alternativeLegacyRef
  | .fixPurposeLegacyPerformance _ => legacyPurposeRef
  | .selectPurposeChargeRecipient _ => chargePurposeRef
  | .makeEquitablePartition => partitionRef

def StatutoryBasis.limitedTo (b : StatutoryBasis) (decision : Decision) (kind : BenefitKind) : Guard :=
  let refs := [b.source]
  let domain := match b with
    | .selectNamedLegatee _ => (Decision.recipient, BenefitKind.legacy)
    | .apportionNamedLegacy .. | .pickFromLegacyItems _ | .fixPurposeLegacyPerformance _ => (.benefitObject, .legacy)
    | .selectPurposeChargeRecipient _ => (.recipient, .charge)
    | .makeEquitablePartition => (.distribution, .partitionInstruction)
  let assigned := match decision, kind with
    | .disputed, _ | _, .disputed => fact "Betroffener Entscheidungs- oder Zuwendungstyp ist streitig" .disputed refs
    | .unclear, _ | _, .unclear => openFact "Betroffener Entscheidungs- und Zuwendungstyp sind bestimmt" refs
    | decision, kind => .check "Reichweite der benannten gesetzlichen Sonderbefugnis umfasst diese Entscheidung und Zuwendungsart"
        (domain.1 == decision && domain.2 == kind)
  let priorDesignation := match b with
    | .selectNamedLegatee nominees => distinctNames nominees 2
    | .apportionNamedLegacy object nominees => !object.isEmpty && distinctNames nominees 2
    | .pickFromLegacyItems candidates => distinctNames candidates 2
    | .fixPurposeLegacyPerformance intended | .selectPurposeChargeRecipient intended => !intended.isEmpty
    | .makeEquitablePartition => true
  .all [assigned, .check "Die besonderen gesetzlichen Bindungen an vorher bestimmte Personen, Gegenstände oder Zwecke sind erfasst"
      priorDesignation]

structure Authority where
  will : String
  clause : String
  holder : String
  basis : StatutoryBasis
  qualifiesInThisScope : Evidence := .unknown
  deriving Repr

structure Facts where
  will : Will
  clause : String
  thirdParty : String
  decision : Decision := .unclear
  benefitKind : BenefitKind := .unclear
  mandateActuallyConveysChoice : Evidence := .unknown
  authority : Option Authority := none
  otherAuthorityExcluded : Evidence := .unknown
  deriving Repr

def Facts.guard (f : Facts) : Guard := .all [f.will.guard [operationId, recipientId, objectId],
  .check "Bestimmung betrifft einen bezeichneten Testamentsteil und einen vom Erblasser verschiedenen Dritten"
    (!f.clause.isEmpty && !f.thirdParty.isEmpty && f.thirdParty != f.will.testator),
  fact "Der Erblasser hat dem Dritten für diesen Teil eine echte Entscheidung überlassen"
    f.mandateActuallyConveysChoice [operationId, recipientId, objectId]]

def Facts.decides (f : Facts) (d : Decision) (ref : String) : Guard :=
  match f.decision with
  | .unclear => openFact "Art der übertragenen Entscheidung ist bestimmt" [ref]
  | .disputed => fact "Art der übertragenen Entscheidung ist streitig" .disputed [ref]
  | v => .check "Übertragene Entscheidung betrifft genau diese gesetzliche Grenze" (v == d)

def Facts.identifiedAuthority (f : Facts) (a : Authority) : Guard := .all [
  .check "Sonderbefugnis gehört zu diesem Testament, genau dieser Klausel und dem bezeichneten Entscheidungsträger"
    (a.will == f.will.id && a.clause == f.clause && a.holder == f.thirdParty),
  a.basis.limitedTo f.decision f.benefitKind,
  fact "Die eigenständigen Voraussetzungen der benannten Sonderbefugnis sind rechtlich für diesen Umfang geprüft"
    a.qualifiesInThisScope [a.basis.source]]

def Facts.authorized (f : Facts) : Guard := .any [
  f.authority.elim .bottom (f.identifiedAuthority ·),
  if f.otherAuthorityExcluded == .yes then .bottom else
    missing "Weitere rechtlich einschlägige Sonderbefugnisse für diese Drittauswahl sind geklärt"
      f.otherAuthorityExcluded [operationId, recipientId, objectId]]

def Facts.prohibited (f : Facts) (d : Decision) (ref : String) : Guard :=
  .all [f.guard, f.decides d ref, .deny f.authorized]

def Facts.findings (f : Facts) : List (Branch String) :=
  [emit "2065-third-party-cannot-determine-if-clause-operates" f.clause
    "Der Erblasser darf die Entscheidung, ob die Verfügung gelten soll, dem Dritten in diesem Umfang nicht überlassen."
    [operationId] (f.prohibited .operation operationId) f.will.executed.time,
   emit "2065-third-party-cannot-determine-recipient" f.clause
    "Dem Dritten darf in diesem Umfang die Bestimmung der begünstigten Person nicht überlassen werden."
    [recipientId] (f.prohibited .recipient recipientId) f.will.executed.time,
   emit "2065-third-party-cannot-determine-benefit-object" f.clause
    "Dem Dritten darf in diesem Umfang die Bestimmung des Gegenstands der Zuwendung nicht überlassen werden."
    [objectId] (f.prohibited .benefitObject objectId) f.will.executed.time] ++
  f.authority.elim [] (fun a => [emit "2065-statutory-determination-scope-proved" f.clause
    "Für die bezeichnete Entscheidung des Dritten ist eine eingegrenzte gesetzliche Befugnis vorgeprüft. Ihre Ausübung und deren Rechtsfolgen bleiben gesondert zu beurteilen."
    [a.basis.source] (.all [f.guard, f.identifiedAuthority a]) f.will.executed.time])

end Entrustment

structure Gift where
  will : Will
  clause : String
  estate : String
  deathAt : Tick
  deathEstablished : Evidence := .unknown
  clauseIdentified : Evidence := .unknown
  noMoreSpecificDesignation : Evidence := .unknown
  interpretiveDoubt : Evidence := .unknown
  deriving Repr

def Gift.guard (g : Gift) (refs : List String) : Guard := .all [g.will.guard refs,
  .check "Testamentarische Klausel und Nachlass sind bezeichnet" (!g.clause.isEmpty && !g.estate.isEmpty),
  fact s!"Erbfall durch den tatsächlichen Tod von {g.will.testator} bei t={g.deathAt} ist festgestellt" g.deathEstablished refs,
  .check "Tatsächlicher Erbfall liegt bis zur Bewertung" (g.deathAt ≤ g.will.review.asOf),
  before g.will.executed.time (some g.deathAt) "Errichtung ging dem tatsächlichen Erbfall voraus" refs,
  fact "Wortlaut und Rechtsfrage sind genau der ausgewählten testamentarischen Klausel zugeordnet" g.clauseIdentified refs]

def Gift.noCloser (g : Gift) (refs : List String) : Guard :=
  fact "Der Erblasser hat die bezeichnete Personengruppe ohne nähere Bestimmung bedacht" g.noMoreSpecificDesignation refs

def Gift.inDoubt (g : Gift) (refs : List String) : Guard :=
  fact "Für die bezeichnete Klausel bleibt nach Prüfung der konkreten Auslegungsumstände ein Rechtszweifel"
    g.interpretiveDoubt refs

namespace Timing

inductive TriggerKind where
  | suspensiveCondition | initialTerm
  deriving Repr

structure Trigger where
  id : String
  will : String
  clause : String
  kind : TriggerKind
  event : Observed := {}
  legallyAppliesToThisGift : Evidence := .unknown
  coincidentNotLater : Evidence := .unknown
  deriving Repr

inductive ClauseTiming where
  | withoutRelevantDeferral (established : Evidence)
  | trigger (event : Trigger)
  | unknown | disputed
  deriving Repr

inductive Kind where
  | atDeath | hypotheticalAtTrigger
  deriving BEq, Repr

structure Frame where
  kind : Kind
  time : Option Tick
  guard : Guard

private def Trigger.source (e : Trigger) : String := match e.kind with
  | .suspensiveCondition => conditionRef
  | .initialTerm => startTermRef

private def Trigger.seen (e : Trigger) (g : Gift) (refs : List String) : Guard := .all [
  .check "Bedingung oder Anfangstermin gehört zu genau dieser Klausel"
    (!e.id.isEmpty && e.will == g.will.id && e.clause == g.clause),
  fact "Das Ereignis ist als Eintritt der aufschiebenden Bedingung oder des Anfangstermins eingeordnet"
    e.legallyAppliesToThisGift (e.source :: refs),
  match e.event.occurred with
  | .yes => e.event.byTime "Eintritt der Bedingung oder des Anfangstermins ist tatsächlich festgestellt"
      g.will.review.asOf (e.source :: refs)
  | status => missing "Tatsächlicher Eintritt der Bedingung oder des Anfangstermins bleibt zu klären"
      status (e.source :: refs)]

private def Trigger.afterDeath (e : Trigger) (g : Gift) (refs : List String) : Guard :=
  match e.event.time with
  | some t => if g.deathAt == t then .deny (fact "Eintritt und Erbfall haben denselben Zeitpunkt oder jedenfalls keine spätere Reihenfolge"
      e.coincidentNotLater refs) else .check "Eintritt liegt später als der tatsächliche Erbfall" (g.deathAt < t)
  | none => openFact "Zeitliche Lage des Bedingungs- oder Termineintritts gegenüber dem Erbfall ist geklärt" refs

def ClauseTiming.frame (s : ClauseTiming) (g : Gift) (kind : Kind) (refs : List String) : Frame :=
  match kind, s with
  | .atDeath, .withoutRelevantDeferral e => ⟨kind, some g.deathAt,
      fact "Klausel hat keine rechtlich erhebliche spätere Bedingung oder Anfangszeit" e refs⟩
  | .atDeath, .trigger e => ⟨kind, some g.deathAt, .all [e.seen g refs, .deny (e.afterDeath g refs)]⟩
  | .hypotheticalAtTrigger, .trigger e => ⟨kind, e.event.time, .all [e.seen g refs, e.afterDeath g refs]⟩
  | .hypotheticalAtTrigger, .withoutRelevantDeferral e => ⟨kind, none,
      if e == .yes then .bottom else missing "Einschlägiges späteres Vergleichsereignis ist bestimmt" e refs⟩
  | .atDeath, .unknown => ⟨kind, some g.deathAt, openFact "Maßgeblicher Bezugszeitpunkt der Klausel ist geklärt" refs⟩
  | .atDeath, .disputed => ⟨kind, some g.deathAt, fact "Maßgeblicher Bezugszeitpunkt ist streitig" .disputed refs⟩
  | _, .unknown => ⟨kind, none, openFact "Abweichender hypothetischer Bezugszeitpunkt ist geklärt" refs⟩
  | _, .disputed => ⟨kind, none, fact "Abweichender hypothetischer Bezugszeitpunkt ist streitig" .disputed refs⟩

def Frame.description (f : Frame) : String := match f.kind with
  | .atDeath => match f.time with
    | some t => s!"zum tatsächlichen Erbfall bei t={t}"
    | none => "zum noch offenen tatsächlichen Erbfall"
  | .hypotheticalAtTrigger => match f.time with
    | some t => s!"zum späteren gesetzlichen Vergleichszeitpunkt t={t}"
    | none => "zum noch offenen späteren gesetzlichen Vergleichszeitpunkt"

end Timing

structure DedicationShare where
  recipient : String
  relativePart : Rat
  deriving Repr, DecidableEq

private def describeShares (s : List DedicationShare) : String :=
  String.intercalate ", " (s.map (fun x => s!"{x.recipient} mit {x.relativePart}"))

namespace StatutoryDesignation

inductive Wording where
  | statutoryHeirs | relatives | nearestRelatives | unknown | disputed
  deriving Repr

structure ShareLine where
  share : Share
  isRelative : Evidence := .unknown
  deriving Repr

structure Snapshot where
  testator : String
  estate : String
  kind : Timing.Kind
  atTime : Tick
  lines : List ShareLine := []
  legalCalculationCertified : Evidence := .unknown
  complete : Evidence := .unknown
  deriving Repr

def Snapshot.matches (s : Snapshot) (g : Gift) (frame : Timing.Frame) : Bool :=
  s.testator == g.will.testator && s.estate == g.estate && s.kind == frame.kind && some s.atTime == frame.time

def Snapshot.guards (s : Snapshot) (refs : List String) : Guard :=
  let shares := s.lines.map (·.share)
  let amountsValid := shares.all (fun entry => !entry.person.isEmpty && 0 < entry.quota)
  let lines := shares.map (fun entry => (entry.person, entry.stem))
  .all [fact "Gesetzliche Erben und Quoten sind für den ausgewiesenen Bezugszeitpunkt rechtlich geprüft"
      s.legalCalculationCertified refs,
    missingOrConfirmed s.complete,
    if s.complete == .yes && s.legalCalculationCertified == .yes then
      .check "Erbteilsbefund enthält eindeutige positive Stammpositionen mit der Gesamtsumme eins"
        (amountsValid && lines.eraseDups.length == lines.length && IntestateSuccession.shareSum shares == 1)
    else .top]
where
  missingOrConfirmed e := if e == .yes then .top else missing "Vollständiger gesetzlicher Erbenkreis ist erfasst" e refs

def Snapshot.relationshipsKnown (s : Snapshot) (refs : List String) : Guard :=
  let positions := s.lines.map (fun x => (x.share.person, x.isRelative))
  let known := positions.all (fun x => x.2 == .yes || x.2 == .no)
  let contradictory := positions.any (fun (person, value) => value == .disputed ||
    (value == .yes && positions.contains (person, .no)))
  fact "Verwandtschaft mit dem Erblasser und übereinstimmende Einordnung mehrfacher Stammpositionen sind geklärt"
    (if contradictory then .disputed else if known then .yes else .unknown) refs

def Snapshot.relativeShares (s : Snapshot) (relativesOnly : Bool) : List DedicationShare :=
  let selected := s.lines.filterMap (fun x =>
    if !relativesOnly || x.isRelative == .yes then some x.share else none)
  let sum := IntestateSuccession.shareSum selected
  (selected.map (·.person)).eraseDups.map (fun p =>
    ⟨p, IntestateSuccession.shareSum (selected.filter (·.person == p)) / sum⟩)

structure Facts where
  gift : Gift
  designation : Wording := .unknown
  designationLegallyClassified : Evidence := .unknown
  timing : Timing.ClauseTiming := .unknown
  snapshots : List Snapshot := []
  deriving Repr

def Facts.ref (f : Facts) (kind : Timing.Kind) : List String :=
  match f.designation, kind with
  | .statutoryHeirs, .atDeath => [legalHeirsId]
  | .statutoryHeirs, .hypotheticalAtTrigger => [legalHeirsLaterId]
  | .relatives, .atDeath | .nearestRelatives, .atDeath => [relativesId]
  | .relatives, .hypotheticalAtTrigger | .nearestRelatives, .hypotheticalAtTrigger => [relativesId, relativesLaterId, legalHeirsLaterId]
  | _, _ => [legalHeirsId, legalHeirsLaterId, relativesId, relativesLaterId]

def Facts.onlyRelatives (f : Facts) : Bool := match f.designation with
  | .relatives | .nearestRelatives => true
  | _ => false

def Facts.base (f : Facts) (frame : Timing.Frame) : Guard :=
  let refs := f.ref frame.kind
  .all [f.gift.guard refs, f.gift.noCloser refs, frame.guard,
    fact "Ausdruck ist im konkreten Testament als gesetzliche Erben oder Verwandte eingeordnet"
      f.designationLegallyClassified refs,
    match f.designation with
    | .statutoryHeirs => if frame.kind == .atDeath then .top else f.gift.inDoubt refs
    | .relatives | .nearestRelatives => f.gift.inDoubt refs
    | .unknown => openFact "Begriff der bezeichneten Erben oder Verwandten ist geklärt" refs
    | .disputed => fact "Begriff der bezeichneten Erben oder Verwandten ist streitig" .disputed refs]

def Facts.book (f : Facts) (frame : Timing.Frame) : Option Snapshot :=
  match f.snapshots.filter (·.matches f.gift frame) with
  | [s] => some s
  | _ => none

def Facts.bookGuard (f : Facts) (frame : Timing.Frame) : Guard :=
  let refs := f.ref frame.kind
  match f.snapshots.filter (·.matches f.gift frame) with
  | [s] => .all [s.guards refs, if f.onlyRelatives then s.relationshipsKnown refs else .top]
  | [] => openFact "Rechtlich geprüfte gesetzliche Erbfolge für den genau passenden Modus und Bezugszeitpunkt ist vorhanden" refs
  | _ => fact "Mehrere alternative Quotenakten für denselben Modus und Bezugszeitpunkt sind ungeklärt" .disputed refs

def Facts.quotaShares (f : Facts) (kind : Timing.Kind) : Option (List DedicationShare) := do
  let frame := f.timing.frame f.gift kind (f.ref kind)
  if (Guard.all [f.base frame, f.bookGuard frame]).established then
    (f.book frame).map (·.relativeShares f.onlyRelatives)
  else none

def Facts.finding (f : Facts) (kind : Timing.Kind) : Branch String :=
  let refs := f.ref kind
  let frame := f.timing.frame f.gift kind refs
  let description := match f.quotaShares kind with
    | some [] => "Im geprüften gesetzlichen Erbenkreis ist keine Person aus dem bezeichneten Verwandtenkreis enthalten."
    | some shares => s!"Die Klausel bezeichnet {describeShares shares} im Verhältnis innerhalb der ausgewählten Zuwendung."
    | none => "Personenkreis und Quotenverhältnis für diesen Bezugszeitpunkt sind weiter zu prüfen."
  let id := match kind with
    | .atDeath => "2066-2067-statutory-designation-at-death"
    | .hypotheticalAtTrigger => "2066-2067-statutory-designation-at-hypothetical-later-date"
  let comparison := match kind with
    | .atDeath => " Gesetzliche Erbfolge "
    | .hypotheticalAtTrigger => " Hypothetische gesetzliche Erbfolge "
  emit id f.gift.clause (description ++ comparison ++ frame.description ++ ".")
    refs (.all [f.base frame, f.bookGuard frame]) frame.time

def Facts.findings (f : Facts) : List (Branch String) :=
  [f.finding .atDeath, f.finding .hypotheticalAtTrigger]

end StatutoryDesignation

namespace Stems

inductive Designation where
  | childrenWithoutDetails | identifiedDescendant | unknown | disputed
  deriving Repr

inductive LossKind where
  | death | anotherLegallyEstablishedLoss | unknown | disputed
  deriving Repr

structure Loss where
  will : String
  clause : String
  descendant : String
  kind : LossKind := .unknown
  recorded : Observed := {}
  lossInThisCapacityEstablished : Evidence := .unknown
  deriving Repr

structure Successors where
  testator : String
  estate : String
  gift : String
  represented : String
  atTime : Tick
  shares : List Share := []
  legalSubstitutionForSameStem : Evidence := .unknown
  complete : Evidence := .unknown
  deriving Repr

def Successors.checked (s : Successors) (g : Gift) (loss : Loss) (refs : List String) : Guard :=
  let lines := s.shares.map (fun h => (h.person, h.stem))
  .all [.check "Nachrückbefund betrifft dieselbe Zuwendung, denselben Stamm und den tatsächlichen Erbfall"
      (s.testator == g.will.testator && s.estate == g.estate && s.gift == g.clause &&
        s.represented == loss.descendant && s.atTime == g.deathAt),
    fact "Die benannten Abkömmlinge würden in diesem Umfang in der gesetzlichen Erbfolge an die Stelle dieses Vorgängers treten"
      s.legalSubstitutionForSameStem (stemRef :: refs),
    if s.complete == .yes then .top else missing "Geprüfte Liste für den bezeichneten Stamm ist vollständig" s.complete refs,
    if s.complete == .yes && s.legalSubstitutionForSameStem == .yes then
      .check "Die Stammanteile sind positiv, eindeutig und beschreiben den gesamten geprüften Stamm oder eine leere Nachrückliste"
        (s.shares.all (fun h => !h.person.isEmpty && h.person != s.represented && 0 < h.quota) &&
          lines.eraseDups.length == lines.length && (s.shares.isEmpty || IntestateSuccession.shareSum s.shares == 1))
    else .top]

def Successors.distribution (s : Successors) : List DedicationShare :=
  (s.shares.map (·.person)).eraseDups.map (fun p =>
    ⟨p, IntestateSuccession.shareSum (s.shares.filter (·.person == p))⟩)

structure Facts where
  gift : Gift
  designation : Designation := .unknown
  designationEstablished : Evidence := .unknown
  representedIsTestatorsChild : Evidence := .unknown
  representedIsTestatorsDescendant : Evidence := .unknown
  representedWasBeneficiaryOfThisClause : Evidence := .unknown
  leftDescendants : Evidence := .unknown
  loss : Loss
  successors : Successors
  deriving Repr

def Facts.base (f : Facts) (refs : List String) : Guard :=
  let g := f.gift
  let l := f.loss
  .all [g.guard refs, g.inDoubt refs,
    fact "Der genaue Bezeichnungstyp der Klausel ist rechtlich geklärt" f.designationEstablished refs,
    .check "Wegfallereignis gehört zu derselben testamentarischen Zuwendung und zum bezeichneten Vorgänger"
      (!l.descendant.isEmpty && l.will == g.will.id && l.clause == g.clause),
    l.recorded.byTime "Zeit und tatsächlicher Eintritt des Ereignisses sind festgestellt" g.will.review.asOf refs]

def Facts.predeceasedChild (f : Facts) : Guard :=
  let refs := [childrenId, stemRef]
  .all [f.base refs, f.gift.noCloser refs,
    match f.designation with
    | .childrenWithoutDetails => fact "Vorgänger war ein Kind des Erblassers innerhalb der unbestimmten Bezeichnung"
        f.representedIsTestatorsChild refs
    | .identifiedDescendant => .bottom
    | .unknown => openFact "Die Klausel bedenkt die Kinder ohne nähere Bestimmung" refs
    | .disputed => fact "Bezeichnung der Kinder ohne nähere Bestimmung ist streitig" .disputed refs,
    match f.loss.kind with
    | .death => before f.loss.recorded.time f.gift.will.executed.time "Das Kind starb vor Errichtung des Testaments" refs
    | .anotherLegallyEstablishedLoss => .bottom
    | .unknown => openFact "Wegfall war der Tod dieses Kindes" refs
    | .disputed => fact "Tod des Kindes und Art des Wegfalls sind streitig" .disputed refs,
    fact "Das verstorbene Kind hat Abkömmlinge hinterlassen" f.leftDescendants refs,
    f.successors.checked f.gift f.loss refs]

def Facts.lossAfterExecution (f : Facts) : Guard :=
  let refs := [replacementId, stemRef]
  .all [f.base refs,
    match f.designation with
    | .identifiedDescendant | .childrenWithoutDetails => fact "Der vorgesehene und weggefallene Bedachte war ein Abkömmling des Erblassers"
        f.representedIsTestatorsDescendant refs
    | .unknown => openFact "Die Verfügung bedachte diesen Abkömmling" refs
    | .disputed => fact "Die persönliche Bezeichnung des vorgesehenen Abkömmlings ist streitig" .disputed refs,
    fact "Der Vorgänger war als Einzelperson oder Angehöriger der bezeichneten Gruppe in dieser Klausel bedacht"
      f.representedWasBeneficiaryOfThisClause refs,
    fact "Das Ereignis führt gerade hinsichtlich dieser testamentarischen Zuwendung zum rechtlichen Wegfall"
      f.loss.lossInThisCapacityEstablished refs,
    match f.loss.kind with
    | .death | .anotherLegallyEstablishedLoss =>
        before f.gift.will.executed.time f.loss.recorded.time "Der Wegfall erfolgte nach Errichtung des Testaments" refs
    | .unknown => openFact "Rechtliche Einordnung des späteren Wegfalls ist geklärt" refs
    | .disputed => fact "Rechtliche Einordnung des späteren Wegfalls ist streitig" .disputed refs,
    f.successors.checked f.gift f.loss refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let result := match f.successors.distribution with
    | [] => "Im geprüften Stamm ist kein gesetzlich nachrückender Abkömmling festgestellt."
    | shares => s!"Für den Anteil dieses Stamms sind {describeShares shares} als bedacht anzusehen."
  [emit "2068-predeceased-childs-stem-is-designated" f.gift.clause result
    [childrenId, stemRef] f.predeceasedChild (some f.gift.deathAt),
   emit "2069-lost-descendants-stem-is-designated" f.gift.clause result
    [replacementId, stemRef] f.lossAfterExecution f.loss.recorded.time]

end Stems

namespace ThirdPersonDescendants

inductive Conception where
  | occurred (observed : Observed)
  | noneThrough (through : Tick) (complete : Evidence)
  | unknown | disputed
  deriving Repr

structure Facts where
  gift : Gift
  thirdPerson : String
  person : String
  attributedDescendantOfThirdPerson : Evidence := .unknown
  wordingIdentified : Evidence := .unknown
  timing : Timing.ClauseTiming := .unknown
  conception : Conception := .unknown
  deriving Repr

def Facts.ref := [otherDescendantsId]

def Facts.notConceived (f : Facts) (frame : Timing.Frame) : Guard :=
  let refs := Facts.ref
  match frame.time, f.conception with
  | some t, .occurred e => .all [e.byTime "Zeugung der bezeichneten Person ist bis zur Bewertung festgestellt"
        f.gift.will.review.asOf refs,
      match e.time with
      | some conception => .check "Die Zeugung lag nach dem maßgeblichen Stichtag" (t < conception)
      | none => openFact "Zeitpunkt der Zeugung gegenüber dem Stichtag ist festgestellt" refs]
  | some t, .noneThrough through complete => .all [
      if complete == .yes && t ≤ through then .top else missing "Zeugungsgeschichte bis zu diesem Bezugstag ist geklärt" complete refs,
      .check "Auskunft über fehlende Zeugung reicht höchstens bis zum Bewertungszeitpunkt" (through ≤ f.gift.will.review.asOf)]
  | _, .disputed => fact "Zeugung oder ihre zeitliche Einordnung ist streitig" .disputed refs
  | _, _ => openFact "Zeugung der bezeichneten Person bis zum einschlägigen Bezugstag geklärt" refs

def Facts.excluded (f : Facts) (frame : Timing.Frame) : Guard :=
  .all [f.gift.guard Facts.ref, f.gift.noCloser Facts.ref, f.gift.inDoubt Facts.ref, frame.guard,
    .check "Bezeichneter Dritter ist vom Erblasser und geprüften Abkömmling verschieden"
      (!f.thirdPerson.isEmpty && !f.person.isEmpty && f.thirdPerson != f.gift.will.testator && f.thirdPerson != f.person),
    fact "Klausel bezeichnet gerade die Abkömmlinge dieses Dritten" f.wordingIdentified Facts.ref,
    fact "Die Person ist dem bezeichneten Dritten als möglicher Abkömmling für diese Prüfung rechtlich zugeordnet"
      f.attributedDescendantOfThirdPerson Facts.ref,
    f.notConceived frame]

def Facts.finding (f : Facts) (kind : Timing.Kind) : Branch String :=
  let frame := f.timing.frame f.gift kind Facts.ref
  let suffix := match kind with
    | .atDeath => "at-death"
    | .hypotheticalAtTrigger => "at-later-trigger"
  emit s!"2070-unconceived-descendant-excluded-{suffix}" f.person
    s!"Die bezeichnete Person ist bei Anwendung der Zweifelsregel wegen der noch ausstehenden Zeugung von der Zuwendung ausgeschlossen. Bezugsmaßstab ist der gesetzliche Stichtag {frame.description}."
    Facts.ref (f.excluded frame) frame.time

def Facts.findings (f : Facts) : List (Branch String) :=
  [f.finding .atDeath, f.finding .hypotheticalAtTrigger]

end ThirdPersonDescendants

namespace Classes

inductive Relationship where
  | designatedClass | serviceWithTestator | businessWithTestator | unclear | disputed
  deriving BEq, Repr

structure Candidate where
  person : String
  will : String
  clause : String
  group : String
  relationship : Relationship
  withPerson : Option String := none
  asOfMembership : Option Tick := none
  belonged : Evidence := .unknown
  deriving Repr

structure Facts where
  gift : Gift
  group : String
  relationship : Relationship := .unclear
  wordingIdentified : Evidence := .unknown
  candidate : Candidate
  deriving Repr

def Facts.classified (f : Facts) : Guard :=
  let refs := [classId]
  let c := f.candidate
  .all [f.gift.guard refs, f.gift.noCloser refs, f.gift.inDoubt refs,
    .check "Person und in der Verfügung bezeichnete Gruppe sind konkret erfasst" (!f.group.isEmpty && !c.person.isEmpty),
    fact "Klausel bezeichnet gerade diese Gruppe oder dieses Dienst- oder Geschäftsverhältnis" f.wordingIdentified refs,
    match f.relationship with
    | .designatedClass | .serviceWithTestator | .businessWithTestator => .top
    | .unclear => openFact "Personenklasse oder Art des Verhältnisses zum Erblasser ist geklärt" refs
    | .disputed => fact "Personenklasse oder Art des Verhältnisses zum Erblasser ist streitig" .disputed refs]

def Facts.membershipAtDeath (f : Facts) : Guard :=
  let refs := [classId]
  let c := f.candidate
  let sameCounterparty := match f.relationship with
    | .serviceWithTestator | .businessWithTestator => c.withPerson == some f.gift.will.testator
    | _ => true
  if c.asOfMembership == some f.gift.deathAt && c.will == f.gift.will.id && c.clause == f.gift.clause &&
      c.group == f.group && c.relationship == f.relationship && sameCounterparty then
    fact "Die genannte Person gehörte genau beim Erbfall zur Klasse oder zu dem Verhältnis mit dem Erblasser" c.belonged refs
  else missing "Zugehörigkeitsbefund muss genau die bezeichnete Klasse oder das Verhältnis zum Erblasser beim Tod betreffen"
    c.belonged refs

def Facts.finding (f : Facts) : Branch String := emit "2071-person-belongs-to-designated-class-or-relation-at-death"
  f.candidate.person "Die genannte Person ist wegen ihrer Zugehörigkeit gerade beim Erbfall als bedacht anzusehen."
  [classId] (.all [f.classified, f.membershipAtDeath]) (some f.gift.deathAt)

end Classes

namespace PoorRelief

structure Residence where
  testator : String
  atAssessment : Tick
  lastDomicile : String
  municipality : String
  wasLastDomicileOfTestator : Evidence := .unknown
  municipalityOfThatDomicile : Evidence := .unknown
  deriving Repr

structure PublicFund where
  id : String
  municipality : String
  officiallyResponsiblePublicPoorFund : Evidence := .unknown
  deriving Repr

structure Facts where
  gift : Gift
  wordingMeansThePoor : Evidence := .unknown
  residence : Option Residence := none
  fund : Option PublicFund := none
  deriving Repr

def Facts.localFund (f : Facts) : Guard :=
  let refs := [poorId]
  .all [f.gift.guard refs, f.gift.noCloser refs, f.gift.inDoubt refs,
    fact "Die Klausel bezeichnet die Armen als Gruppe" f.wordingMeansThePoor refs,
    match f.residence, f.fund with
    | some r, some fund => .all [
        .check "Wohnsitzakte ist dem Erblasser und seinem tatsächlichen Erbfall zugeordnet"
          (r.testator == f.gift.will.testator && r.atAssessment == f.gift.deathAt),
        .check "Letzter Wohnsitz, Gemeinde und öffentliche Einrichtung sind benannt"
          (!r.lastDomicile.isEmpty && !r.municipality.isEmpty && !fund.id.isEmpty && r.municipality == fund.municipality),
        fact "Die Fallakte weist diesen Wohnsitz des Erblassers als seinen letzten aus" r.wasLastDomicileOfTestator refs,
        fact "Der letzte Wohnsitz lag im Bezirk der bezeichneten Gemeinde" r.municipalityOfThatDomicile refs,
        fact "Die geprüfte Einrichtung ist die öffentliche Armenkasse der bezeichneten Gemeinde"
          fund.officiallyResponsiblePublicPoorFund refs]
    | _, _ => openFact "Letzter Wohnsitz, dafür maßgebliche Gemeinde und zuständige öffentliche Armenkasse sind geklärt" refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let fund := (f.fund.map (·.id)).getD f.gift.clause
  [emit "2072-local-public-poor-fund-designated" fund
    "Die öffentliche Armenkasse der Gemeinde des letzten Wohnsitzes ist als bedacht anzusehen."
    [poorId] f.localFund (some f.gift.deathAt),
   emit "2072-distribute-gift-to-poor-as-charge" fund
    "Die Zuwendung ist mit der Auflage verbunden, sie unter Arme zu verteilen. Die Auflage begründet für sich kein Leistungsrecht einer einzelnen Person."
    [poorId, chargeRef] f.localFund (some f.gift.deathAt)]

end PoorRelief

namespace AmbiguousDesignation

inductive Resolution where
  | identified (person : String) (verified : Evidence)
  | cannotIdentifyAfterInterpretation (verified : Evidence)
  | inquiryOpen | disputed
  deriving Repr

structure Candidate where
  person : String
  fitsDescription : Evidence := .unknown
  deriving Repr

structure Facts where
  gift : Gift
  wording : String
  ambiguityBelongsToClause : Evidence := .unknown
  resolution : Resolution := .inquiryOpen
  candidates : List Candidate := []
  candidatesComplete : Evidence := .unknown
  deriving Repr

def Facts.notIdentifiable (f : Facts) : Guard :=
  let refs := [ambiguousId]
  match f.resolution with
  | .identified person .yes => if person.isEmpty then
      openFact "Ein durch Auslegung identifizierter Bedachter muss konkret bezeichnet sein" refs
    else fact "Durch Auslegung wurde der tatsächlich gewollte Bedachte ermittelt" .no refs
  | .identified _ e => missing "Die allein versuchte Identifizierung klärt das Ergebnis der Auslegung noch nicht" e refs
  | .cannotIdentifyAfterInterpretation e =>
      fact "Trotz durchgeführter Einzelprüfung lässt sich der vom Erblasser gemeinte Bedachte nicht ermitteln" e refs
  | .inquiryOpen => openFact "Ergebnis der Auslegung zur individuellen Identität der Person ist noch offen" refs
  | .disputed => fact "Auslegungsergebnisse zur individuellen Identität sind umstritten" .disputed refs

def Facts.matching (f : Facts) : List Candidate := f.candidates.filter (·.fitsDescription == .yes)

def Facts.guard (f : Facts) : Guard :=
  let refs := [ambiguousId]
  let statuses := f.candidates.map (·.fitsDescription)
  .all [f.gift.guard refs, .check "Mehrdeutige Bezeichnung ist im Wortlaut erfasst" !f.wording.isEmpty,
    fact "Genau diese Bezeichnung ist der testamentarischen Zuwendung zugeordnet" f.ambiguityBelongsToClause refs,
    f.notIdentifiable,
    if f.candidatesComplete == .yes then .top else
      missing "Vollständiger Kreis der Personen, auf die die Bezeichnung passen kann, ist geprüft" f.candidatesComplete refs,
    if f.candidatesComplete == .yes then
      .check "Erfasste Personen haben eindeutige Kennungen" (distinctNames (f.candidates.map (·.person)) 0)
    else .top,
    fact "Für alle erfassten Personen ist geprüft, ob die Bezeichnung auf sie passt"
      (if statuses.contains .disputed then .disputed else if statuses.contains .unknown then .unknown else .yes) refs,
    if f.candidatesComplete == .yes && !(statuses.contains .unknown) && !(statuses.contains .disputed) then
      .check "Die Bezeichnung passt auf mindestens zwei unterschiedliche Personen" (2 ≤ f.matching.length)
    else .top]

def Facts.equalShares (f : Facts) : Option (List DedicationShare) :=
  if f.guard.established then
    let matching := f.matching
    some (matching.map (fun c => ⟨c.person, mkRat 1 matching.length⟩))
  else none

def Facts.finding (f : Facts) : Branch String := emit "2073-ambiguous-designation-yields-equal-shares" f.gift.clause
  (match f.equalShares with
    | some s => s!"Die nach vollständiger Prüfung passenden Personen sind mit {describeShares s} zu gleichen Teilen bedacht."
    | none => "Die Gleichteilung für eine unaufklärbare mehrdeutige Bezeichnung bleibt an die geprüfte Kandidatenmenge und den Auslegungsbefund gebunden.")
  [ambiguousId] f.guard (some f.gift.deathAt)

end AmbiguousDesignation

namespace Examples

private def review (id description : String) : Evaluation := ⟨id, description, 125, .yes⟩

private def will (id description : String) : Will := ⟨review id description, "Testament X", "Erblasser Karl", .at 20⟩

private def gift (id description : String) : Gift := ⟨will id description, "Klausel K", "Nachlass Karl", 60,
  .yes, .yes, .yes, .yes⟩

private def personal := Execution.Facts.mk
  (will "T2064-personally-declared-in-presence-of-notary" "Karl gibt die Testamentserklärung persönlich vor der Notarin ab.")
  .yes (.personal "Erblasser Karl" .yes)

private def representative := Execution.Facts.mk
  (will "T2064-agent-declares-in-place-of-testator" "Nora gibt eine Testamentserklärung an Stelle Karls als Stellvertreterin ab.")
  .yes (.representative "Nora" .yes)

private def declarationOpen := Execution.Facts.mk
  (will "T2064-unresolved-authorship-remains-open" "Die Errichtungshandlung ist datiert. Wer die Erklärung abgegeben hat, bleibt offen.")
  .yes .unknown

private def entrust (id description : String) (decision : Entrustment.Decision) (kind : Entrustment.BenefitKind := .legacy) :
    Entrustment.Facts := ⟨will id description, "Klausel K", "Nora", decision, kind, .yes, none, .yes⟩

private def thirdValidity := entrust "T2065-third-party-decides-if-gift-applies"
  "Nora soll frei bestimmen, ob die Verfügung überhaupt gelten soll. Eine Sonderbefugnis ist ausdrücklich ausgeschlossen." .operation
private def thirdRecipient := entrust "T2065-unrestricted-choice-of-recipient"
  "Das Vermächtnis überlässt Nora die freie Bestimmung einer beliebigen begünstigten Person. Der Erblasser grenzt keinen Personenkreis ein." .recipient
private def thirdObject := entrust "T2065-unrestricted-choice-of-benefit-object"
  "Nora soll den Gegenstand der Zuwendung ohne geprüfte gesetzliche Bindung frei festlegen." .benefitObject
private def factFindingOnly : Entrustment.Facts := { thirdValidity with
  will := will "T2065-confirming-an-objective-fact-is-not-deciding-operation"
    "Nora bestätigt nur das Vorliegen der von Karl selbst bestimmten äußeren Bedingung. Die Fallakte verneint eine übertragene Entscheidung."
  mandateActuallyConveysChoice := .no }
private def unexaminedAuthority : Entrustment.Facts := { thirdRecipient with
  will := will "T2065-possible-statutory-authority-still-unreviewed"
    "Die Entscheidungsübertragung steht fest. Eine rechtlich einschlägige Sonderbefugnis ist noch nicht geprüft."
  otherAuthorityExcluded := .unknown }

private def scopedChoice (id description : String) (decision : Entrustment.Decision) (source : Entrustment.StatutoryBasis)
    (kind : Entrustment.BenefitKind := .legacy) : Entrustment.Facts :=
  let main := entrust id description decision kind
  { main with authority := some ⟨main.will.id, main.clause, main.thirdParty, source, .yes⟩ }

private def selectNamed := scopedChoice "T2065-2151-selection-among-identified-legatees"
  "Nora darf nach rechtlich geprüfter Ermächtigung zwischen den bereits benannten Vermächtnisnehmern A und B auswählen."
  .recipient (.selectNamedLegatee ["A", "B"])
private def apportionNamed := scopedChoice "T2065-2153-apportionment-of-a-defined-legacy"
  "Nora darf die Anteile der benannten Personen A und B am gerade bezeichneten Vermächtnis bestimmen."
  .benefitObject (.apportionNamedLegacy "Vermachter Gegenstand G" ["A", "B"])
private def pickItem := scopedChoice "T2065-2154-choice-among-enumerated-objects"
  "Das Vermächtnis legt beide möglichen Einzelgegenstände fest. Nora darf ihre Auswahl innerhalb dieser Alternative treffen."
  .benefitObject (.pickFromLegacyItems ["Gemälde A", "Gemälde B"])
private def legacyPurpose := scopedChoice "T2065-2156-performance-constrained-by-testators-purpose"
  "Karl bestimmt den Fortbildungszweck des Vermächtnisses. Nora darf die Leistung nach billigem Ermessen im geprüften Zweckrahmen festlegen."
  .benefitObject (.fixPurposeLegacyPerformance "Finanzierung beruflicher Fortbildung")
private def selectCharge := scopedChoice "T2065-2193-selection-within-testators-charge-purpose"
  "Die Förderung mittelloser Musikschüler ist als Zweck der Auflage festgelegt. Nora darf die Person auswählen, die die Leistung erhält."
  .recipient (.selectPurposeChargeRecipient "Förderung mittelloser Musikschüler") .charge
private def partitionMeaning := scopedChoice "T2065-2048-equitable-execution-of-partition"
  "Nora erhält nur die rechtlich geprüfte Aufgabe, die Auseinandersetzung nach billigem Ermessen zu bestimmen."
  .distribution .makeEquitablePartition .partitionInstruction
private def purposeCannotChangeValidity := scopedChoice "T2065-purpose-legacy-does-not-authorize-general-operation"
  "Nora soll frei entscheiden, ob die gesamte Verfügung gelten soll. Als einzige vermeintliche Ermächtigung wird die Beschränkung auf den Fortbildungszweck des Vermächtnisses genannt."
  .operation (.fixPurposeLegacyPerformance "Fortbildung")
private def authorizationOtherClause : Entrustment.Facts := { selectNamed with
  will := will "T2065-authority-from-other-clause-cannot-transfer"
    "Ein Sonderrecht zur Auswahl wurde für Klausel L erteilt. Geprüft wird die davon verschiedene Klausel K."
  authority := selectNamed.authority.map ({ · with clause := "Klausel L" }) }

private def row (person : String) (stem : List String) (n d : Nat) (relative : Evidence := .yes) : StatutoryDesignation.ShareLine :=
  ⟨⟨person, stem, mkRat n d⟩, relative⟩
private def deathShares : List StatutoryDesignation.ShareLine :=
  [row "Ehepartnerin Eva" ["Eva"] 1 2 .no, row "Bela" ["Bela"] 1 4,
   row "Cora" ["Weggefallenes Kind", "Cora"] 1 8, row "Doro" ["Weggefallenes Kind", "Doro"] 1 8]
private def lateShares : List StatutoryDesignation.ShareLine := [row "Cora" ["Kind", "Cora"] 1 2, row "Doro" ["Kind", "Doro"] 1 2]
private def actual (rows : List StatutoryDesignation.ShareLine := deathShares) : StatutoryDesignation.Snapshot :=
  ⟨"Erblasser Karl", "Nachlass Karl", .atDeath, 60, rows, .yes, .yes⟩
private def hypothetical : StatutoryDesignation.Snapshot := ⟨"Erblasser Karl", "Nachlass Karl",
  .hypotheticalAtTrigger, 105, lateShares, .yes, .yes⟩

private def trigger (kind : Timing.TriggerKind) (time : Tick := 105) : Timing.ClauseTiming :=
  .trigger ⟨"Ereignis F", "Testament X", "Klausel K", kind, .at time, .yes, .unknown⟩

private def statutory (id description : String) (timing : Timing.ClauseTiming := .withoutRelevantDeferral .yes)
    (designation : StatutoryDesignation.Wording := .statutoryHeirs)
    (books : List StatutoryDesignation.Snapshot := [actual]) : StatutoryDesignation.Facts :=
  ⟨gift id description, designation, .yes, timing, books⟩

private def actualDefault := statutory "T2066-refer-to-statutory-shares-at-death"
  "Bei Karls Tod enthält der geprüfte gesetzliche Erbkreis seine Ehepartnerin Eva, einen eigenen Kindesstamm und einen mit zwei Enkeln besetzten Stamm. Die Klausel benennt die gesetzlichen Erben."
private def conditionAfter := statutory "T2066-suspensive-condition-calls-for-hypothetical-later-succession"
  "Karl starb bei t=60. Die aufschiebende Bedingung tritt bei t=105 ein. Die anhand der späteren Familienlage geprüfte hypothetische Erbfolge unterscheidet sich vom tatsächlichen Erbfall."
  (trigger .suspensiveCondition) .statutoryHeirs [actual, hypothetical]
private def conditionEarlier := statutory "T2066-condition-fulfilled-before-death-retains-death-reference"
  "Die aufschiebende Bedingung war bereits bei t=55 eingetreten. Karl starb bei t=60."
  (trigger .suspensiveCondition 55) .statutoryHeirs [actual, hypothetical]
private def termAfter := statutory "T2066-initial-term-calls-for-hypothetical-later-succession"
  "Der Anfangstermin bei t=105 liegt nach Karls Tod bei t=60. Die Fallakte enthält die vollständige hypothetische Erbfolge bei t=105."
  (trigger .initialTerm) .statutoryHeirs [actual, hypothetical]
private def noMatchingHypothesis := statutory "T2066-snapshot-at-later-date-with-wrong-modality-is-unusable"
  "Für t=105 ist eine als tatsächlicher Erbfall ausgewiesene Quotenakte eingetragen. Sie belegt keine hypothetische Erbfolge zu diesem Vergleichszeitpunkt."
  (trigger .initialTerm) .statutoryHeirs [actual, { hypothetical with kind := .atDeath }]
private def missingTrigger := statutory "T2066-no-tacit-default-while-trigger-is-unknown"
  "Es handelt sich um eine aufschiebende Bedingung. Der Eintritt und damit der Vergleichszeitpunkt sind ungeklärt."
  (.trigger ⟨"Ereignis F", "Testament X", "Klausel K", .suspensiveCondition, {}, .yes, .unknown⟩)
private def coincident := statutory "T2066-same-recorded-time-with-unresolved-order"
  "Erbfall und Eintritt tragen beide die Zeitmarke t=60. Die relative Reihenfolge innerhalb der Zeitmarke ist ungeklärt."
  (trigger .initialTerm 60)
private def doubtResolved : StatutoryDesignation.Facts := { conditionAfter with
  gift := { gift "T2066-later-default-requires-remaining-interpretive-doubt"
    "Bedingung und vollständige Vergleichsakte stehen fest. Der einschlägige Auslegungszweifel ist positiv ausgeschlossen." with interpretiveDoubt := .no } }
private def twoLaterBooks := statutory "T2066-two-befunds-for-same-comparison-remain-disputed"
  "Zwei abweichende hypothetische Quotenakten für t=105 sind vorhanden. Ihre Konkurrenz ist ungeklärt."
  (trigger .initialTerm) .statutoryHeirs [actual, hypothetical, { hypothetical with lines := [row "Cora" ["Kl" ] 1 1] }]
private def relatives := statutory "T2067-relatives-weighted-without-spousal-position"
  "Karl bedenkt seine Verwandten. Im hypothetischen gesetzlichen Kreis bei Tod steht auch eine Ehepartnerin, die nicht mit ihm verwandt ist."
  (.withoutRelevantDeferral .yes) .relatives [actual]
private def laterRelatives := statutory "T2067-nearest-relatives-determined-at-later-term"
  "Die unbestimmt bezeichneten nächsten Verwandten werden im Zweifel nach der gesetzlichen Erbfolge zum Anfangstermin bei t=105 bestimmt."
  (trigger .initialTerm) .nearestRelatives [actual, hypothetical]
private def spouseAlone := statutory "T2067-no-designated-relatives-when-only-spouse-is-statutory-heir"
  "Die vollständige gesetzliche Vergleichsakte enthält nur die mit Karl nicht verwandte Ehepartnerin. Die Klausel nennt seine Verwandten."
  (.withoutRelevantDeferral .yes) .relatives [actual [row "Eva" ["Eva"] 1 1 .no]]
private def relationshipOpen := statutory "T2067-ambiguous-legal-kinship-keeps-proportions-open"
  "Die Erbfolge ist festgestellt. Die rechtliche Zugehörigkeit eines Beteiligten zum bezeichneten Verwandtenkreis ist für die Klausel ungeklärt."
  (.withoutRelevantDeferral .yes) .relatives [actual (deathShares.map fun r =>
    if r.share.person == "Bela" then { r with isRelative := .unknown } else r)]

private def successors : Stems.Successors := ⟨"Erblasser Karl", "Nachlass Karl", "Klausel K", "Kind Oscar", 60,
  [⟨"Enkel Kim", ["Oscar", "Kim"], mkRat 1 2⟩, ⟨"Enkelin Jana", ["Oscar", "Jana"], mkRat 1 2⟩], .yes, .yes⟩
private def preChild : Stems.Facts := {
  gift := gift "T2068-child-died-before-will-leaving-descendants"
    "Oscar starb vor Errichtung des Testaments und hinterließ zwei Kinder. Karl bedachte seine Kinder ohne nähere Bestimmung."
  designation := .childrenWithoutDetails, designationEstablished := .yes,
  representedIsTestatorsChild := .yes, representedIsTestatorsDescendant := .yes,
  leftDescendants := .yes,
  loss := ⟨"Testament X", "Klausel K", "Kind Oscar", .death, .at 14, .unknown⟩, successors }
private def descendantLoss : Stems.Facts := { preChild with
  gift := gift "T2069-designated-descendant-renounced-after-fall"
    "Karl nennt seinen Sohn Oscar als Bedachten. Dessen bei t=75 wirksame Ausschlagung lässt im geprüften Fall seinen Stamm eintreten."
  designation := .identifiedDescendant, representedWasBeneficiaryOfThisClause := .yes,
  loss := { preChild.loss with kind := .anotherLegallyEstablishedLoss, recorded := .at 75, lossInThisCapacityEstablished := .yes } }
private def groupLoss : Stems.Facts := { descendantLoss with
  gift := gift "T2069-lost-descendant-was-designated-as-group-member"
    "Oscar war über die Gruppenzuwendung an die Kinder bedacht. Sein rechtlicher Wegfall erfolgt erst nach Errichtung."
  designation := .childrenWithoutDetails }
private def noLoss : Stems.Facts := { descendantLoss with
  gift := gift "T2069-later-death-alone-may-not-remove-acquired-benefit"
    "Oscar starb nach Karls Erbfall. Die Fallprüfung schließt einen Wegfall als Bedachter dieser bereits erworbenen Zuwendung aus."
  loss := { descendantLoss.loss with kind := .death, lossInThisCapacityEstablished := .no } }
private def earlierIndividual : Stems.Facts := { descendantLoss with
  gift := gift "T2069-named-person-died-before-execution"
    "Oscar ist individuell bezeichnet und starb vor Errichtung. Die spätere Wegfallregel greift für diesen Zeitablauf nicht."
  loss := { preChild.loss with lossInThisCapacityEstablished := .yes } }
private def unknownStem : Stems.Facts := { preChild with
  gift := gift "T2068-legal-substitution-of-claimed-descendants-undetermined"
    "Der vorverstorbene Oscar hinterließ Kinder. Ob sie in die ausgewiesene Stammposition eintreten, ist rechtlich ungeklärt."
  successors := { successors with legalSubstitutionForSameStem := .unknown } }

private def conceived (id description : String) (event : ThirdPersonDescendants.Conception)
    (timing : Timing.ClauseTiming := .withoutRelevantDeferral .yes) : ThirdPersonDescendants.Facts :=
  ⟨gift id description, "Freundin Luzia", "Adele", .yes, .yes, timing, event⟩
private def afterDeathConceived := conceived "T2070-conceived-only-after-death-is-excluded"
  "Karl bedenkt ohne nähere Bestimmung die Abkömmlinge seiner Freundin Luzia. Adele wurde erst bei t=75 nach Karls Tod bei t=60 gezeugt."
  (.occurred (.at 75))
private def conceivedBeforeDeath := conceived "T2070-conceived-at-death-negative-ground-does-not-apply"
  "Adeles Zeugung fand bereits bei t=55 statt. Der §-2070-Ausschluss wegen noch ausstehender Zeugung greift für sie nicht."
  (.occurred (.at 55))
private def laterAlreadyConceived := conceived "T2070-conceived-before-later-term-even-though-after-death"
  "Adele wurde nach Karls Tod gezeugt. Der gesetzlich maßgebliche Anfangstermin t=105 liegt nach der Zeugung bei t=75."
  (.occurred (.at 75)) (trigger .initialTerm)
private def conceivedAfterCondition := conceived "T2070-not-conceived-when-later-condition-occurs"
  "Die aufschiebende Bedingung tritt bei t=105 ein. Adele wurde erst bei t=108 gezeugt."
  (.occurred (.at 108)) (trigger .suspensiveCondition)
private def conceptionOpen := conceived "T2070-unproven-conception-chronology-stays-open"
  "Das maßgebliche Verhältnis von Adeles Zeugung zum Erbfall steht nicht fest."
  .unknown

private def member (id description : String) (rel : Classes.Relationship) (target : Option String) (atTime : Tick)
    (e : Evidence) : Classes.Facts := ⟨gift id description, "Bezeichnete Gruppe G", rel, .yes,
  ⟨"Julia", "Testament X", "Klausel K", "Bezeichnete Gruppe G", rel, target, some atTime, e⟩⟩
private def classOnDate := member "T2071-class-membership-at-exact-time-of-death"
  "Julia gehörte beim Erbfall der im Testament bezeichneten Personengruppe an." .designatedClass none 60 .yes
private def classExcluded := member "T2071-proven-absence-from-group-at-death"
  "Die vollständige Prüfung schließt Julias Zugehörigkeit zum Zeitpunkt des Erbfalls ausdrücklich aus." .designatedClass none 60 .no
private def formerMember := member "T2071-membership-before-death-alone-does-not-decide"
  "Julia war bei t=58 Mitglied der Gruppe. Für den Erbfall bei t=60 fehlt der Nachweis." .designatedClass none 58 .yes
private def employee := member "T2071-service-relation-right-at-death"
  "Karl bedenkt die für ihn im maßgeblichen Dienstverhältnis tätigen Personen. Julia gehörte diesem Kreis bei Tod an."
  .serviceWithTestator (some "Erblasser Karl") 60 .yes
private def employeeElsewhere := member "T2071-valid-service-proof-for-wrong-employer-stays-open"
  "Julias Dienstverhältnis zu einer anderen Person ist bei t=60 belegt. Ein Dienstverhältnis zu Karl bleibt ungeklärt."
  .serviceWithTestator (some "Andere Person") 60 .yes
private def business := member "T2071-business-relation-right-at-death"
  "Julia stand beim Erbfall im ausdrücklich bezeichneten Geschäftsverhältnis zu Karl."
  .businessWithTestator (some "Erblasser Karl") 60 .yes

private def residence : PoorRelief.Residence := ⟨"Erblasser Karl", 60, "Wohnung W", "Gemeinde G", .yes, .yes⟩
private def fund : PoorRelief.PublicFund := ⟨"Armenkasse G", "Gemeinde G", .yes⟩
private def localPoor : PoorRelief.Facts := ⟨(gift "T2072-poor-fund-of-last-domicile-and-distribution-charge"
  "Karl bedenkt die Armen ohne nähere Bestimmung. Sein letzter Wohnsitz lag in G und dort ist die öffentliche Armenkasse rechtlich bestimmt."),
  .yes, some residence, some fund⟩
private def noDomicile : PoorRelief.Facts := { localPoor with
  gift := gift "T2072-unknown-domicile-keeps-municipal-fund-open"
    "Karls letzter Wohnsitz ist ungeklärt. Die Akte nennt nur eine nachgewiesene öffentliche Armenkasse."
  residence := none }
private def wrongFund : PoorRelief.Facts := { localPoor with
  gift := gift "T2072-public-fund-of-different-municipality-is-not-designated"
    "Die vorgelegte Stelle ist die öffentliche Armenkasse einer anderen Gemeinde als derjenigen des letzten Wohnsitzes."
  fund := some { fund with municipality := "Andere Gemeinde" } }

private def ambiguous (id description : String) (resolution : AmbiguousDesignation.Resolution)
    (complete : Evidence := .yes) : AmbiguousDesignation.Facts :=
  ⟨gift id description, "Cousine Lina", .yes, resolution,
    [⟨"Lina A", .yes⟩, ⟨"Lina B", .yes⟩, ⟨"Mona", .no⟩], complete⟩
private def unresolvedName := ambiguous "T2073-two-verified-matches-after-unresolvable-interpretation"
  "Zwei Cousinen passen auf die Bezeichnung. Die individuelle Bestimmung ist nach abgeschlossener Auslegung nicht möglich."
  (.cannotIdentifyAfterInterpretation .yes)
private def nameResolved := ambiguous "T2073-two-matches-but-actual-intended-beneficiary-established"
  "Zwei Cousinen passen sprachlich auf die Bezeichnung. Die Auslegung hat die tatsächlich gemeinte Person ermittelt."
  (.identified "Lina A" .yes)
private def nameStillUnderReview := ambiguous "T2073-unfinished-interpretation-leaves-equal-division-open"
  "Zwei Cousinen passen sprachlich. Die Ermittlung des wirklichen Bedachten läuft noch." .inquiryOpen
private def incompleteNames := ambiguous "T2073-incomplete-candidate-record-leaves-share-denominator-open"
  "Die individuelle Auslegung blieb ergebnislos. Weitere passende Personen sind noch nicht ausgeschlossen."
  (.cannotIdentifyAfterInterpretation .yes) .unknown
private def failedCandidate := ambiguous "T2073-negative-identification-of-one-person-does-not-prove-failure"
  "Die zunächst vermutete Zuordnung zu Lina A ist ausdrücklich nicht bestätigt. Die allgemeine Unaufklärbarkeit ist noch nicht belegt."
  (.identified "Lina A" .no)
private def onlyOneMatch : AmbiguousDesignation.Facts := { unresolvedName with
  gift := gift "T2073-complete-candidate-list-with-only-one-match"
    "Nach abgeschlossener Personenprüfung passt die Bezeichnung nur auf eine Person."
  candidates := [⟨"Lina A", .yes⟩, ⟨"Lina B", .no⟩] }

private def unfoldingIssues := [
  "Bezeichnung, Auslegungszweifel und unbedingte oder bedingte Einordnung sind fallbezogene rechtliche Eingaben.",
  "Die Feststellungen betreffen die Zuordnung der Klausel. Form, Testierfähigkeit und tatsächlicher Erwerb haben eigene Voraussetzungen."]

def cases : List PackageCase :=
  [personal, representative, declarationOpen].map (fun f => f.will.review.toCase f.findings
    ["Persönliche Erklärung beurteilt. Form und Testierfähigkeit sind gesonderte Rechtsfragen."]) ++
  [thirdValidity, thirdRecipient, thirdObject, factFindingOnly, unexaminedAuthority, selectNamed, apportionNamed, pickItem,
    legacyPurpose, selectCharge, partitionMeaning, purposeCannotChangeValidity, authorizationOtherClause].map
      (fun f => f.will.review.toCase f.findings
        ["Gesetzliche Sonderbefugnisse sind für genau diese Klausel vorgeprüft. Erklärung, sonstige Ausübung und ausführende Rechtsfolgen sind eigenständig."]) ++
  [actualDefault, conditionAfter, conditionEarlier, termAfter, noMatchingHypothesis, missingTrigger, coincident,
    doubtResolved, twoLaterBooks, relatives, laterRelatives, spouseAlone, relationshipOpen].map
      (fun f => f.gift.will.review.toCase f.findings unfoldingIssues) ++
  [preChild, descendantLoss, groupLoss, noLoss, earlierIndividual, unknownStem].map
    (fun f => f.gift.will.review.toCase f.findings unfoldingIssues) ++
  [afterDeathConceived, conceivedBeforeDeath, laterAlreadyConceived, conceivedAfterCondition, conceptionOpen].map
    (fun f => f.gift.will.review.toCase f.findings unfoldingIssues) ++
  [classOnDate, classExcluded, formerMember, employee, employeeElsewhere, business].map
    (fun f => f.gift.will.review.toCase [f.finding] unfoldingIssues) ++
  [localPoor, noDomicile, wrongFund].map (fun f => f.gift.will.review.toCase f.findings unfoldingIssues) ++
  [unresolvedName, nameResolved, nameStillUnderReview, incompleteNames, failedCandidate, onlyOneMatch].map
    (fun f => f.gift.will.review.toCase [f.finding] unfoldingIssues)

end Examples

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established)

private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && b.guard.established false)

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  rules.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

open Examples in
theorem personalExecutionChecked : personal.personal.established = true ∧
    representative.personal.established false = true ∧ representative.substituted.established = true ∧
    openBy declarationOpen.findings "2064-will-personally-executed" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem decisionScopeAndStatutoryAuthorityChecked :
    supports thirdValidity.findings "2065-third-party-cannot-determine-if-clause-operates" = true ∧
    refutes factFindingOnly.findings "2065-third-party-cannot-determine-if-clause-operates" = true ∧
    supports thirdRecipient.findings "2065-third-party-cannot-determine-recipient" = true ∧
    supports thirdObject.findings "2065-third-party-cannot-determine-benefit-object" = true ∧
    openBy unexaminedAuthority.findings "2065-third-party-cannot-determine-recipient" = true ∧
    supports selectNamed.findings "2065-statutory-determination-scope-proved" = true ∧
    refutes selectNamed.findings "2065-third-party-cannot-determine-recipient" = true ∧
    supports apportionNamed.findings "2065-statutory-determination-scope-proved" = true ∧
    supports pickItem.findings "2065-statutory-determination-scope-proved" = true ∧
    supports legacyPurpose.findings "2065-statutory-determination-scope-proved" = true ∧
    supports selectCharge.findings "2065-statutory-determination-scope-proved" = true ∧
    supports partitionMeaning.findings "2065-statutory-determination-scope-proved" = true ∧
    refutes purposeCannotChangeValidity.findings "2065-statutory-determination-scope-proved" = true ∧
    supports purposeCannotChangeValidity.findings "2065-third-party-cannot-determine-if-clause-operates" = true ∧
    supports authorizationOtherClause.findings "2065-third-party-cannot-determine-recipient" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem statutoryComparisonRequiresQualifyingTimeAndSnapshot :
    actualDefault.quotaShares .atDeath = some [⟨"Ehepartnerin Eva", mkRat 1 2⟩,
      ⟨"Bela", mkRat 1 4⟩, ⟨"Cora", mkRat 1 8⟩, ⟨"Doro", mkRat 1 8⟩] ∧
    conditionAfter.gift.deathAt = 60 ∧
    (conditionAfter.finding .hypotheticalAtTrigger).eventAt = some 105 ∧
    conditionAfter.quotaShares .atDeath = none ∧
    conditionAfter.quotaShares .hypotheticalAtTrigger = some [⟨"Cora", mkRat 1 2⟩, ⟨"Doro", mkRat 1 2⟩] ∧
    termAfter.quotaShares .hypotheticalAtTrigger = conditionAfter.quotaShares .hypotheticalAtTrigger ∧
    conditionEarlier.quotaShares .atDeath = actualDefault.quotaShares .atDeath ∧
    openBy noMatchingHypothesis.findings "2066-2067-statutory-designation-at-hypothetical-later-date" = true ∧
    openBy missingTrigger.findings "2066-2067-statutory-designation-at-death" = true ∧
    openBy coincident.findings "2066-2067-statutory-designation-at-death" = true ∧
    refutes doubtResolved.findings "2066-2067-statutory-designation-at-hypothetical-later-date" = true ∧
    openBy twoLaterBooks.findings "2066-2067-statutory-designation-at-hypothetical-later-date" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem relativeQuotasUseOnlyTheSelectedLegalRelations :
    relatives.quotaShares .atDeath = some [⟨"Bela", mkRat 1 2⟩, ⟨"Cora", mkRat 1 4⟩, ⟨"Doro", mkRat 1 4⟩] ∧
    laterRelatives.quotaShares .hypotheticalAtTrigger = some [⟨"Cora", mkRat 1 2⟩, ⟨"Doro", mkRat 1 2⟩] ∧
    spouseAlone.quotaShares .atDeath = some [] ∧
    openBy relationshipOpen.findings "2066-2067-statutory-designation-at-death" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1900000 in
theorem stemDesignationRequiresTheSpecifiedLossAndSequence :
    preChild.predeceasedChild.established = true ∧ preChild.lossAfterExecution.established false = true ∧
    descendantLoss.lossAfterExecution.established = true ∧ groupLoss.lossAfterExecution.established = true ∧
    earlierIndividual.lossAfterExecution.established false = true ∧ noLoss.lossAfterExecution.established false = true ∧
    openBy unknownStem.findings "2068-predeceased-childs-stem-is-designated" = true ∧
    descendantLoss.successors.distribution = [⟨"Enkel Kim", mkRat 1 2⟩, ⟨"Enkelin Jana", mkRat 1 2⟩] := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem conceptionExclusionUsesTheApplicableReferenceTime :
    supports afterDeathConceived.findings "2070-unconceived-descendant-excluded-at-death" = true ∧
    refutes conceivedBeforeDeath.findings "2070-unconceived-descendant-excluded-at-death" = true ∧
    refutes laterAlreadyConceived.findings "2070-unconceived-descendant-excluded-at-death" = true ∧
    refutes laterAlreadyConceived.findings "2070-unconceived-descendant-excluded-at-later-trigger" = true ∧
    supports conceivedAfterCondition.findings "2070-unconceived-descendant-excluded-at-later-trigger" = true ∧
    openBy conceptionOpen.findings "2070-unconceived-descendant-excluded-at-death" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem classAndMunicipalFundDesignationsChecked :
    classOnDate.finding.guard.established = true ∧ classExcluded.finding.guard.established false = true ∧
    formerMember.finding.guard.established = false ∧ formerMember.finding.guard.established false = false ∧
    employee.finding.guard.established = true ∧ business.finding.guard.established = true ∧
    employeeElsewhere.finding.guard.established = false ∧ employeeElsewhere.finding.guard.established false = false ∧
    supports localPoor.findings "2072-local-public-poor-fund-designated" = true ∧
    supports localPoor.findings "2072-distribute-gift-to-poor-as-charge" = true ∧
    refutes wrongFund.findings "2072-local-public-poor-fund-designated" = true ∧
    openBy noDomicile.findings "2072-local-public-poor-fund-designated" = true := by decide

open Examples in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem equalityRequiresCompletedAndUnsuccessfulInterpretation :
    unresolvedName.equalShares = some [⟨"Lina A", mkRat 1 2⟩, ⟨"Lina B", mkRat 1 2⟩] ∧
    nameResolved.finding.guard.established false = true ∧ onlyOneMatch.finding.guard.established false = true ∧
    openBy [nameStillUnderReview.finding] "2073-ambiguous-designation-yields-equal-shares" = true ∧
    openBy [incompleteNames.finding] "2073-ambiguous-designation-yields-equal-shares" = true ∧
    openBy [failedCandidate.finding] "2073-ambiguous-designation-yields-equal-shares" = true := by decide

def package : Package :=
  ⟨"testamentary-designations", "BGB §§ 2064–2073 – Persönliche Testamentserrichtung und Bezeichnung der Bedachten", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryDesignations
