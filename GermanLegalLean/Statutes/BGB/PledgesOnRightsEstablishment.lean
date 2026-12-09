import GermanLegalLean.Statutes.BGB.PledgeEnding

namespace GermanLegalLean.BGB.PledgesOnRightsEstablishment

open AvoidanceGrounds (Moment Observation)
open MovablePledges (PledgeCase PledgeMode)

abbrev rightSource := "bgb.1273.1.1.right-may-be-the-object-of-a-pledge"
abbrev correspondingSource := "bgb.1273.2.1.corresponding-movable-pledge-rules-unless-special-right-pledge-rule-differs"
abbrev exclude1208Source := "bgb.1273.2.2.section-1208-excluded-for-pledges-on-rights"
abbrev exclude1213Source := "bgb.1273.2.2.section-1213-paragraph-2-excluded-for-pledges-on-rights"
abbrev transferSource := "bgb.1274.1.1.constitution-follows-the-rules-for-transfer-of-the-right"
abbrev deliverySource := "bgb.1274.1.2.required-delivery-governed-by-sections-1205-and-1206"
abbrev nontransferableSource := "bgb.1274.2.1.nontransferable-extent-cannot-be-pledged"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def bindIdentity (value : Bool) (label : String) (refs : List String) : Guard :=
  if value then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure RightPledgeKey where
  id : String
  right : String
  claim : String
  extent : String
  deriving BEq, Repr

def RightPledgeKey.hasIdentifiers (k : RightPledgeKey) : Bool :=
  !k.id.isEmpty && !k.right.isEmpty && !k.claim.isEmpty && !k.extent.isEmpty

def RightPledgeKey.subject (k : RightPledgeKey) : String := k.id ++ " · " ++ k.right ++ " · " ++ k.extent

inductive RightKind where
  | claimForPerformance | otherRight | notARight | unknown | disputed
  deriving Repr

structure RightAt where
  key : RightPledgeKey
  time : Observation
  asOf : Moment
  kind : RightKind
  objectIdentifiedAsRightInThisExtent : Evidence := .unknown
  pinnedRegimeApplies : Evidence := .unknown
  deriving Repr

def RightAt.qualified (r : RightAt) (refs : List String) : Guard := .all [
  .check "Pfandposition, betroffenes Recht, Sicherungsforderung und maßgeblicher Umfang sind getrennt bezeichnet" r.key.hasIdentifiers,
  r.time.seen r.asOf "Zeitpunkt, auf den sich die Prüfung des Rechts bezieht" refs,
  premise "Das konkret bezeichnete Recht besteht im geprüften Ausschnitt" r.objectIdentifiedAsRightInThisExtent refs,
  premise "Gepinnter Wortlaut passt zur rechtlich bestimmten Fallzeit und Rechtsfrage" r.pinnedRegimeApplies refs,
  match r.kind with
  | .claimForPerformance | .otherRight => .top
  | .notARight => .bottom
  | .unknown => gap "Der bezeichnete Gegenstand ist als konkretes Recht eingeordnet" refs
  | .disputed => premise "Rechtsnatur des bezeichneten Gegenstands ist streitig" .disputed refs]

structure RightPledgeAt where
  right : RightAt
  holder : String
  created : Observation
  exactPledgeExistsAndIsHeldForTheSameExtent : Evidence := .unknown
  deriving Repr

def RightPledgeAt.key (p : RightPledgeAt) := p.right.key

def RightPledgeAt.guard (p : RightPledgeAt) (refs : List String) : Guard := .all [p.right.qualified refs,
  .check "Konkreter Pfandgläubiger ist bezeichnet" !p.holder.isEmpty,
  p.created.seen p.right.asOf "Festgestellte Entstehung der konkreten Pfandposition am Recht" refs,
  ordered p.created p.right.time Moment.noLaterThan "Pfandposition am Recht besteht beim festgestellten Bezugszeitpunkt bereits" refs,
  premise "Dasselbe Pfandrecht am konkret bezeichneten Recht steht dieser Person in diesem Umfang zu und sichert genau die bezeichnete Forderung"
    p.exactPledgeExistsAndIsHeldForTheSameExtent refs]

inductive SpecialRuleReview where
  | noDifferentRule (assessedForThisIssue : Evidence)
  | differentRule (sectionNumber : Nat) (exactIssueDiffersBySpecialRule : Evidence)
  | unknown | disputed
  deriving Repr

structure MovableRuleReview where
  key : RightPledgeKey
  assessedAt : Observation
  sectionNumber : Nat
  paragraph : Option Nat
  issue : String
  special : SpecialRuleReview := .unknown
  adaptedForThisPledgeOnRight : Evidence := .unknown
  deriving Repr

private def MovableRuleReview.bound (r : MovableRuleReview) (p : RightPledgeAt) (refs : List String) : Guard :=
  .all [p.guard refs, bindIdentity (r.key == p.key) "Verweisprüfung betrifft dieselbe Pfandposition am Recht" refs,
    ordered r.assessedAt p.right.time same "Entsprechende Anwendung ist zu demselben Bezugszeitpunkt geprüft" refs,
    .check "Einzelfrage aus dem Pfandrecht an beweglichen Sachen ist konkret bezeichnet"
      (!r.issue.isEmpty && 1204 ≤ r.sectionNumber && r.sectionNumber ≤ 1259)]

private def MovableRuleReview.exclusion (r : MovableRuleReview) : Bool :=
  r.sectionNumber == 1208 || (r.sectionNumber == 1213 && r.paragraph == some 2)

def MovableRuleReview.applies (r : MovableRuleReview) (p : RightPledgeAt) : Guard :=
  let refs := [correspondingSource]
  .all [r.bound p refs,
    if r.sectionNumber == 1213 && r.paragraph.isNone then
      gap "Absatz 1 oder ausdrücklich ausgeschlossener Absatz 2 des § 1213 ist zu bezeichnen" refs
    else .check "Einzelfrage betrifft keine gesetzlich ausgeschlossene Vorschrift" !r.exclusion,
    (match r.special with
    | .noDifferentRule e => premise "Bei dieser Frage ergibt sich aus §§ 1274–1296 nach rechtlicher Prüfung keine abweichende Regel" e refs
    | .differentRule s e => .all [.check "Abweichende Regel liegt in §§ 1274–1296" (1274 ≤ s && s ≤ 1296),
        .deny (premise s!"§ {s} weicht für genau die bezeichnete Frage der entsprechenden Anwendung ab" e refs),
        gap "Positiv geprüfte Reichweite etwaiger abweichender Regelungen" refs]
    | .unknown => gap "Eine mögliche Sonderregelung zum Pfandrecht an dem konkret bezeichneten Recht ist geprüft" refs
    | .disputed => premise "Abweichung durch eine spezielle Regelung des Pfandrechts an Rechten ist streitig" .disputed refs),
    premise "Die konkret bezeichnete Regel ist in der ermittelten Anpassung auf dieses Pfandrecht übertragbar"
      r.adaptedForThisPledgeOnRight refs]

def MovableRuleReview.excludedByStatute (r : MovableRuleReview) (p : RightPledgeAt) : Guard :=
  let refs := [exclude1208Source, exclude1213Source]
  .all [r.bound p refs,
    if r.sectionNumber == 1213 && r.paragraph.isNone then gap "Der exakt ausgeschlossene Absatz 2 ist zu bezeichnen" refs
    else .check "§ 1208 oder § 1213 Abs. 2 ist gesetzlich ausgeschlossen" r.exclusion]

def correspondingRules (p : RightPledgeAt) (r : MovableRuleReview) : List (Branch String) :=
  let refs := if r.sectionNumber == 1208 then [exclude1208Source] else [exclude1213Source]
  [emit "1273-right-is-an-eligible-legal-object-of-a-pledge" [rightSource] p.key.subject
     "Das konkret identifizierte Recht kommt als Pfandgegenstand in Betracht." (p.right.qualified [rightSource]) (tick p.right.time),
   emit "1273-particular-movable-pledge-rule-applies-correspondingly" [correspondingSource] r.issue
     "Die bezeichnete Vorschrift über das Pfandrecht an beweglichen Sachen greift im rechtlich beurteilten Umfang entsprechend."
     (r.applies p) (tick p.right.time),
   emit "1273-specified-movable-pledge-rule-is-expressly-excluded" refs r.issue
     "Bei der bezeichneten Frage des Pfandrechts am Recht ist die konkret genannte Vorschrift kraft Gesetzes ausgeschlossen."
     (r.excludedByStatute p) (tick p.right.time)]

structure RightTransferReview where
  key : RightPledgeKey
  act : String
  atTime : Observation
  transferProvision : String
  transferableInThisExtent : Evidence := .unknown
  transferRequirementsApartFromDelivery : Evidence := .unknown
  deriving Repr

inductive DeliveryNeed where
  | notRequired (qualifiedTransferMechanics : Evidence)
  | required (object : Possession.Thing) (qualifiedTransferMechanics : Evidence)
  | unknown | disputed
  deriving Repr

structure RightPledgeGrant where
  right : RightAt
  act : String
  pledgor : String
  pledgee : String
  attempted : Observation
  review : RightTransferReview
  deliveryNeed : DeliveryNeed
  partiesMadeThePledgeAgreement : Evidence := .unknown
  grantorAuthorizedForThisRight : Evidence := .unknown
  otherRequiredRightPledgeConditions : Evidence := .unknown
  deriving Repr

def RightPledgeGrant.transferScope (g : RightPledgeGrant) (refs : List String) : Guard := .all [
  g.right.qualified refs,
  bindIdentity (g.review.key == g.right.key && g.review.act == g.act)
    "Übertragungsprüfung betrifft diese Bestellung im selben Rechtsausschnitt" refs,
  .check "Die maßgebliche konkrete Übertragungsvorschrift ist bezeichnet" !g.review.transferProvision.isEmpty,
  ordered g.attempted g.right.time same "Geprüfte Bestellung und Befund über das Recht betreffen denselben Zeitpunkt" refs,
  ordered g.review.atTime g.attempted same "Übertragbarkeit und Übertragungsvorschriften sind im Zeitpunkt des Bestellvorgangs geprüft" refs]

structure PhysicalTransfer where
  right : RightPledgeKey
  grant : String
  medium : Possession.Thing
  steps : PledgeCase
  method : PledgeMode
  physicallyRepresentsTransferOfThisRight : Evidence := .unknown
  deriving Repr

def RightPledgeGrant.deliveryConditions (g : RightPledgeGrant) (physical : Option PhysicalTransfer) : Guard :=
  let refs := [deliverySource]
  match g.deliveryNeed with
  | .notRequired e => premise "Übertragung dieses Rechts erfordert rechtlich keine Sachübergabe" e refs
  | .required medium e => .all [
      premise "Übertragung genau dieses Rechts erfordert die Übergabe der bezeichneten Sache" e refs,
      match physical with
      | none => gap "Schritte der erforderlichen Übergabe nach §§ 1205 oder 1206 BGB" refs
      | some p => .all [bindIdentity (p.right == g.right.key && p.grant == g.act &&
            p.medium.id == medium.id && p.steps.context.object.thing.id == medium.id && p.steps.claim.id == g.right.key.claim &&
            p.steps.context.pledgor == g.pledgor && p.steps.context.creditor == g.pledgee)
          "Die körperlichen Übertragungsschritte betreffen die zugeordnete Sache, Sicherungsforderung und Parteien derselben Bestellung" refs,
        medium.identified, medium.isKind .movable deliverySource,
        premise "Körperliche Verpfändungsschritte entsprechen der für gerade dieses Recht erforderlichen Übertragung der Sache"
          p.physicallyRepresentsTransferOfThisRight refs,
        ordered p.steps.completed g.attempted Moment.noLaterThan "Erforderlicher körperlicher Bestellschritt war beim geprüften Abschluss vollzogen" refs,
        p.steps.establishedBy p.method]]
  | .unknown => gap "Eine möglicherweise erforderliche Übergabe bei Übertragung des Rechts ist bestimmt" refs
  | .disputed => premise "Erfordernis einer Sachübergabe ist für dieses Recht streitig" .disputed refs

def RightPledgeGrant.established (g : RightPledgeGrant) (physical : Option PhysicalTransfer := none) : Guard :=
  let refs := [transferSource, nontransferableSource]
  .all [g.transferScope refs, .check "Bestellakt, Verpfänder und Pfandgläubiger sind bestimmt"
      (!g.act.isEmpty && !g.pledgor.isEmpty && !g.pledgee.isEmpty && g.pledgor != g.pledgee),
    premise "Der rechtlich bestimmte Ausschnitt des konkreten Rechts ist übertragbar" g.review.transferableInThisExtent refs,
    premise "Die einschlägigen Übertragungsschritte außer einer etwa erforderlichen Übergabe sind rechtlich geprüft erfüllt"
      g.review.transferRequirementsApartFromDelivery refs,
    g.deliveryConditions physical,
    premise "Beide Personen haben sich über gerade dieses Pfandrecht an dem Recht geeinigt" g.partiesMadeThePledgeAgreement refs,
    premise "Befugnis des Verpfänders ist für diese konkrete Bestellung rechtlich belegt" g.grantorAuthorizedForThisRight refs,
    premise "Weitere für dieses Pfandobjekt einschlägige Bestellvoraussetzungen sind rechtlich geprüft erfüllt"
      g.otherRequiredRightPledgeConditions refs]

def RightPledgeGrant.positionAtFormation (g : RightPledgeGrant) (physical : Option PhysicalTransfer := none) : Option RightPledgeAt :=
  if (g.established physical).established then some ⟨g.right, g.pledgee, g.attempted, .yes⟩ else none

theorem RightPledgeGrant.formation_has_checked_premises (g : RightPledgeGrant) (physical : Option PhysicalTransfer)
    (position : RightPledgeAt) (formed : g.positionAtFormation physical = some position) :
    (g.established physical).Holds true := by
  cases value : (g.established physical).established with
  | false => simp [RightPledgeGrant.positionAtFormation, value] at formed
  | true => exact (Guard.established_iff _ _).mp value

def RightPledgeGrant.excludedForNontransferability (g : RightPledgeGrant) : Guard :=
  .all [g.transferScope [nontransferableSource],
    .deny (premise "Das konkrete Recht ist im geprüften Umfang übertragbar" g.review.transferableInThisExtent [nontransferableSource])]

def RightPledgeGrant.deliveryRule (g : RightPledgeGrant) : Guard := .all [g.transferScope [deliverySource],
  match g.deliveryNeed with
  | .required medium need => .all [medium.identified, premise "Sachübergabe ist für die Übertragung gerade dieses Rechts erforderlich" need [deliverySource]]
  | .notRequired reviewed => .all [.deny (premise "Übertragung ohne Übergabe genügt" reviewed [deliverySource]),
      gap "Sachübergabeerfordernis für dieses Recht" [deliverySource]]
  | .unknown => gap "Sachübergabeerfordernis für dieses Recht" [deliverySource]
  | .disputed => premise "Erfordernis der Übergabe ist streitig" .disputed [deliverySource]]

def establishmentRules (g : RightPledgeGrant) (physical : Option PhysicalTransfer := none) : List (Branch String) := [
  emit "1274-right-pledge-established-under-transfer-rules" [transferSource] g.right.key.subject
    "Die Bestellung des bezeichneten Pfandrechts am Recht erfüllt die konkret geprüften Übertragungsvoraussetzungen."
    (g.established physical) (tick g.attempted),
  emit "1274-required-delivery-governed-by-sections-1205-and-1206" [deliverySource] g.right.key.subject
    "Für die nach den Übertragungsregeln erforderliche Sachübergabe gelten §§ 1205 und 1206."
    g.deliveryRule (tick g.attempted),
  emit "1274-transferability-bar-prevents-pledge-in-this-extent" [nontransferableSource] g.right.key.subject
    "Das konkret bezeichnete Recht kann im nachweislich unübertragbaren Umfang nicht verpfändet werden."
    g.excludedForNontransferability (tick g.attempted)]

namespace Examples

open PledgeEnding.Examples (date atDate createPledge)

def key : RightPledgeKey := ⟨"Forderungspfand R5", "Forderung auf Holzlieferung L12", PledgeEnding.Examples.claim, "ganze Forderung"⟩
def holder := PledgeEnding.Examples.creditor
def pledgor := PledgeEnding.Examples.pledgor
def atFormation := atDate 1 2
def atRight : RightAt := ⟨key, atFormation, date 8 25, .claimForPerformance, .yes, .yes⟩
def formulation := "Bestellung des Forderungspfands R5"

def claimGrant : RightPledgeGrant :=
  ⟨atRight, formulation, pledgor, holder, atFormation,
    ⟨key, formulation, atFormation, "§§ 398, 399 BGB nach Maßgabe der Pfandbestellung", .yes, .yes⟩,
    .notRequired .yes, .yes, .yes, .yes⟩

def physicalObject : Possession.Thing := ⟨"Urkunde U12", .movable⟩

def physicalGrant : RightPledgeGrant :=
  {claimGrant with
    deliveryNeed := .required physicalObject .yes
    review := {claimGrant.review with transferProvision := "Für dieses übertragbare Recht ist der urkundliche Übertragungsschritt rechtlich erforderlich"}}

def possessionSteps : PhysicalTransfer :=
  ⟨key, formulation, physicalObject, createPledge "Körperliche Übergabeschritte U12" ⟨physicalObject, none⟩, .byOwner, .yes⟩

def alreadyHeld : RightPledgeAt := ⟨atRight, holder, atFormation, .yes⟩

def reviewRule (sectionNumber : Nat) (paragraph : Option Nat := none) : MovableRuleReview :=
  ⟨key, atFormation, sectionNumber, paragraph, s!"Konkrete entsprechende Anwendung von § {sectionNumber}",
    .noDifferentRule .yes, .yes⟩

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem ordinary_analogy_has_an_explicit_priority_check_and_two_distinct_exclusions :
    let displaced := {reviewRule 1253 with special := .differentRule 1278 .yes}
    let uncertain := {reviewRule 1252 with special := .unknown}
    ((reviewRule 1252).applies alreadyHeld).established = true ∧
    (displaced.applies alreadyHeld).established false = true ∧
    openGuard (uncertain.applies alreadyHeld) ∧
    ((reviewRule 1208).excludedByStatute alreadyHeld).established = true ∧
    ((reviewRule 1213 (some 2)).excludedByStatute alreadyHeld).established = true ∧
    ((reviewRule 1213 (some 1)).excludedByStatute alreadyHeld).established false = true ∧
    openGuard ((reviewRule 1213).applies alreadyHeld) := by decide

theorem nontransferability_blocks_constitution_only_in_the_reviewed_extent :
    let barred := {claimGrant with review := {claimGrant.review with transferableInThisExtent := .no}}
    let foreign := {barred with review := {barred.review with key := {key with extent := "anderer Forderungsteil"}}}
    claimGrant.established.established = true ∧ claimGrant.positionAtFormation.isSome = true ∧
    barred.established.established false = true ∧ barred.excludedForNontransferability.established = true ∧
    openGuard foreign.excludedForNontransferability := by decide

theorem required_physical_delivery_needs_the_associated_certificate_and_act :
    let wrong := {possessionSteps with grant := "Andere Bestellung"}
    physicalGrant.deliveryRule.established = true ∧
    (physicalGrant.established (some possessionSteps)).established = true ∧
    (physicalGrant.positionAtFormation (some possessionSteps)).isSome = true ∧
    openGuard physicalGrant.established ∧ openGuard (physicalGrant.established (some wrong)) := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RE-" ++ id, description, findings, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1273-ORDINARY-RULE-AFTER-SPECIAL-SCOPE-REVIEW"
    "Ein Pfandrecht an der konkret bezeichneten Forderung ist festgestellt. Für das akzessorische Erlöschen nach § 1252 ist die entsprechende Anwendung im geprüften Ausschnitt rechtlich belegt."
    (correspondingRules alreadyHeld (reviewRule 1252)),
  demo "1273-SPECIAL-RULE-BLOCKS-UNQUALIFIED-ANALOGY"
    "Bei einer erforderlichen Sachübergabe greift für diesen Rückgabevorgang die speziell auf Pfandrechte an Rechten bezogene Prüfung nach § 1278."
    (correspondingRules alreadyHeld {reviewRule 1253 with special := .differentRule 1278 .yes}),
  demo "1273-EXCLUDES-1208"
    "Die konkrete Pfandbestellung betrifft ein Recht. Für die bezeichnete Vorrangprüfung wird § 1208 als gesetzlich ausgeschlossene Vorschrift erfasst."
    (correspondingRules alreadyHeld (reviewRule 1208)),
  demo "1273-EXCLUDES-1213-PARAGRAPH-2"
    "Für die geprüfte Frage ist § 1213 Absatz 2 eindeutig bezeichnet. Dieser Absatz ist kraft Gesetzes ausgeschlossen."
    (correspondingRules alreadyHeld (reviewRule 1213 (some 2))),
  demo "1273-1213-HAS-NO-PARAGRAPH-ASSIGNED"
    "Die Akte nennt nur § 1213. Absatz und konkrete Reichweite der Verweisung sind noch zu bestimmen."
    (correspondingRules alreadyHeld (reviewRule 1213)),
  demo "1274-TRANSFER-REQUIREMENTS-FOR-CLAIM-MET"
    "Die Übertragung der genauen Forderung verlangt keine Sachübergabe. Die für diese Forderung notwendige Anzeige des Gläubigers an den Schuldner nach § 1280 ist im Sachverhalt ausdrücklich erfüllt."
    (establishmentRules claimGrant),
  demo "1274-NONTRANSFERABLE-RIGHT-EXTENT"
    "Die Übertragung gerade des geprüften Forderungsumfangs ist rechtlich ausgeschlossen. Die bloße Einigung bestellt daran kein Pfandrecht."
    (establishmentRules {claimGrant with review := {claimGrant.review with transferableInThisExtent := .no}}),
  demo "1274-REQUIRED-DELIVERY-COMPLETED"
    "Die Akte verlangt zur Übertragung des bezeichneten Rechts die Übergabe der genau zugeordneten Urkunde. Die konkreten körperlichen Übergabeschritte sind nach den verwiesenen Regeln belegt."
    (establishmentRules physicalGrant (some possessionSteps)),
  demo "1274-NEEDED-DELIVERY-MISSING"
    "Die rechtlich erforderliche Übergabe der konkret bezeichneten Urkunde ist noch ohne Beleg. Die Verweisung auf die Übergaberegeln gilt für die bezeichnete Frage."
    (establishmentRules physicalGrant)]

end Examples

def package : Package := ⟨"pledges-on-rights-establishment", "Pfandrecht an Rechten und Bestellung §§ 1273–1274 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgesOnRightsEstablishment
