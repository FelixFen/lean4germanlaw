import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceExemptions
import GermanLegalLean.Statutes.BGB.EstateInventory
import GermanLegalLean.Statutes.BGB.EstateAdministrationConclusion

namespace GermanLegalLean.BGB.SuccessiveInheritanceEffects

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link Matter)
open SuccessiveInheritanceAssets (Estate Asset AssetKind)

private def devolutionId := "bgb.2139.1.successive-fall-ends-initial-title-and-transfers-estate"
private def continuedPowerId := "bgb.2140.1.initial-disposition-power-within-prior-scope-before-knowledge"
private def thirdPartyId := "bgb.2140.2.third-party-knowledge-excludes-reliance"
private def motherhoodId := "bgb.2141.1.support-for-mother-of-expected-successive-heir"
private def disclaimerId := "bgb.2142.1.1.disclaimer-available-since-original-opening"
private def retentionId := "bgb.2142.2.1.estate-remains-with-initial-heir-after-disclaimer"
private def contraryId := "bgb.2142.2.1.other-testamentary-direction-takes-precedence"
private def mergerId := "bgb.2143.1.revival-of-relationship-merged-by-original-opening"
private def limitsId := "bgb.2144.1.1.successive-heir-may-invoke-estate-liability-limits"
private def estateExtentId := "bgb.2144.1.1.estates-assets-and-role-specific-claims-cover-successive-liability-fund"
private def inventoryId := "bgb.2144.2.1.prepared-inventory-benefits-successive-heir"
private def relativeLimitId := "bgb.2144.3.1.limits-vis-a-vis-initial-heir-despite-unlimited-other-liability"
private def residualId := "bgb.2145.1.1.initial-heir-remains-liable-where-successive-heir-is-not"
private def internalId := "bgb.2145.1.2.internal-allocation-preserves-initial-heir-liability"
private def refusalId := "bgb.2145.2.1.initial-heir-may-refuse-only-uncovered-extent-absent-unlimited-liability"
private def refusalAnalogyId := "bgb.2145.2.2.corresponding-application-of-1990-and-1991"
private def notificationId := "bgb.2146.1.1.prompt-notice-to-probate-court-owed-to-creditors"
private def notificationReplacementId := "bgb.2146.1.2.successive-heir-notice-substitutes-for-initial-heir-notice"
private def inspectionId := "bgb.2146.2.1.probate-court-allows-inspection-on-substantiated-legal-interest"
private def ordinarySupportRef := "bgb.1963.1.expectant-mother-maintenance"
private def singleChildRef := "bgb.1963.2.single-child-measure"
private def choiceAfterDeathRef := "bgb.1946.1.after-death"
private def choiceFictionRef := "bgb.1953.1.1.devolution-deemed-not-to-occur"
private def debtRef := "bgb.1967.2.1.classes-of-estate-liabilities"
private def refusalRef := "bgb.1990.1.1.insufficient-estate-refusal"
private def enforcementRef := "bgb.1990.1.2.deliver-estate-for-enforcement"
private def securedRef := "bgb.1990.2.1.later-security-no-bar"
private def dutiesRef := "bgb.1991.1.1.management-on-insufficiency-defense"
private def mergedRef := "bgb.1991.2.1.relative-revival-after-merger"
private def judgmentRef := "bgb.1991.3.1.judgment-as-satisfaction"
private def rankRef := "bgb.1991.4.1.satisfy-according-to-insolvency-rank"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (value : Evidence := .unknown) : Guard :=
  fact label (if value == .disputed then .disputed else .unknown) refs
private def datedOrder (earlier later : Option Tick) (strict : Bool) (label : String) (refs : List String) : Guard :=
  match earlier, later with
  | some a, some b => if strict && a == b then gap (label ++ " · Reihenfolge an gemeinsamer Marke ist geklärt") refs
      else .check s!"{label}, t={a}, t={b}" (if strict then a < b else a ≤ b)
  | _, _ => gap label refs
private def branch (id subject outcome : String) (refs : List String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, guard, if guard.established then t else none⟩

structure EntryKey where
  link : Link
  initial : String
  successor : String
  atFall : Tick
  deriving Repr, BEq

def EntryKey.ofEstate (e : Estate) : Option EntryKey := e.fall.map fun t => ⟨e.matter.link, e.holder, e.position.nominee, t⟩

def EntryKey.belongs (k : EntryKey) (e : Estate) : Bool := some k == ofEstate e

def EntryKey.samePositions (k : EntryKey) (e : Estate) : Bool :=
  k.link == e.matter.link && k.initial == e.holder && k.successor == e.position.nominee

def EntryKey.verified (k : EntryKey) (e : Estate) (refs : List String) : Guard :=
  if !k.belongs e then gap "Die Akte betrifft dieselbe Vor- und Nacherbenstellung, deren Ausschnitt und den tatsächlichen Nacherbfall" refs
  else .all [e.position.firstIs e.holder refs, e.operativeFall refs]

private def startingPosition (e : Estate) (refs : List String) : Guard := .all [e.position.identified refs, e.position.firstIs e.holder refs]

private def sameAssessment (e f : Estate) : Bool := e.position.sameAssessment f.position && e.holder == f.holder &&
  e.matter.gift.will.review.caseId == f.matter.gift.will.review.caseId && e.matter.gift.will.executed.time == f.matter.gift.will.executed.time

namespace Renunciation

open InheritanceAcceptance (ActionEvent Facts Terminal)

structure Election where
  link : Link
  ground : String
  eventId : String
  transcript : Facts
  termLegallyAppliesToThisSuccessiveAppointment : Evidence := .unknown
  deriving Repr

def Election.bound (r : Election) (e : Estate) : Bool :=
  let c := r.transcript.context
  r.link == e.matter.link && c.id == e.matter.gift.will.review.caseId && c.estate == e.matter.gift.estate &&
    c.decedent == e.matter.gift.will.testator && c.heir == e.position.nominee && c.fallAt == e.matter.gift.deathAt &&
    c.asOf == e.position.asOf && !r.ground.isEmpty && !r.eventId.isEmpty

def Election.terms (r : Election) : List Terminal :=
  r.transcript.replay.filter (fun t => t.event.id == r.eventId && t.ground == r.ground && t.event.kind == .disclaim)

def Election.action (r : Election) : Option ActionEvent := r.terms.head?.map (·.event)

def Election.effective (r : Election) (e : Estate) : Guard :=
  let refs := [disclaimerId, retentionId, choiceAfterDeathRef, choiceFictionRef]
  if !r.bound e then gap "Die Ausschlagungsakte hat denselben Erblasser, dieselbe Nacherbenstellung, denselben Berufungsgrund und Bewertungszeitpunkt" refs
  else .all [startingPosition e refs, r.transcript.common,
    fact "Der geprüfte Berufungs- und Fristenbefund gilt für genau diese Nacherbeneinsetzung im Zeitpunkt der Ausschlagung"
      r.termLegallyAppliesToThisSuccessiveAppointment refs,
    if r.terms.isEmpty then gap "Die konkret bezeichnete Ausschlagung und ihr Berufungsgrund stehen in der geprüften Akte" refs
    else .any (r.terms.map (·.enabled))]

structure DirectionRecord where
  link : Link
  testament : String
  extent : String
  completeAndApplicable : Evidence := .unknown
  deriving Repr

inductive Direction where
  | absent (examined : DirectionRecord)
  | different (examined : DirectionRecord) (instruction : String)
  | unclear | disputed
  deriving Repr

structure Facts where
  estate : Estate
  record : Option Election := none
  otherDirection : Direction := .unclear
  deriving Repr

def Facts.openSinceDeath (f : Facts) : Guard := .all [startingPosition f.estate [disclaimerId, choiceAfterDeathRef],
  .check "Der ursprüngliche Erbfall ist am Bewertungszeitpunkt bereits eingetreten"
    (f.estate.matter.gift.deathAt ≤ f.estate.position.asOf)]

def Facts.disclaimed (f : Facts) : Guard := .all [f.openSinceDeath, match f.record with
  | some r => r.effective f.estate
  | none => gap "Eine form- und fristgerechte Ausschlagung der konkret berufenen Person ist festgestellt" [disclaimerId, retentionId]]

def Facts.directionBound (f : Facts) (d : DirectionRecord) : Guard :=
  let m := f.estate.matter
  if d.link == m.link && d.testament == m.gift.will.id && d.extent == m.position then
    fact "Erblasseranordnung wurde für genau die Ausschlagung dieses Nacherbenteils und den geprüften Umfang vollständig ausgelegt"
      d.completeAndApplicable [retentionId, contraryId]
  else gap "Rechtsbefund zur abweichenden Anordnung gehört demselben Testament und Nachlassausschnitt an" [retentionId, contraryId]

def Facts.initialRetains (f : Facts) : Guard := .all [f.disclaimed, match f.otherDirection with
  | .absent r => f.directionBound r
  | .different r _ => .deny (f.directionBound r)
  | .unclear => gap "Ob der Erblasser die Erbenstellung für diese Ausschlagung anders zugeordnet hat, ist geprüft" [retentionId, contraryId]
  | .disputed => fact "Bestimmung des Erblassers über die Ausschlagungsfolge ist streitig" .disputed [retentionId, contraryId]]

def Facts.otherDirectionGoverns (f : Facts) : Guard := .all [f.disclaimed, match f.otherDirection with
  | .different r designation => .all [f.directionBound r, .check "Abweichende Anordnung ist individuell bezeichnet" !designation.isEmpty]
  | .absent r => .deny (f.directionBound r)
  | .unclear => gap "Abweichende konkrete Zuordnung durch den Erblasser ist festgestellt" [contraryId]
  | .disputed => fact "Konkrete abweichende Anordnung ist streitig" .disputed [contraryId]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let electedAt := f.record.bind (·.action.map (·.time))
  [branch "2142-right-to-renounce-from-original-opening" f.estate.position.nominee
     "Die Nacherbschaft ist im bezeichneten Berufungsgrund seit dem ursprünglichen Erbfall ausschlagbar. Die konkrete Erklärung setzt ihre eigenen Voraussetzungen voraus."
     [disclaimerId, choiceAfterDeathRef] f.openSinceDeath (some f.estate.matter.gift.deathAt),
   branch "2142-designated-effective-renunciation" f.estate.position.nominee
     "Die für die bezeichnete Nacherbschaft wirksame Ausschlagung ist als eigene Erklärung festgestellt."
     [disclaimerId, retentionId, choiceFictionRef] f.disclaimed electedAt,
   branch "2142-estate-retained-by-initial-heir-in-affected-scope" f.estate.holder
     "Die Erbschaft verbleibt nach der wirksamen Ausschlagung in diesem Umfang beim Vorerben."
     [retentionId] f.initialRetains electedAt,
   branch "2142-testamentary-alternative-governs-after-renunciation" f.estate.matter.position
     "Für die Ausschlagungsfolge gilt die festgestellte andere Anordnung des Erblassers. Deren Empfängerinhalt ist gesondert zu prüfen."
     [contraryId, retentionId] f.otherDirectionGoverns electedAt]

end Renunciation

namespace Transition

inductive ElectionRecord where
  | examinedNone (link : Link) (nominee : String) (through : Tick) (noEffectiveRenunciation : Evidence)
  | declared (checked : Renunciation.Election)
  | unclear | disputed
  deriving Repr

structure Facts where
  estate : Estate
  election : ElectionRecord := .unclear
  deriving Repr

def Facts.noDisplacingElection (f : Facts) : Guard :=
  let e := f.estate
  let refs := [devolutionId, retentionId, choiceFictionRef]
  match f.election with
  | .examinedNone link person through verified =>
    if link == e.matter.link && person == e.position.nominee && through == e.position.asOf then
      fact "Die Nacherbschaft wurde bis zur Bewertung im geprüften Umfang nach vollständiger Akte nicht wirksam ausgeschlagen" verified refs
    else gap "Vollständiger Ausspruchsstand ist derselben Nacherbenstellung und Bewertung zugeordnet" refs
  | .declared r =>
    if r.bound e && r.transcript.eventsClosed == .yes then .deny (r.effective e)
    else gap "Rechtlich einschlägige Ausschlagung und die Vollständigkeit des Erklärungsregisters sind festgestellt" refs
  | .unclear => gap "Eine mögliche ausschlagungsbedingte Änderung des Anfalls ist für den konkreten Nacherben geprüft" refs
  | .disputed => fact "Ausschlagungsbefund ist für dieselbe Nacherbschaft streitig" .disputed refs

def Facts.transition (f : Facts) : Guard := .all [startingPosition f.estate [devolutionId],
  f.estate.operativeFall [devolutionId], f.noDisplacingElection]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2139-initial-heirship-ends-at-operative-successive-fall" f.estate.holder
    "Die Vorerbenstellung endet für den ausgewiesenen Nachlassausschnitt mit der wirksamen Nacherbfolge."
    [devolutionId] f.transition f.estate.fall,
  branch "2139-designated-estate-accrues-to-successor-on-operative-fall" f.estate.position.nominee
    "Der ausgewiesene Nachlassausschnitt fällt zum rechtlich maßgeblichen Nacherbfall dem festgestellten Nacherben an."
    [devolutionId] f.transition f.estate.fall]

end Transition

namespace ContinuingPower

structure PriorExtent where
  entry : EntryKey
  object : String
  extent : String
  comparableAct : String
  assessedAt : Tick
  beforeFallUnderAllPriorRestrictions : Evidence := .unknown
  deriving Repr

inductive Conduct where
  | transaction (counterpart : String)
  | differentDisposition (legalQualification : Evidence)
  | unclear | disputed
  deriving Repr

structure Snapshot where
  entry : EntryKey
  inAct : String
  atTime : Tick
  role : String
  whoseKnowledge : String
  attributionLegallyVerified : Evidence := .unknown
  knowsSuccessiveFall : Evidence := .unknown
  mustKnowSuccessiveFall : Evidence := .unknown
  earlierKnowledgeOrConstructiveKnowledge : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Transition.Facts
  key : EntryKey
  subject : Asset
  act : String
  byFormerInitialHeir : String
  performed : Observed := {}
  qualifiesAsActualDisposition : Evidence := .unknown
  earlierScope : Option PriorExtent := none
  kind : Conduct := .unclear
  initialKnowledge : Option Snapshot := none
  thirdKnowledge : Option Snapshot := none
  deriving Repr

def Facts.actScope (f : Facts) : Guard :=
  let e := f.estate.estate
  let refs := [devolutionId, continuedPowerId]
  .all [f.estate.transition, f.key.verified e refs,
    .check "Der Verfügungsvorgang ist dem bisherigen Vorerben und konkret bezeichneten Gegenstand zugeordnet"
      (!f.act.isEmpty && f.byFormerInitialHeir == f.key.initial),
    f.performed.byTime "Der Verfügungsvorgang ist tatsächlich datiert" e.position.asOf refs,
    datedOrder (some f.key.atFall) f.performed.time true "Die Verfügung des bisherigen Vorerben liegt nach Eintritt der Nacherbfolge" refs,
    f.subject.membership e.matter f.performed.time refs,
    fact "Der Vorgang ist eine im Übrigen rechtlich einschlägige Verfügung über genau diesen Nachlassgegenstand"
      f.qualifiesAsActualDisposition refs]

def Facts.previouslyPermitted (f : Facts) : Guard :=
  let refs := [continuedPowerId]
  match f.earlierScope with
  | some p => if p.entry == f.key && p.object == f.subject.id && p.extent == f.subject.extent && p.comparableAct == f.act then .all [
      datedOrder (some f.estate.estate.matter.gift.deathAt) (some p.assessedAt) false "Der frühere Rechtsbefund setzt in der Vorerbphase an" refs,
      datedOrder (some p.assessedAt) (some f.key.atFall) true "Die bisherige Reichweite ist für die Zeit vor dem Nacherbfall beurteilt" refs,
      fact "Genau diese Art von Verfügung wäre in derselben sachlichen und rechtlichen Reichweite vor dem Nacherbfall zulässig gewesen"
        p.beforeFallUnderAllPriorRestrictions refs]
    else gap "Früherer Rechtsbefund erfasst denselben Gegenstand, Umfang und Verfügungsvorgang" refs
  | none => gap "Der bisherige sachliche und persönliche Berechtigungsumfang einschließlich Beschränkungen und Ausnahmen ist geprüft" refs

def Facts.knowledge (f : Facts) (actor : String) (record : Option Snapshot) (includeEarlier : Bool)
    (refs : List String) : Guard :=
  match record with
  | some k => if k.entry == f.key && k.inAct == f.act && !actor.isEmpty && k.role == actor && !k.whoseKnowledge.isEmpty &&
      some k.atTime == f.performed.time then .all [
      fact "Die Kenntnisprüfung gehört zur richtigen Partei oder zur rechtlich zurechenbaren Vertreterperson" k.attributionLegallyVerified refs,
      .any ([fact "Maßgebliche Person kennt den Eintritt des Nacherbfalls beim konkreten Rechtsvorgang" k.knowsSuccessiveFall refs,
        fact "Maßgebliche Person muss den Eintritt des Nacherbfalls beim konkreten Rechtsvorgang kennen" k.mustKnowSuccessiveFall refs] ++
        (if includeEarlier then [fact "Die frühere Berechtigung erlosch bereits vor der Handlung durch festgestellte Kenntnis oder Kennenmüssen nach dem Nacherbfall"
          k.earlierKnowledgeOrConstructiveKnowledge refs] else []))]
    else gap "Kenntnis und Kennenmüssen werden für genau diese Person, den Eintritt und den Vorgang zum maßgeblichen Zeitpunkt festgestellt" refs
  | none => gap "Kenntnis oder Kennenmüssen der maßgeblichen Person beim konkreten Vorgang ist geprüft" refs

def Facts.initialKnows (f : Facts) : Guard := f.knowledge f.key.initial f.initialKnowledge true [continuedPowerId]

def Facts.powerContinues (f : Facts) : Guard := .all [f.actScope, f.previouslyPermitted, .deny f.initialKnows]

def Facts.powerEndsByKnowledge (f : Facts) : Guard := .all [f.actScope, f.previouslyPermitted, f.initialKnows]

def Facts.thirdInquiry (f : Facts) (g : String → Guard) : Guard := match f.kind with
  | .transaction other => .all [.check "Der Dritte ist für dieses konkrete Geschäft bezeichnet" (!other.isEmpty && other != f.key.initial), g other]
  | .differentDisposition legal => .deny (fact "Der Vorgang ist rechtlich als außerhalb eines Rechtsgeschäfts einzuordnen" legal [thirdPartyId])
  | .unclear => gap "Für den Dritten liegt gerade ein Rechtsgeschäft als Ausgangsvorgang vor" [thirdPartyId]
  | .disputed => fact "Einordnung der Verfügung als Rechtsgeschäft für genau diese Drittprüfung ist streitig" .disputed [thirdPartyId]

def Facts.thirdBar (f : Facts) : Guard := .all [f.actScope, f.previouslyPermitted, f.thirdInquiry fun third =>
  f.knowledge third f.thirdKnowledge false [thirdPartyId]]

def Facts.thirdCanInvoke (f : Facts) : Guard := .all [f.powerContinues, f.thirdInquiry fun third =>
  .deny (f.knowledge third f.thirdKnowledge false [thirdPartyId])]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2140-qualifying-initial-power-continues-in-exact-prior-scope" f.act
    "Die Befugnis des bisherigen Vorerben reicht für diese Verfügung im früher zulässigen Umfang fort."
    [continuedPowerId] f.powerContinues f.performed.time,
  branch "2140-initial-knowledge-prevents-continuation-of-disposition-power" f.act
    "Kenntnis oder Kennenmüssen des bisherigen Vorerben beendet die sonst mögliche Fortwirkung im geprüften Ausschnitt."
    [continuedPowerId] f.powerEndsByKnowledge f.performed.time,
  branch "2140-matching-third-party-excluded-by-own-attributed-knowledge" f.act
    "Für das konkrete Rechtsgeschäft kann sich der Dritte wegen seiner Kenntnis oder seines Kennenmüssens auf die fortwirkende Berechtigung nicht berufen."
    [thirdPartyId] f.thirdBar f.performed.time,
  branch "2140-matching-third-party-can-invoke-continuing-power" f.act
    "Der Dritte kann sich für dieses konkrete Rechtsgeschäft auf die im belegten Umfang fortwirkende Berechtigung berufen."
    [continuedPowerId, thirdPartyId] f.thirdCanInvoke f.performed.time]

end ContinuingPower

namespace Maternity

structure PregnancyAtFall where
  entry : EntryKey
  mother : String
  child : String
  birthExpectedAtFall : Evidence := .unknown
  confirmedMotherOfThatChild : Evidence := .unknown
  deriving Repr

inductive Delivery where
  | happened (entry : EntryKey) (mother child : String) (when : Observed)
  | noneThrough (entry : EntryKey) (mother child : String) (through : Tick) (verifiedNoDelivery : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  estate : Estate
  pregnancy : PregnancyAtFall
  delivery : Delivery := .unclear
  notAbleToSupportHerself : Evidence := .unknown
  otherHeirsCalledForThisEstate : Evidence := .unknown
  deriving Repr

def Facts.beforeDelivery (f : Facts) : Guard :=
  let p := f.pregnancy
  let t := f.estate.position.asOf
  let refs := [motherhoodId, ordinarySupportRef]
  let refersToPregnancy := fun (k : EntryKey) mother child => k == p.entry && mother == p.mother && child == p.child
  match f.delivery with
  | .happened k m c event =>
    if !refersToPregnancy k m c then gap "Geburtsbefund betrifft dieselbe Mutter und den beim Nacherbfall erwarteten Nacherben" refs
    else if !(event.byTime "Die Entbindung hat bis zur Bewertung stattgefunden" t refs).established then
      gap "Tatsächliche Entbindung oder vollständiger Befund über die laufende Schwangerschaft ist bis zur Bewertung belegt" refs event.occurred
    else if event.time.any (· < k.atFall) && p.birthExpectedAtFall == .yes then
      fact "Die Entbindung vor dem Nacherbfall widerspricht dem belegten Geburtserwartungsbefund beim Nacherbfall" .disputed refs
    else .bottom
  | .noneThrough k m c through verified => if refersToPregnancy k m c && t == through then
      fact "Die Entbindung ist für diese Schwangerschaft bis zur Bewertung nach vollständigem Befund ausgeblieben" verified refs
    else gap "Vollständiger Entbindungsbefund betrifft genau diese Schwangerschaft und reicht bis zur Bewertung" refs
  | .unclear => gap "Entbindungsstand der konkret zugeordneten Schwangerschaft ist geklärt" refs
  | .disputed => fact "Entbindungsstand dieser Schwangerschaft ist streitig" .disputed refs

def Facts.eligible (f : Facts) : Guard :=
  let p := f.pregnancy
  let refs := [motherhoodId, ordinarySupportRef]
  .all [p.entry.verified f.estate refs,
    .check "Erwartetes Kind ist der in dieser Nacherbfolge bereits rechtlich bezeichnete Nacherbe und die Mutter ist identifiziert"
      (p.child == p.entry.successor && !p.mother.isEmpty && p.mother != p.child),
    fact "Die Geburt dieses Kindes war gerade beim Nacherbfall zu erwarten" p.birthExpectedAtFall refs,
    fact "Die bezeichnete Person ist die Mutter dieses erwarteten Nacherben" p.confirmedMotherOfThatChild refs,
    fact "Die Mutter ist im geprüften Zeitraum außerstande, sich selbst zu unterhalten" f.notAbleToSupportHerself refs,
    f.beforeDelivery]

def Facts.others (f : Facts) : Guard := fact "Weitere Erben sind für den maßgeblichen Nachlass berufen"
  f.otherHeirsCalledForThisEstate [motherhoodId, ordinarySupportRef, singleChildRef]

def Facts.estateFunds (f : Facts) : Guard := .all [f.eligible, .deny f.others]
def Facts.childShare (f : Facts) : Guard := .all [f.eligible, f.others]

def Facts.findings (f : Facts) : List (Branch String) :=
  let t := some f.estate.position.asOf
  [branch "2141-expectant-mother-owed-appropriate-support-until-delivery" f.pregnancy.mother
    "Die Mutter des erwarteten Nacherben kann im geprüften Zeitraum bis zur Entbindung angemessenen Unterhalt verlangen."
    [motherhoodId, ordinarySupportRef] f.eligible t,
   branch "2141-support-from-estate-where-no-other-heirs-called" f.estate.matter.gift.estate
    "Der Unterhalt wird in diesem Fall aus dem Nachlass bestritten."
    [motherhoodId, ordinarySupportRef] f.estateFunds t,
   branch "2141-support-from-child-share-where-other-heirs-called" f.pregnancy.child
    "Bei weiteren Berufenen dient der Erbteil des erwarteten Nacherben als Grundlage des Unterhalts."
    [motherhoodId, ordinarySupportRef] f.childShare t,
   branch "2141-child-share-measure-assumes-birth-of-one-child" f.pregnancy.child
    "Für die Bemessung dieses Unterhaltsanteils wird die Geburt eines Kindes zugrunde gelegt."
    [motherhoodId, singleChildRef] f.childShare t]

end Maternity

namespace Merger

inductive Kind where
  | rightAndLiability | rightAndEncumbrance | independentlyExtinguished | unclear | disputed
  deriving Repr

structure Facts where
  estate : Transition.Facts
  key : EntryKey
  relationship : String
  formerRightHolder : String
  formerLiableOrEncumberedParty : String
  bothPositionsMergedIn : String
  kind : Kind := .unclear
  extinguished : Observed := {}
  exactRelationAndOriginalOpeningCausal : Evidence := .unknown
  separateGroundOfExtinctionAbsent : Evidence := .unknown
  deriving Repr

def Facts.originalMerger (f : Facts) : Guard :=
  let e := f.estate.estate
  let refs := [mergerId]
  .all [startingPosition e refs,
    .check "Historischer Vereinigungsvorgang betrifft die konkret bezeichnete Vor- und Nacherbenstellung" (f.key.samePositions e),
    .check "Rechtsverhältnis und Beteiligte des früheren Rechts und der früheren Gegenposition sind bestimmt"
      (!f.relationship.isEmpty && !f.formerRightHolder.isEmpty && !f.formerLiableOrEncumberedParty.isEmpty &&
        f.formerRightHolder != f.formerLiableOrEncumberedParty && f.bothPositionsMergedIn == f.key.initial),
    f.extinguished.byTime "Das bezeichnete Rechtsverhältnis ist tatsächlich erloschen" e.position.asOf refs,
    .check "Das erfasste Erlöschen fällt auf den ursprünglichen Erbfall" (f.extinguished.time == some e.matter.gift.deathAt),
    fact "Das konkrete Rechtsverhältnis erlosch gerade durch erbfallbedingte Vereinigung im Vorerben"
      f.exactRelationAndOriginalOpeningCausal refs,
    fact "Geprüfte Vereinigung ist die von Recht und Verbindlichkeit oder die von Recht und Belastung"
      (match f.kind with
      | .rightAndLiability | .rightAndEncumbrance => .yes
      | .independentlyExtinguished => .no
      | .unclear => .unknown | .disputed => .disputed) refs]

def Facts.revived (f : Facts) : Guard := .all [f.estate.transition, f.key.verified f.estate.estate [mergerId], f.originalMerger,
  fact "Ein unabhängiger Erlöschensgrund steht dieser konkreten Fortgeltung nicht entgegen" f.separateGroundOfExtinctionAbsent [mergerId]]

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2143-original-extinction-through-unity-of-positions-observed" f.relationship
    "Der ursprüngliche Erbfall hat die beiden bezeichneten Positionen vereinigt und dieses Rechtsverhältnis erlöschen lassen."
    [mergerId] f.originalMerger f.extinguished.time,
  branch "2143-consolidated-relationship-deemed-not-extinguished-at-successive-fall" f.relationship
    "Beim Eintritt der Nacherbfolge gilt das aufgrund der Vereinigung erloschene Rechtsverhältnis als nicht erloschen."
    [mergerId] f.revived f.estate.estate.fall]

end Merger

namespace Liability

open EstateLiabilities (Origin)

structure Demand where
  entry : EntryKey
  debt : String
  extent : String
  creditor : String
  origin : Origin
  validEstateDebtInThisExtent : Evidence := .unknown
  deriving Repr

def Demand.label (d : Demand) : String := s!"{d.debt} · {d.extent}"

def Demand.bound (d : Demand) (f : Transition.Facts) (refs : List String) : Guard := .all [f.transition,
  d.entry.verified f.estate refs,
  .check "Verbindlichkeit, Gläubiger und im Verhältnis der beiden Erben geprüfter Forderungsausschnitt sind eindeutig bezeichnet"
    (!d.debt.isEmpty && !d.extent.isEmpty && !d.creditor.isEmpty),
  d.origin.isEstateLiability,
  fact "Rechtlich bestehende Verbindlichkeit ist im bezeichneten Umfang genau diesem Nachlass zugeordnet" d.validEstateDebtInThisExtent refs]

inductive FundItem where
  | receivedProperty (item : Asset) (acquired : Observed) (provenFromInheritance : Evidence)
  | dueClaimAgainstInitial (entry : EntryKey) (claim extent creditor debtor : String) (since : Observed)
      (dueAgainstInitialInThatCapacity : Evidence)
  | unrelated | unclear | disputed
  deriving Repr

def FundItem.id : FundItem → String
  | .receivedProperty a .. => a.id
  | .dueClaimAgainstInitial _ claim .. => claim
  | _ => "ausgewiesener Haftungsgegenstand"

def FundItem.inFund (i : FundItem) (f : Transition.Facts) : Guard :=
  let e := f.estate
  let refs := [estateExtentId]
  match i with
  | .receivedProperty item acquisition legal => .all [item.membership e.matter acquisition.time refs,
      acquisition.byTime "Der Nacherbe hat den Gegenstand tatsächlich aus der Erbschaft erlangt" e.position.asOf refs,
      datedOrder e.fall acquisition.time false "Der Erlangensvorgang wird seit dem Nacherbfall zugeordnet" refs,
      fact "Dieser Gegenstand stammt in dem ausgewiesenen, tatsächlich erlangten Umfang aus der Erbschaft" legal refs]
  | .dueClaimAgainstInitial entry claim extent creditor debtor since legal => .all [entry.verified e refs,
      .check "Es handelt sich um den bezeichneten Anspruch dieses Nacherben gegen diesen Vorerben"
        (!claim.isEmpty && !extent.isEmpty && creditor == entry.successor && debtor == entry.initial),
      since.byTime "Anspruch steht dem Nacherben im ausgewiesenen Umfang rechtlich zu" e.position.asOf refs,
      fact "Anspruch richtet sich gegen den Vorerben als solchen" legal refs]
  | .unrelated => .bottom
  | .unclear => gap "Erwerb aus der Erbschaft oder Anspruch gegen den Vorerben ist konkret zugeordnet" refs
  | .disputed => fact "Zugehörigkeit des Gegenstands zum Haftungsvermögen ist streitig" .disputed refs

structure InventoryLink where
  key : EntryKey
  file : EstateInventory.Inventory.Facts
  inventoryHistoryCompleteThroughFall : Evidence := .unknown
  deriving Repr

def InventoryLink.previouslyPrepared (r : InventoryLink) (e : Estate) : Guard :=
  let refs := [inventoryId, "bgb.1993.1.heir-may-file-inventory", "bgb.2002.1.competent-person-involved"]
  let m := r.file.timeline.matter
  if !r.key.belongs e || m.context.id != e.matter.gift.will.review.caseId || m.context.estate != e.matter.gift.estate ||
      m.context.decedent != e.matter.gift.will.testator || m.context.fallAt != e.matter.gift.deathAt ||
      e.position.asOf != m.context.asOf || m.heir.heir != e.holder || m.share != e.matter.position then
    gap "Inventar gehört demselben Nachlass, Vorerben und erfassten Erbteil an" refs
  else
    let b := r.file.book
    let time := fun t => datedOrder t (some r.key.atFall) true "Das Inventar wurde in der Vorerbphase rechtlich errichtet" refs
    .any [r.file.direct.elim .bottom (fun d => .all [d.valid m b, time d.deed.received.time]),
      r.file.official.elim .bottom (fun o => match o.fileByNotary with
        | some d => .all [o.submitted m b d, time d.received.time]
        | none => gap "Zum amtlich aufgenommenen Inventar liegt der konkrete Einreichungsbefund vor" refs),
      r.file.adopt.elim .bottom (fun a => .all [a.valid m b, time a.declaration.received.time]),
      if r.inventoryHistoryCompleteThroughFall == .yes then .bottom
      else gap "Ein anderer Errichtungsweg bis zum Ende der Vorerbphase ist geprüft" refs r.inventoryHistoryCompleteThroughFall]

structure RelativeLimit where
  entry : EntryKey
  debt : String
  extent : String
  opposingInitial : String
  availableRestriction : Evidence := .unknown
  unlimitedTowardOtherCreditors : Evidence := .unknown
  deriving Repr

structure SuccessorFacts where
  estate : Transition.Facts
  claim : Demand
  item : FundItem := .unclear
  inventory : Option InventoryLink := none
  relative : Option RelativeLimit := none
  deriving Repr

def SuccessorFacts.statutesApply (f : SuccessorFacts) : Guard := f.claim.bound f.estate [limitsId, debtRef]

def SuccessorFacts.itemInFund (f : SuccessorFacts) : Guard := .all [f.estate.transition, f.item.inFund f.estate]

def SuccessorFacts.inventoryBenefit (f : SuccessorFacts) : Guard := .all [f.estate.transition, match f.inventory with
  | some i => i.previouslyPrepared f.estate.estate
  | none => gap "Ein vom Vorerben im konkreten Nachlassausschnitt errichtetes Inventar liegt vor" [inventoryId]]

def SuccessorFacts.limitAgainstInitial (f : SuccessorFacts) : Guard :=
  let refs := [relativeLimitId]
  let d := f.claim
  .all [f.statutesApply, match f.relative with
    | some r =>
      if r.entry != d.entry || r.debt != d.debt || r.extent != d.extent || r.opposingInitial != d.entry.initial || d.creditor != d.entry.initial then
        gap "Einrede betrifft genau den gegen diesen Nacherben auftretenden Vorerben und dessen konkreten Anspruch" refs
      else fact "Gesondert bezeichnete gesetzliche Haftungsbeschränkung ist gegenüber dem Vorerben im konkreten Umfang eröffnet"
        r.availableRestriction refs
    | none => gap "Konkrete Haftungsbeschränkung gegenüber dem Vorerben für diese Forderung ist rechtlich bestimmt" refs]

def SuccessorFacts.keepsLimitDespiteOtherLiability (f : SuccessorFacts) : Guard := .all [f.limitAgainstInitial, match f.relative with
  | some r => fact "Unbeschränkte Haftung desselben Nacherben gegenüber den übrigen Nachlassgläubigern ist festgestellt"
      r.unlimitedTowardOtherCreditors [relativeLimitId]
  | none => gap "Haftungsumfang gegenüber den übrigen Nachlassgläubigern ist geprüft" [relativeLimitId]]

def SuccessorFacts.findings (f : SuccessorFacts) : List (Branch String) := [
  branch "2144-limitation-statutes-apply-to-successor-for-estate-liability" f.claim.label
    "Die gesetzlichen Regeln der Haftungsbeschränkung sind für den Nacherben und die bezeichnete Nachlassverbindlichkeit einschlägig."
    [limitsId, debtRef] f.statutesApply f.estate.estate.fall,
  branch "2144-item-part-of-successive-liability-fund" f.item.id
    "Die konkret erlangte Position oder der Anspruch gegen den Vorerben als solchen gehört zum maßgeblichen Haftungsvermögen des Nacherben."
    [limitsId, estateExtentId] f.itemInFund,
  branch "2144-previously-prepared-inventory-benefits-successor" f.estate.estate.position.nominee
    "Das rechtlich errichtete und diesem Nacherbteil zugeordnete Inventar des Vorerben kommt dem Nacherben zugute."
    [inventoryId] f.inventoryBenefit f.estate.estate.fall,
  branch "2144-relative-limitation-against-initial-heir" f.claim.label
    "Gegenüber dem Vorerben ist die im konkreten Umfang rechtlich zugeordnete Haftungsbeschränkung verfügbar."
    [relativeLimitId] f.limitAgainstInitial,
  branch "2144-unlimited-liability-toward-others-does-not-remove-relative-limit" f.claim.label
    "Die unbeschränkte Haftung gegenüber den übrigen Nachlassgläubigern lässt hier die Beschränkung gegenüber dem Vorerben bestehen."
    [relativeLimitId] f.keepsLimitDespiteOtherLiability]

structure Allocation where
  entry : EntryKey
  debt : String
  extent : String
  creditor : String
  successorLiableForThisExtent : Evidence := .unknown
  allocatedToInitialBetweenBothHeirs : Evidence := .unknown
  deriving Repr

structure Balance where
  entry : EntryKey
  debt : String
  extent : String
  creditor : String
  assessedAt : Tick
  due : Nat
  availableFromShareDueToInitial : Nat
  completeLegalAllocationAndValuation : Evidence := .unknown
  deriving Repr

def Balance.uncovered (b : Balance) : Nat := b.due - min b.due b.availableFromShareDueToInitial

structure InitialFacts where
  estate : Transition.Facts
  claim : Demand
  allocation : Option Allocation := none
  unlimitedForThisClaim : Evidence := .unknown
  balance : Option Balance := none
  deriving Repr

def InitialFacts.allocationEvidence (f : InitialFacts) (member : Allocation → Evidence) (label : String) (refs : List String) : Guard :=
  let d := f.claim
  match f.allocation with
  | some a => if a.entry == d.entry && a.debt == d.debt && a.extent == d.extent && a.creditor == d.creditor then
      fact label (member a) refs
    else gap "Haftungsverteilung betrifft dieselbe Forderung und denselben Forderungsumfang mit beiden Erben" refs
  | none => gap "Haftungsverteilung für genau diese Nachlassverbindlichkeit ist geprüft" refs

def InitialFacts.liableWhereSuccessorDoesNot (f : InitialFacts) : Guard := .all [f.claim.bound f.estate [residualId],
  .deny (f.allocationEvidence (·.successorLiableForThisExtent) "Der Nacherbe haftet in diesem Forderungsausschnitt" [residualId])]

def InitialFacts.liableBecauseInternallyAllocated (f : InitialFacts) : Guard := .all [f.claim.bound f.estate [internalId],
  f.allocationEvidence (·.allocatedToInitialBetweenBothHeirs) "Die Nachlassverbindlichkeit fällt in diesem Umfang im Innenverhältnis dem Vorerben zur Last"
    [internalId]]

def InitialFacts.liable (f : InitialFacts) : Guard := .any [f.liableWhereSuccessorDoesNot, f.liableBecauseInternallyAllocated]

def InitialFacts.balanceBound (f : InitialFacts) (b : Balance) (t : Tick) : Bool :=
  b.entry == f.claim.entry && b.debt == f.claim.debt && b.extent == f.claim.extent && b.creditor == f.claim.creditor &&
    b.assessedAt == t && f.claim.entry.atFall ≤ t && t ≤ f.estate.estate.position.asOf

def InitialFacts.mayRefuseAt (f : InitialFacts) (t : Tick) : Guard :=
  let refs := [refusalId]
  .all [f.liable,
    .deny (fact "Für genau diese Forderung haftet der bisherige Vorerbe unbeschränkt" f.unlimitedForThisClaim refs),
    match f.balance with
    | some b => if !f.balanceBound b t then gap "Rechnung ist demselben Anspruch und dem maßgeblichen Zeitpunkt der Einrede zugeordnet" refs
      else if b.completeLegalAllocationAndValuation != .yes then
        gap "Rechtliche Zuordnung und Bewertung des für den Vorerben verfügbaren Nachlassvermögens sind vollständig" refs b.completeLegalAllocationAndValuation
      else .check s!"Für den Forderungsausschnitt sind {min b.due b.availableFromShareDueToInitial} von {b.due} Einheiten verfügbar" (0 < b.uncovered)
    | none => gap "Das dem Vorerben gebührende Nachlassvermögen und seine Deckung dieses Anspruchs sind bewertet" refs]

def InitialFacts.mayRefuse (f : InitialFacts) : Guard := f.mayRefuseAt f.estate.estate.position.asOf

def InitialFacts.findings (f : InitialFacts) : List (Branch String) :=
  let outstanding := match f.balance with
    | some b => if b.completeLegalAllocationAndValuation == Evidence.yes then s!"{b.uncovered} rechtlich ermittelte Einheiten"
      else "den noch zu ermittelnden ungedeckten Teil"
    | none => "den noch zu ermittelnden ungedeckten Teil"
  [branch "2145-initial-heir-remains-liable-where-successor-does-not" f.claim.label
    "Die Haftung des Vorerben besteht im bezeichneten Umfang fort, in dem der Nacherbe für die Nachlassverbindlichkeit nicht haftet."
    [residualId] f.liableWhereSuccessorDoesNot f.estate.estate.fall,
   branch "2145-internal-allocation-preserves-initial-heir-liability" f.claim.label
    "Die im Innenverhältnis dem Vorerben zur Last fallende Verbindlichkeit trägt im bezeichneten Umfang seine verbleibende Haftung."
    [internalId] f.liableBecauseInternallyAllocated f.estate.estate.fall,
   branch "2145-limited-initial-heir-may-refuse-only-uncovered-extent" f.claim.label
    s!"Der Vorerbe kann die Berichtigung in diesem Forderungsausschnitt für {outstanding} verweigern."
    [refusalId] f.mayRefuse (some f.estate.estate.position.asOf)]

end Liability

namespace RefusalAnalogy

open EstateAdministrationConclusion.InsufficientEstate (LaterSecurity)

structure Action where
  entry : EntryKey
  debt : String
  extent : String
  creditor : String
  byInitial : String
  lodged : Observed := {}
  exactRefusalInvokedAgainstCreditor : Evidence := .unknown
  deriving Repr

structure Judgment where
  entry : EntryKey
  id : String
  debt : String
  extent : String
  debtor : String
  creditor : String
  otherCreditor : String
  final : Observed := {}
  ordersSatisfactionOfClaim : Evidence := .unknown
  addressedOtherCreditorSharesEstate : Evidence := .unknown
  deriving Repr

structure SecurityRecord where
  entry : EntryKey
  extent : String
  laterSecurity : LaterSecurity
  deriving Repr

structure Facts where
  initial : Liability.InitialFacts
  legalAnalogyForSelectedClaim : Evidence := .unknown
  exercise : Option Action := none
  security : Option SecurityRecord := none
  merger : Option Merger.Facts := none
  judgment : Option Judgment := none
  deriving Repr

def Facts.fits (f : Facts) : Guard := fact "Rechtliche Zuordnung der entsprechenden Anwendung von §§ 1990 und 1991 ist für diese Haftungsbeschränkung festgestellt"
  f.legalAnalogyForSelectedClaim [refusalAnalogyId]

def Facts.exercised (f : Facts) : Guard :=
  let d := f.initial.claim
  let e := f.initial.estate.estate
  let refs := [refusalAnalogyId, refusalRef, enforcementRef]
  .all [f.fits, match f.exercise with
    | some a => .all [.check "Ausgeübte Einrede ist genau der Verbindlichkeit, Reichweite, Nachlassstellung und dem richtigen Gläubiger zugeordnet"
        (a.entry == d.entry && a.debt == d.debt && a.extent == d.extent && a.creditor == d.creditor && a.byInitial == d.entry.initial),
      a.lodged.byTime "Einrede ist gegenüber dem Gläubiger tatsächlich erklärt" e.position.asOf refs,
      match a.lodged.time with
      | some t => f.initial.mayRefuseAt t
      | none => gap "Ausübung und Haftungsbeschränkung sind zum selben Zeitpunkt geprüft" refs,
      fact "Äußerung ist im genau geprüften Umfang eine rechtlich wirksame Ausübung dieser Einrede" a.exactRefusalInvokedAgainstCreditor refs]
    | none => gap "Tatsächliche Ausübung der Einrede gegenüber diesem Gläubiger ist festgestellt" refs]

def Facts.securityProtected (f : Facts) (s : SecurityRecord) : Guard :=
  let d := f.initial.claim
  let e := f.initial.estate.estate
  let m := e.matter
  let w := m.gift.will
  let original : EstateInterimAdministration.Estate := ⟨w.review.caseId, w.review.description, w.testator, m.gift.estate,
    m.gift.deathAt, e.position.asOf, w.review.applicableText, m.gift.deathEstablished⟩
  let claim : EstateLiabilities.Claim := ⟨⟨d.debt, m.gift.estate, e.holder, d.creditor, d.origin, d.validEstateDebtInThisExtent⟩,
    d.extent, .general, .yes⟩
  if s.entry != d.entry || s.extent != d.extent then
    gap "Sicherungsrecht ist genau dem geprüften Nachlass und dem Forderungsausschnitt zugeordnet" [refusalAnalogyId, securedRef]
  else .all [f.fits, f.initial.mayRefuse, s.laterSecurity.qualified original claim]

def Facts.relativeAfterFusion (f : Facts) (r : Merger.Facts) : Guard :=
  let d := f.initial.claim
  let e := f.initial.estate.estate
  let refs := [refusalAnalogyId, mergedRef]
  .all [f.exercised,
    .check "Rechtsverhältnis und ausgeübte Einrede gehören zur selben Forderung in genau dieser Nachlassstellung"
      (sameAssessment r.estate.estate e && r.key == d.entry && r.relationship == d.debt),
    r.originalMerger,
    fact "Für das Rechtsverhältnis besteht kein selbständiger Erlöschensgrund" r.separateGroundOfExtinctionAbsent refs,
    datedOrder r.extinguished.time (f.exercise.bind (·.lodged.time)) true "Die Ausübung folgt auf das ursprünglich festgestellte Erlöschen" refs]

def Facts.judgmentAgainstOther (f : Facts) (j : Judgment) : Guard :=
  let d := f.initial.claim
  let refs := [refusalAnalogyId, judgmentRef]
  .all [f.exercised,
    .check "Rechtskräftiges Urteil ist derselben Forderung, Reichweite und Person zugeordnet; der weitere Gläubiger ist eine andere Person"
      (j.entry == d.entry && !j.id.isEmpty && j.debt == d.debt && j.extent == d.extent &&
        j.debtor == d.entry.initial && j.creditor == d.creditor && !j.otherCreditor.isEmpty && j.otherCreditor != d.creditor),
    j.final.byTime "Verurteilung des Vorerben zur Befriedigung ist rechtskräftig" f.initial.estate.estate.position.asOf refs,
    datedOrder (some f.initial.estate.estate.matter.gift.deathAt) j.final.time false
      "Die Verurteilung als Vorerbe liegt während oder nach der Vorerbphase" refs,
    fact "Das Urteil verurteilt zur Befriedigung genau der bezeichneten Verbindlichkeit" j.ordersSatisfactionOfClaim refs,
    fact "Die weitere Person ist in derselben Nachlassstellung Gläubiger" j.addressedOtherCreditorSharesEstate refs]

def Facts.rankForProtectedClaim (f : Facts) : Guard := .all [f.exercised, f.initial.claim.origin.protectedDebt]

def Facts.findings (f : Facts) : List (Branch String) :=
  let d := f.initial.claim
  let exerciseAt := f.exercise.bind (·.lodged.time)
  [branch "2145-analogous-1990-and-1991-rules-pertain-to-qualified-limited-liability" d.label
    "Auf die so bestimmte Haftungsbeschränkung sind die Vorschriften der §§ 1990 und 1991 entsprechend anzuwenden."
    [refusalAnalogyId, refusalId] (.all [f.initial.mayRefuse, f.fits]),
   branch "2145-1990-availability-distinguished-from-actual-exercise" d.label
    "Die Einrede ist für diesen Anspruch tatsächlich wirksam ausgeübt worden."
    [refusalAnalogyId, enforcementRef] f.exercised exerciseAt,
   branch "2145-1990-remaining-fund-to-be-made-available-for-enforcement" d.entry.initial
    "Der Vorerbe hat im geprüften Ausschnitt das verfügbare Nachlassvermögen zur Befriedigung durch Zwangsvollstreckung herauszugeben."
    [refusalAnalogyId, enforcementRef] f.exercised exerciseAt,
   branch "2145-1991-responsibility-and-expense-rules-apply-after-exercise" d.entry.initial
    "Für Verantwortlichkeit und Verwendungsersatz des Vorerben gelten nach der Ausübung entsprechend §§ 1978 und 1979."
    [refusalAnalogyId, dutiesRef] f.exercised exerciseAt,
   branch "2145-1991-protected-obligation-treated-by-insolvency-ranking" d.label
    "Die bezeichnete Verpflichtung aus Pflichtteil, Vermächtnis oder Auflage ist nach ihrer Berichtigung im Insolvenzverfahren zu behandeln."
    [refusalAnalogyId, rankRef] f.rankForProtectedClaim exerciseAt] ++
  f.security.elim [] (fun s => [branch "2145-1990-lawfully-acquired-later-security-does-not-remove-defense" s.laterSecurity.object
    "Das im gesetzlichen Umfang später erworbene Sicherungsrecht schließt die Einrede des Vorerben in diesem Ausschnitt nicht aus."
    [refusalAnalogyId, securedRef] (f.securityProtected s)]) ++
  f.merger.elim [] (fun r => [branch "2145-1991-effect-of-non-extinction-for-this-creditor-after-exercise" r.relationship
    "Für die Ausübung der Einrede gilt das bezeichnete Rechtsverhältnis im Verhältnis zwischen diesem Gläubiger und Vorerben als nicht erloschen."
    [refusalAnalogyId, mergedRef] (f.relativeAfterFusion r) exerciseAt]) ++
  f.judgment.elim [] (fun j => [branch "2145-1991-final-judgment-counts-as-satisfaction-relative-to-other-creditor" j.otherCreditor
    "Gegenüber dem bezeichneten anderen Gläubiger wirkt die rechtskräftige Verurteilung wie Befriedigung."
    [refusalAnalogyId, judgmentRef] (f.judgmentAgainstOther j)
    (do let done ← j.final.time; let invoked ← exerciseAt; return max done invoked)])

end RefusalAnalogy

namespace Notification

open EstateInterimAdministration (ProbateCourt)

structure Report where
  entry : EntryKey
  id : String
  sender : String
  court : String
  received : Observed := {}
  legallyReportsExactlyThisEntry : Evidence := .unknown
  promptOnOwnLegalMeasure : Evidence := .unknown
  deriving Repr

inductive Dossier where
  | documented (report : Report)
  | noneThrough (through : Tick) (complete : Evidence)
  | unclear | disputed
  deriving Repr

structure Request where
  entry : EntryKey
  notice : String
  court : String
  applicant : String
  requested : Observed := {}
  legalInterestSubstantiated : Evidence := .unknown
  ifRequestedBeforeNoticeStillApplicable : Evidence := .unknown
  deriving Repr

structure Facts where
  estate : Transition.Facts
  key : EntryKey
  court : ProbateCourt
  initial : Dossier := .unclear
  successor : Dossier := .unclear
  request : Option Request := none
  deriving Repr

def Facts.notificationOwed (f : Facts) : Guard := .all [f.estate.transition, f.key.verified f.estate.estate [notificationId]]

def Facts.reportValid (f : Facts) (r : Report) (who : String) (refs : List String) : Guard := .all [
  f.notificationOwed, f.court.qualified refs,
  .check "Anzeige stammt von der richtigen Person und wurde genau diesem zuständigen Nachlassgericht zugeordnet"
    (r.entry == f.key && !r.id.isEmpty && r.sender == who && r.court == f.court.id),
  r.received.byTime "Das zuständige Nachlassgericht hat diese Anzeige erhalten" f.estate.estate.position.asOf refs,
  datedOrder (some f.key.atFall) r.received.time false "Die Anzeige bezieht sich auf den bereits eingetretenen Nacherbfall" refs,
  fact "Empfangene Erklärung zeigt den konkreten Nacherbfall im betroffenen Umfang rechtlich an"
    r.legallyReportsExactlyThisEntry refs]

def Dossier.selected (d : Dossier) : Option Report := match d with
  | .documented r => some r | _ => none

def Facts.reported (f : Facts) (d : Dossier) (who : String) (refs : List String) : Guard := match d with
  | .documented r => f.reportValid r who refs
  | .noneThrough through .yes => if through == f.estate.estate.position.asOf then .bottom
      else gap "Vollständiger Auskunftsbefund reicht bis zu diesem Bewertungsstichtag" refs
  | .noneThrough _ value => gap "Vollständiger Zugangsbefund ist festgestellt" refs value
  | .unclear => gap "Anzeige des bezeichneten Erben und wirksamer Zugang beim richtigen Gericht sind festgestellt" refs
  | .disputed => fact "Anzeige des bezeichneten Erben ist streitig" .disputed refs

def Facts.initialReported (f : Facts) : Guard := f.reported f.initial f.key.initial [notificationId]

def Facts.substituted (f : Facts) : Guard := f.reported f.successor f.key.successor [notificationReplacementId]

def Facts.prompt (f : Facts) : Guard := .all [f.initialReported, match f.initial.selected with
  | some r => fact "Die Anzeige des Vorerben war für diesen Fall unverzüglich" r.promptOnOwnLegalMeasure [notificationId]
  | none => gap "Rechtlich erheblicher Nachweis der unverzüglichen eigenen Anzeige liegt vor" [notificationId]]

def Facts.stillUnmet (f : Facts) : Guard := .all [f.notificationOwed, .deny f.initialReported, .deny f.substituted]

def Facts.noticeForInspection (f : Facts) (q : Request) (d : Dossier) (who : String) : Guard :=
  let refs := [inspectionId]
  match d with
  | .documented r =>
    if r.id != q.notice then gap "Die für dieses Einsichtsgesuch bezeichnete Anzeige ist in der zuständigen Akte identifiziert" refs
    else .all [f.reportValid r who refs, match r.received.time, q.requested.time with
      | some notified, some asked => if notified ≤ asked then .top else
        fact "Das frühere Einsichtsgesuch erfasst auch die später eingegangene bezeichnete Anzeige im Prüfzeitpunkt"
          q.ifRequestedBeforeNoticeStillApplicable refs
      | _, _ => gap "Die begehrte Anzeige und das Einsichtsgesuch sind zeitlich zugeordnet" refs]
  | _ => f.reported d who refs

def Facts.accessRight (f : Facts) : Guard :=
  let refs := [inspectionId]
  match f.request with
  | some q => .all [f.notificationOwed, f.court.qualified refs,
      .check "Einsichtsgesuch bestimmt die Anzeige, das Gericht und die antragstellende Person"
        (q.entry == f.key && q.court == f.court.id && !q.notice.isEmpty && !q.applicant.isEmpty),
      q.requested.byTime "Das konkrete Einsichtsgesuch liegt beim zuständigen Gericht vor" f.estate.estate.position.asOf refs,
      .any [f.noticeForInspection q f.initial f.key.initial, f.noticeForInspection q f.successor f.key.successor],
      fact "Ein rechtliches Interesse der antragstellenden Person an genau dieser Anzeige ist glaubhaft gemacht"
        q.legalInterestSubstantiated refs]
  | none => gap "Einsichtsgesuch und glaubhaft gemachtes rechtliches Interesse sind für die konkrete Anzeige festgestellt" refs

def Facts.findings (f : Facts) : List (Branch String) := [
  branch "2146-initial-heir-must-promptly-notify-probate-court-toward-estate-creditors" f.key.initial
    "Der Vorerbe schuldet den Nachlassgläubigern nach Eintritt der Nacherbfolge die unverzügliche Anzeige beim Nachlassgericht."
    [notificationId] f.notificationOwed (some f.key.atFall),
  branch "2146-qualified-own-notice-was-received" f.key.initial
    "Das Nachlassgericht hat die Anzeige des Vorerben im ausgewiesenen Umfang erhalten."
    [notificationId] f.initialReported (f.initial.selected.bind (·.received.time)),
  branch "2146-own-notice-received-without-undue-delay" f.key.initial
    "Die festgestellte eigene Anzeige wahrt die rechtlich geprüfte Unverzüglichkeitspflicht."
    [notificationId] f.prompt (f.initial.selected.bind (·.received.time)),
  branch "2146-successor-qualified-notice-replaces-initial-notice" f.key.successor
    "Die zugegangene Anzeige des Nacherben übernimmt für diesen Nacherbfall die Funktion der Anzeige des Vorerben."
    [notificationReplacementId] f.substituted (f.successor.selected.bind (·.received.time)),
  branch "2146-notification-obligation-unfulfilled-in-current-docket" f.key.initial
    "Nach dem geprüften Aktenstand steht die Anzeige im ausgewiesenen Umfang noch aus."
    [notificationId, notificationReplacementId] f.stillUnmet (some f.estate.estate.position.asOf),
  branch "2146-probate-court-must-permit-inspection-to-specific-interested-applicant" (f.request.map (·.applicant) |>.getD f.court.id)
    "Das zuständige Nachlassgericht hat der bezeichneten Person auf ihr insoweit rechtlich begründetes Gesuch Einsicht zu gestatten."
    [inspectionId] f.accessRight (some f.estate.estate.position.asOf)]

end Notification

namespace Examples

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def fixture (id description : String) (fallAt : Option Tick := some 90) : Estate :=
  let m : Matter := ⟨⟨⟨⟨id, description, 170, .yes⟩, "Testament L", "Lutz", .at 5⟩,
    "Nacherbenanordnung L", "Nachlass Lutz", 25, .yes, .yes, .unknown, .no⟩, "Erbteil L4", .yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link, "Nora", some 25, .natural .yes, .yes, none, .unclear⟩
  let event := "Eintritt des testamentarisch bestimmten Ereignisses"
  let arrangement : SuccessiveInheritance.Arrangement := ⟨m, .named "Sven" m.position .yes, .named successor,
    .specified event "Bezeichnetes Ereignis K" .yes, .other, ⟨.yes, .no, .no, .no⟩⟩
  let t : SuccessiveInheritance.TimingFacts := {
    legal := {
      arrangement := arrangement
      trigger := fallAt.map (fun date => ⟨m.link, event, "Bezeichnetes Ereignis K", .at date, .yes⟩) }
    initial := some ⟨m.link, "Sven", .at 25, .yes⟩ }
  let p : SuccessiveInheritanceContinuation.Position := ⟨t, .specified, "Nora"⟩
  let pending := if fallAt.isNone then some ⟨m.link, p.nominee, p.asOf, true, .yes⟩ else none
  ⟨⟨⟨p, pending⟩, ⟨m.link, 25, some 250, .yes⟩, .openRecord, .ruledOut .yes⟩, "Sven", if fallAt.isSome then .yes else .no⟩

private def key (e : Estate) : EntryKey := ⟨e.matter.link, e.holder, e.position.nominee, 90⟩

private def transfer (e : Estate) : Transition.Facts :=
  ⟨e, .examinedNone e.matter.link e.position.nominee e.position.asOf .yes⟩

private def asset (e : Estate) (id : String) (kind : AssetKind) (first : Tick) : Asset :=
  ⟨e.matter.link, id, "genau erfasster Teilumfang", kind, some first, .yes⟩

private def output (e : Estate) (findings : List (Branch String)) (notes : List String) : PackageCase :=
  e.matter.gift.will.review.toCase findings (notes ++ [
    "Erbenstellungen, ursprünglicher Erbfall und Eintritt der Nacherbfolge werden für dieselbe letztwillige Anordnung und denselben Ausschnitt identifiziert.",
    "Zeitmarken bezeichnen tatsächliche Ereignisse oder ausdrücklich rechtlich zugeordnete Zeitgrenzen."])

private def status (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

private def entered := transfer (fixture "T2139-title-changes-at-operative-successive-fall"
  "Der testamentarisch bestimmte Auslöser tritt t90 ein. Es liegt für diesen Nacherben bis zur Bewertung keine wirksame Ausschlagung vor.")
private def pending := transfer (fixture "T2139-first-title-continues-before-established-trigger"
  "Nach vollständiger Ereignisakte ist der testamentarische Auslöser bis zum Bewertungszeitpunkt nicht eingetreten." none)
private def fileOpen : Transition.Facts := ⟨fixture "T2139-entry-observed-with-open-election-effect"
  "Der testamentarisch bestimmte Auslöser liegt vor. Ob eine wirksame Ausschlagung im betroffenen Ausschnitt erfolgt ist, ist ungeklärt.", .unclear⟩

private abbrev ChoiceContext := InheritanceAcceptance.Context
private def choiceContext (e : Estate) : ChoiceContext :=
  let m := e.matter
  ⟨m.gift.will.review.caseId, m.gift.will.review.description, m.gift.will.testator, m.gift.estate,
    e.position.nominee, m.gift.deathAt, e.position.asOf, .yes, .yes⟩
private def election (e : Estate) (time : Tick := 52) (declaration : Tick := 51) (legal : Evidence := .yes) : Renunciation.Election :=
  let choice : InheritanceAcceptance.Ground := {
    id := "Nacherbgrund L4"
    kind := .testament
    directlyCalled := .yes
    knewDevolution := .absent
    knewBasis := .at 35
    courtNotificationOfThisDisposition := .at 42 }
  let act : InheritanceAcceptance.ActionEvent := {
    id := "Ausschlagung A"
    estate := e.matter.gift.estate
    heir := e.position.nominee
    kind := .disclaim
    declaredAt := declaration
    time := time
    scope := .specified [choice.id]
    happened := .yes
    actor := .heir
    actorAuthorized := .yes
    conditioned := .no
    fixedToTime := .no
    toProbateCourt := .yes
    form := .probateRecord
    courtRecordUnderBeurkG := .yes }
  ⟨e.matter.link, choice.id, act.id, ⟨choiceContext e, [choice], .yes, .no, [act], .yes⟩, legal⟩
private def direction (e : Estate) : Renunciation.DirectionRecord := ⟨e.matter.link, e.matter.gift.will.id, e.matter.position, .yes⟩
private def rejection :=
  let e := fixture "T2142-effective-renunciation-before-successive-trigger"
    "Nora schlägt im passenden Berufungsgrund bei t52 formgerecht aus. Das testamentarische Auslöseereignis fällt auf t90. Der Erblasser hat für die Ausschlagung keine abweichende Anordnung getroffen."
  (⟨e, some (election e), .absent (direction e)⟩ : Renunciation.Facts)
private def rejectedNominee : Transition.Facts := ⟨rejection.estate, .declared (election rejection.estate)⟩
private def alternative :=
  let e := fixture "T2142-other-testamentary-instruction-governs-after-renunciation"
    "Nach Noras wirksamer Ausschlagung ist für den ausgewiesenen Ausschnitt eine einschlägige abweichende Zuordnung durch Testament festgestellt."
  (⟨e, some (election e), .different (direction e) "Klausel über den Ersatzerben G"⟩ : Renunciation.Facts)
private def beforeOriginal :=
  let e := fixture "T2142-declaration-before-original-death-excluded"
    "Die Ausschlagungserklärung wird bei t21 vor dem ursprünglichen Erbfall t25 abgegeben und ist erst später beim Gericht erfasst."
  (⟨e, some (election e 52 21), .absent (direction e)⟩ : Renunciation.Facts)
private def unknownDirection :=
  let e := fixture "T2142-known-renunciation-and-open-other-testamentary-instruction"
    "Nora hat wirksam ausgeschlagen. Eine mögliche abweichende Anordnung ist für den geprüften Ausschnitt noch ungeklärt."
  (⟨e, some (election e), .unclear⟩ : Renunciation.Facts)
private def choiceWithNoFall :=
  let e := fixture "T2142-early-statutorily-allowed-without-actual-renunciation"
    "Der ursprüngliche Erbfall ist eingetreten. Die Nacherbfolge ist bis zur Bewertung nicht eingetreten und eine tatsächliche Ausschlagung bleibt offen." none
  (⟨e, none, .unclear⟩ : Renunciation.Facts)

private def dealing (id description : String) : ContinuingPower.Facts :=
  let e := fixture id description
  let k := key e
  let a := asset e "Nachlassgegenstand S" (.parcel "Flur A") 110
  let record := fun who => (⟨k, "Verfügung V4", 110, who, who, .yes, .no, .no, .no⟩ : ContinuingPower.Snapshot)
  ⟨transfer e, k, a, "Verfügung V4", e.holder, .at 110, .yes,
    some ⟨k, a.id, a.extent, "Verfügung V4", 80, .yes⟩, .transaction "Emre", some (record e.holder), some (record "Emre")⟩
private def goodFaith := dealing "T2140-early-power-continues-for-known-exact-prior-scope"
  "Der Vorgang fällt unter die frühere Verfügungsbefugnis. Bis t110 und zu diesem Zeitpunkt sind hinsichtlich Svens weder Kenntnis noch Kennenmüssen belegt, jeweils mit ausdrücklichem Negativbefund. Auch Emre ist beim Rechtsgeschäft ohne Kenntnis und Kennenmüssen."
private def knewBefore : ContinuingPower.Facts :=
  let f := dealing "T2140-prior-knowledge-ends-power-even-if-forgotten-by-transaction"
    "Sven hatte den Eintritt hiervon schon seit t100 gekannt. Beim späteren Geschäft wird seine gegenwärtige Erinnerung ausdrücklich verneint."
  { f with initialKnowledge := f.initialKnowledge.map (fun r => { r with earlierKnowledgeOrConstructiveKnowledge := .yes }) }
private def thirdShouldKnow : ContinuingPower.Facts :=
  let f := dealing "T2140-third-partys-constructive-knowledge-excludes-reliance"
    "Sven ist bisher und beim Vorgang ohne Kenntnis und Kennenmüssen. Emre muss den Eintritt beim Rechtsgeschäft kennen."
  { f with thirdKnowledge := f.thirdKnowledge.map (fun r => { r with mustKnowSuccessiveFall := .yes }) }
private def oldRestrictions : ContinuingPower.Facts :=
  let f := dealing "T2140-no-expansion-of-prior-disposition-scope"
    "Sven und Emre sind jeweils ohne Kenntnis und Kennenmüssen. Für gerade diese Verfügung ist eine frühere Beschränkung ausdrücklich festgestellt."
  { f with earlierScope := f.earlierScope.map (fun r => { r with beforeFallUnderAllPriorRestrictions := .no }) }
private def oldKnowledgeOpen : ContinuingPower.Facts :=
  let f := dealing "T2140-open-prior-notice-and-knowledge-history"
    "Die heutige Kenntnis und das Kennenmüssen sind verneint. Ob die Befugnis vor der Verfügung bereits wegen erlangter Kenntnis erloschen war, bleibt offen."
  { f with initialKnowledge := f.initialKnowledge.map (fun r => { r with earlierKnowledgeOrConstructiveKnowledge := .unknown }) }
private def wrongThirdTime : ContinuingPower.Facts :=
  let f := dealing "T2140-knowledge-at-a-different-act-time-does-not-control-third-party"
    "Die einzige Kenntnisakte zu Emre betrifft t115. Das Rechtsgeschäft wird bei t110 vorgenommen."
  { f with thirdKnowledge := f.thirdKnowledge.map (fun r => { r with atTime := 115, knowsSuccessiveFall := .yes }) }

private def maternity (id description : String) (other : Evidence := .no) : Maternity.Facts :=
  let e := fixture id description
  let k := key e
  ⟨e, ⟨k, "Seda", k.successor, .yes, .yes⟩, .noneThrough k "Seda" k.successor e.position.asOf .yes, .yes, other⟩
private def supportFromEstate := maternity "T2141-mother-of-expected-successive-heir-supported-from-estate"
  "Beim Nacherbfall t90 wird Noras Geburt erwartet. Seda kann sich nicht selbst unterhalten und hat weder beim Übergang noch im geprüften Zeitraum entbunden. Weitere Erben sind ausdrücklich nicht berufen."
private def supportFromShare := maternity "T2141-with-other-heirs-child-share-and-single-child-measure"
  "Seda erwartet die Geburt Noras beim Nacherbfall. Neben dem erwarteten Kind sind weitere Erben berufen. Der Unterhalt ist unter Ein-Kind-Bemessung dem betroffenen Erbteil zugeordnet." .yes
private def supportFundsOpen := maternity "T2141-funding-remains-open-with-support-ground-established"
  "Sedas Bedürftigkeit und die fortdauernde Schwangerschaft sind belegt. Die Berufung weiterer Erben ist ungeklärt." .unknown
private def delivered : Maternity.Facts :=
  let f := maternity "T2141-claim-ends-at-designated-delivery"
    "Die Geburt war beim Nacherbfall t90 zu erwarten. Die passende Entbindung erfolgte danach t125, vor der Bewertung."
  { f with delivery := .happened f.pregnancy.entry f.pregnancy.mother f.pregnancy.child (.at 125) }
private def contradictingDelivery : Maternity.Facts :=
  let f := maternity "T2141-pregnancy-assertion-conflicts-with-earlier-delivery"
    "Dass dieselbe Geburt beim Nacherbfall t90 noch erwartet gewesen sei, widerspricht der hierzu datierten tatsächlichen Entbindung t80."
  { f with delivery := .happened f.pregnancy.entry f.pregnancy.mother f.pregnancy.child (.at 80) }
private def strangerPregnancy : Maternity.Facts :=
  let f := maternity "T2141-expected-child-must-be-the-designated-successive-heir"
    "Das erwartete Kind ist nach der Geburtsakte eine andere Person als die konkret eingesetzte Nacherbin."
  { f with pregnancy := { f.pregnancy with child := "andere Person" } }

private def fusion (id description : String) (kind : Merger.Kind := .rightAndLiability) (fallAt : Option Tick := some 90) : Merger.Facts :=
  let e := fixture id description fallAt
  ⟨transfer e, key e, "Rechtsverhältnis R", "Cem", e.holder, e.holder, kind, .at 25, .yes, .yes⟩
private def debtFusion := fusion "T2143-revival-at-successive-fall-after-right-and-liability-merge"
  "Das bezeichnete Recht und seine Verbindlichkeit vereinigten sich erbfallbedingt bei t25. Ein eigener Erlöschensgrund ist ausgeschlossen. Nacherbfall ist t90."
private def burdenFusion := fusion "T2143-revival-also-applies-to-right-and-encumbrance-merge"
  "Das bestimmte Recht und seine Belastung vereinigten sich rechtlich in der Vorerbenstellung beim ursprünglichen Erbfall." .rightAndEncumbrance
private def unrelatedFusion := fusion "T2143-unrelated-extinction-does-not-revive-relationship"
  "Das bezeichnete Recht wurde aus einem anderen Rechtsgrund aufgehoben. Die Akte zum Erbfall verzeichnet keine Vereinigung der relevanten Positionen." .independentlyExtinguished
private def fusionBeforeFall := fusion "T2143-actual-extinction-is-distinct-from-future-revival"
  "Die Vereinigung beim ursprünglichen Erbfall ist bereits festgestellt. Der Nacherbfall ist bis zur Bewertung nach vollständiger Akte nicht eingetreten." .rightAndLiability none

private def claim (e : Estate) (creditor : String := "Cem") : Liability.Demand :=
  ⟨key e, "Forderung F", "Teilbetrag M", creditor, .decedent, .yes⟩
private def activeFund : Liability.SuccessorFacts :=
  let e := fixture "T2144-received-estate-property-is-liability-fund"
    "Nora erhielt nach dem Nacherbfall aus dieser Erbschaft das bezeichnete Grundstück. Die Nachlassverbindlichkeit ist im erfassten Umfang nachgewiesen."
  ⟨transfer e, claim e, .receivedProperty (asset e "Grundstück P" (.parcel "Flur A") 95) (.at 95) .yes, none, none⟩
private def activeClaim (id description : String) (againstAsSuch : Evidence) : Liability.SuccessorFacts :=
  let e := fixture id description
  let k := key e
  ⟨transfer e, claim e, .dueClaimAgainstInitial k "Anspruch H" "Teilumfang H" k.successor k.initial (.at 95) againstAsSuch, none, none⟩
private def roleClaim := activeClaim "T2144-claim-against-initial-heir-as-such-forms-part-of-fund"
  "Noras genau bezeichneter und bestehender Anspruch richtet sich gegen Sven gerade als Vorerben." .yes
private def personalClaim := activeClaim "T2144-private-claim-against-same-person-is-outside-fund"
  "Der Anspruch gegen dieselbe Person betrifft nach festgestellter Einordnung ein privates Verhältnis und Sven gerade nicht in der Vorerbenstellung." .no
private def court : EstateInterimAdministration.ProbateCourt := ⟨"Amtsgericht N", .yes⟩
private def inventoryFixture (e : Estate) (role : EstateInventory.Inventory.RecorderRole := .notary) : EstateInventory.Inventory.Facts :=
  let g := e.matter.gift
  let w := g.will
  let c : EstateInterimAdministration.Estate := ⟨w.review.caseId, w.review.description, w.testator, g.estate, g.deathAt, e.position.asOf, .yes, .yes⟩
  let m : EstateInventory.Matter := ⟨c, ⟨e.holder, .yes⟩, court, e.matter.position, .heir, .yes⟩
  let req : EstateInventory.Filing := ⟨"Antrag R", c.estate, m.share, court.id, "Cem", "Forderung F", .at 30, .yes⟩
  let j : EstateInventory.Timeline.Decision := {
    id := "Beschluss B", request := req.id, estate := c.estate, share := m.share, debtor := e.holder, court := court.id }
  let b : EstateInventory.Inventory.Book := ⟨"Inventar I", c.estate, m.share, g.deathAt, [], .yes, .yes⟩
  let filed : EstateInventory.Filing := ⟨"Einreichung E", c.estate, m.share, court.id, e.holder, b.id, .at 62, .yes⟩
  let assistance : EstateInventory.Inventory.Assistance := ⟨"Pat", b.id, role, .at 58, .yes⟩
  { timeline := ⟨m, ⟨req, "Cem", "Forderung F", .yes, .yes⟩, j, .unknown, .unknown, none, .unknown⟩,
    book := b, direct := some ⟨filed, assistance⟩, docketCompleteThroughDeadline := .yes }
private def inheritedInventory (id description : String) (role : EstateInventory.Inventory.RecorderRole := .notary) : Liability.SuccessorFacts :=
  let e := fixture id description
  ⟨transfer e, claim e, .unclear, some ⟨key e, inventoryFixture e role, .yes⟩, none⟩
private def goodInventory := inheritedInventory "T2144-initial-heirs-lawfully-prepared-inventory-benefits-successor"
  "Das Inventar des Vorerben wurde für den betroffenen Erbteil unter notarieller Mitwirkung aufgenommen und eingereicht."
private def invalidInventory := inheritedInventory "T2144-private-list-is-not-statutory-inventory"
  "Das eingereichte Verzeichnis wurde nur mit einer Privatperson aufgenommen. Ein weiterer Inventarweg ist ausdrücklich geprüft ausgeschlossen." .privatePerson
private def openLaterInventory : Liability.SuccessorFacts :=
  let f := inheritedInventory "T2144-inventory-history-only-through-deadline-leaves-later-preparation-open"
    "Das bisher vorgelegte Verzeichnis ist privat aufgenommen. Die Akte zum Zeitraum nach der früheren Inventarfrist bleibt bis zum Nacherbfall unvollständig." .privatePerson
  { f with inventory := f.inventory.map (fun i => { i with inventoryHistoryCompleteThroughFall := .unknown }) }
private def relativeRestriction (id description creditor : String) : Liability.SuccessorFacts :=
  let e := fixture id description
  let d := claim e creditor
  ⟨transfer e, d, .unclear, none, some ⟨d.entry, d.debt, d.extent, d.entry.initial, .yes, .yes⟩⟩
private def relativeWithInitial := relativeRestriction "T2144-relative-limitation-survives-unlimited-liability-toward-others"
  "Die konkrete Haftungsbeschränkung gegenüber Sven in dessen Vorerbenstellung ist geklärt. Gegenüber den übrigen Nachlassgläubigern haftet Nora unbeschränkt." "Sven"
private def relativeWithStranger := relativeRestriction "T2144-relative-limitation-cannot-be-reused-against-another-creditor"
  "Der belegte Einredebefund richtet sich gegen den Vorerben. Hier klagt jedoch ein anderer Gläubiger aus diesem Umfang." "Cem"

private def liable (id description : String) (next internal unrestricted : Evidence) (available : Nat := 40)
    (ledger : Evidence := .yes) (balanceAt : Tick := 170) : Liability.InitialFacts :=
  let e := fixture id description
  let d := claim e
  ⟨transfer e, d, some ⟨d.entry, d.debt, d.extent, d.creditor, next, internal⟩, unrestricted,
    some ⟨d.entry, d.debt, d.extent, d.creditor, balanceAt, 100, available, ledger⟩⟩
private def liableGap := liable "T2145-initial-liable-alone-for-extent-left-out-of-successor-liability"
  "Die Nachlassverbindlichkeit ist belegt. Der Nacherbe haftet für diesen Teil nicht, die Haftung des Vorerben ist beschränkt. Von 100 Einheiten sind 40 gedeckt." .no .no .no
private def liableAllocation := liable "T2145-internal-allocation-preserves-liability-even-if-successor-liable"
  "Nora haftet für den bezeichneten Forderungsausschnitt. Im Verhältnis beider Erben ist diese Verbindlichkeit nachweislich Sven zugeordnet." .yes .yes .no
private def noContinuingLiability := liable "T2145-no-continuing-duty-where-successor-fully-liable-and-no-internal-allocation"
  "Für diesen Forderungsausschnitt haftet der Nacherbe. Der Vorerbe trägt ihn auch im Innenverhältnis nicht." .yes .no .no
private def unlimitedInitial := liable "T2145-unlimited-initial-heir-cannot-refuse-uncovered-claim"
  "Sven haftet für diese Verbindlichkeit unbeschränkt. Das ihm gebührende Nachlassvermögen deckt sie nur teilweise." .no .no .yes
private def paidCoverage := liable "T2145-full-coverage-precludes-shortfall-defense"
  "Genau der geprüfte Umfang von 100 Einheiten wird von dem Sven gebührenden Teil gedeckt." .no .no .no 110
private def unclearBalance := liable "T2145-unverified-balance-amounts-do-not-determine-shortfall"
  "Die Haftung des Vorerben steht fest. Eine unvollständige Bewertung lässt offen, wieviel aus dem ihm gebührenden Nachlassvermögen verfügbar ist." .no .no .no 40 .no

private def analogy (id description : String) (exerciseAt : Tick := 111) : RefusalAnalogy.Facts :=
  let initial := liable id description .no .no .no 44 .yes exerciseAt
  let d := initial.claim
  let old := initial.estate
  let merged : Merger.Facts := ⟨old, d.entry, d.debt, d.creditor, d.entry.initial, d.entry.initial,
    .rightAndLiability, .at 25, .yes, .yes⟩
  ⟨initial, .yes, some ⟨d.entry, d.debt, d.extent, d.creditor, d.entry.initial, .at exerciseAt, .yes⟩, none,
    some merged, some ⟨d.entry, "Urteil U", d.debt, d.extent, d.entry.initial, d.creditor, "Irene", .at 82, .yes, .yes⟩⟩
private def exercised := analogy "T2145-corresponding-delivery-and-relative-effects-follow-actual-exercise"
  "Der frühere Vorerbe übt die zuvor im konkreten Umfang beurteilte Einrede t111 gegenüber dem richtigen Gläubiger aus. Erbfallbedingte Vereinigung t25, rechtskräftiges Urteil t82 und der weitere Gläubiger sind gesondert belegt."
private def notExercised : RefusalAnalogy.Facts :=
  let f := analogy "T2145-refusal-availability-does-not-prove-actual-exercise"
    "Der ungedeckte Betrag ist festgestellt. Für eine tatsächliche Geltendmachung der Beschränkung wurde keine passende Erklärung gefunden." 170
  { f with exercise := none }
private def securityTreated : RefusalAnalogy.Facts :=
  let f := analogy "T2145-qualified-arrest-mortgage-does-not-preclude-defense"
    "Der betroffene Gläubiger hat seine Hypothek nach dem ursprünglichen Erbfall im Wege der Arrestvollziehung als wirksame Sicherheit erworben. Die fortbestehende Einrede ist zum Bewertungszeitpunkt geprüft." 170
  let d := f.initial.claim
  { f with security := some ⟨d.entry, d.extent, ⟨"Sicherheit S", d.creditor, d.debt, .mortgage, .executionOfArrest, .at 78, .yes⟩⟩ }
private def protectedRank : RefusalAnalogy.Facts :=
  let f := analogy "T2145-analogous-insolvency-order-for-protected-testamentary-burden"
    "Die nachweislich ausgeübte Einrede betrifft im geprüften Umfang eine rechtlich zugeordnete Verbindlichkeit aus einem Vermächtnis."
  { f with initial := { f.initial with claim := { f.initial.claim with origin := .heirAsSuch .legacy } } }

private def notification (id description : String) : Notification.Facts :=
  let e := fixture id description
  ⟨transfer e, key e, court, .noneThrough e.position.asOf .yes, .noneThrough e.position.asOf .yes, none⟩
private def notice (f : Notification.Facts) (sender : String) (t : Tick := 100) (prompt : Evidence := .yes) : Notification.Report :=
  ⟨f.key, "Anzeige N", sender, f.court.id, .at t, .yes, prompt⟩
private def noNotice := notification "T2146-operative-fall-with-unmet-notification-obligation"
  "Nacherbfall t90 ist festgestellt. Die vollständige Gerichtsakte weist zu keiner der beiden Erbenpositionen eine Anzeige aus."
private def ownNotice : Notification.Facts :=
  let f := notification "T2146-timely-own-notice-in-proper-court"
    "Sven zeigt den Nacherbfall beim zuständigen Gericht bei t100 rechtlich unverzüglich an."
  { f with initial := .documented (notice f f.key.initial) }
private def lateOwnNotice : Notification.Facts :=
  let f := notification "T2146-actual-own-notice-does-not-prove-promptness"
    "Svens Anzeige ist bei Gericht tatsächlich eingegangen. Sie ist nach gesondertem Rechtsbefund nicht unverzüglich erfolgt."
  { f with initial := .documented (notice f f.key.initial 110 .no) }
private def substituteNotice (id description : String) : Notification.Facts :=
  let f := notification id description
  { f with successor := .documented (notice f f.key.successor) }
private def substituted := substituteNotice "T2146-successive-heirs-notice-substitutes-for-own"
  "Nora zeigt den rechtlich wirksamen Nacherbfall gegenüber dem zuständigen Gericht an. Sven hat keine eigene Anzeige erstattet."
private def inspects (id description : String) (interest : Evidence) : Notification.Facts :=
  let f := substituteNotice id description
  { f with request := some ⟨f.key, "Anzeige N", f.court.id, "Unbeteiligte Person U", .at 116, interest, .unknown⟩ }
private def interestConfirmed := inspects "T2146-any-person-with-substantiated-legal-interest-may-inspect"
  "Eine weder als Erbe noch als Gläubiger bezeichnete Person beantragt Einsicht in die konkrete zugegangene Anzeige und macht ihr rechtliches Interesse glaubhaft." .yes
private def interestUnknown := inspects "T2146-unresolved-legal-interest-keeps-inspection-open"
  "Das Einsichtsgesuch bezieht sich auf die konkrete Anzeige. Ob ein rechtliches Interesse glaubhaft gemacht worden ist, bleibt offen." .unknown
private def noticeDocketOpen : Notification.Facts :=
  let f := notification "T2146-open-notice-file-does-not-prove-absence-for-inspection"
    "Das Gesuch bezieht sich auf eine bezeichnete Anzeige. Die Akte der Nacherbin ist zu diesem Vorgang unvollständig."
  { f with successor := .unclear, request := some ⟨f.key, "Anzeige N", f.court.id, "Mia", .at 116, .yes, .unknown⟩ }

theorem successive_fall_and_disclaimer_effect_determine_relevant_change_of_title :
    status entered.transition = .yes ∧ entered.estate.fall = some 90 ∧
    status pending.transition = .no ∧ status fileOpen.transition = .unknown ∧ status rejectedNominee.transition = .no := by decide

theorem continuing_power_is_limited_by_previous_scope_and_persisting_knowledge :
    status goodFaith.powerContinues = .yes ∧ status goodFaith.thirdCanInvoke = .yes ∧
    status oldRestrictions.powerContinues = .no ∧ status knewBefore.powerContinues = .no ∧
    status knewBefore.powerEndsByKnowledge = .yes ∧ status oldKnowledgeOpen.powerContinues = .unknown := by decide

theorem successor_status_and_third_party_knowledge_are_separate_from_disposition_power :
    status thirdShouldKnow.powerContinues = .yes ∧ status thirdShouldKnow.thirdBar = .yes ∧
    status thirdShouldKnow.thirdCanInvoke = .no ∧ status wrongThirdTime.thirdCanInvoke = .unknown ∧
    status ({ goodFaith with kind := .differentDisposition .yes } : ContinuingPower.Facts).thirdCanInvoke = .no := by decide

theorem maternal_support_uses_successive_fall_expected_child_and_pre_delivery_state :
    status supportFromEstate.estateFunds = .yes ∧ status supportFromEstate.childShare = .no ∧
    status supportFromShare.childShare = .yes ∧ status supportFundsOpen.eligible = .yes ∧
    status supportFundsOpen.estateFunds = .unknown ∧ status delivered.eligible = .no ∧
    status contradictingDelivery.eligible = .disputed ∧ status strangerPregnancy.eligible = .no := by decide

theorem pre_entry_disclaimer_requires_valid_act_and_distinguishes_testamentary_alternative :
    status choiceWithNoFall.openSinceDeath = .yes ∧ status choiceWithNoFall.disclaimed = .unknown ∧
    status rejection.disclaimed = .yes ∧ (rejection.record.bind (·.action.map (·.time))) = some 52 ∧
    status rejection.initialRetains = .yes ∧ status beforeOriginal.disclaimed = .no ∧
    status alternative.initialRetains = .no ∧ status alternative.otherDirectionGoverns = .yes ∧
    status unknownDirection.disclaimed = .yes ∧ status unknownDirection.initialRetains = .unknown := by decide

theorem statutory_revival_only_for_original_merge_and_after_successive_fall :
    status debtFusion.originalMerger = .yes ∧ status debtFusion.revived = .yes ∧
    status burdenFusion.revived = .yes ∧ status unrelatedFusion.revived = .no ∧
    status fusionBeforeFall.originalMerger = .yes ∧ status fusionBeforeFall.revived = .no := by decide

theorem successor_fund_inventory_and_relative_restriction_check_individual_scopes :
    status activeFund.itemInFund = .yes ∧ status roleClaim.itemInFund = .yes ∧ status personalClaim.itemInFund = .no ∧
    status goodInventory.inventoryBenefit = .yes ∧ status invalidInventory.inventoryBenefit = .no ∧
    status openLaterInventory.inventoryBenefit = .unknown ∧
    status relativeWithInitial.limitAgainstInitial = .yes ∧
    status relativeWithInitial.keepsLimitDespiteOtherLiability = .yes ∧
    status relativeWithStranger.limitAgainstInitial = .unknown := by decide

theorem initial_liability_can_follow_either_allocation_and_refusal_targets_only_uncovered_scope :
    status liableGap.liableWhereSuccessorDoesNot = .yes ∧
    status liableAllocation.liableWhereSuccessorDoesNot = .no ∧ status liableAllocation.liableBecauseInternallyAllocated = .yes ∧
    status noContinuingLiability.liable = .no ∧ status liableGap.mayRefuse = .yes ∧
    liableGap.balance.map Liability.Balance.uncovered = some 60 ∧ status unlimitedInitial.mayRefuse = .no ∧
    status paidCoverage.mayRefuse = .no ∧ status unclearBalance.mayRefuse = .unknown := by decide

theorem actual_exercise_triggers_corresponding_limited_and_relative_creditor_effects :
    status exercised.exercised = .yes ∧ status (exercised.merger.elim Guard.bottom exercised.relativeAfterFusion) = .yes ∧
    status (exercised.judgment.elim Guard.bottom exercised.judgmentAgainstOther) = .yes ∧
    status (exercised.judgment.elim Guard.bottom (fun j => exercised.judgmentAgainstOther { j with otherCreditor := j.creditor })) = .no := by decide

theorem exercise_absence_rank_and_later_security_are_checked_separately :
    status notExercised.initial.mayRefuse = .yes ∧ status notExercised.exercised = .unknown ∧
    status (securityTreated.security.elim Guard.bottom securityTreated.securityProtected) = .yes ∧
    status (securityTreated.security.elim Guard.bottom (fun s => securityTreated.securityProtected { s with extent := "anderer Forderungsteil" })) = .unknown ∧
    status protectedRank.rankForProtectedClaim = .yes ∧ status exercised.rankForProtectedClaim = .no := by decide

theorem notification_and_inspection_depend_on_the_actual_role_and_court_file :
    status noNotice.notificationOwed = .yes ∧ status noNotice.stillUnmet = .yes ∧
    status ownNotice.prompt = .yes ∧ status lateOwnNotice.initialReported = .yes ∧ status lateOwnNotice.prompt = .no ∧
    status substituted.substituted = .yes ∧ status substituted.initialReported = .no ∧ status substituted.stillUnmet = .no ∧
    status interestConfirmed.accessRight = .yes ∧ status interestUnknown.accessRight = .unknown ∧
    status noticeDocketOpen.accessRight = .unknown := by decide

def cases : List PackageCase :=
  [entered, pending, fileOpen].map (fun f => output f.estate f.findings [
    "Der Nacherbfall und die mögliche Ausschlagungswirkung auf den bezeichneten Anfall werden getrennt geprüft."]) ++
  [goodFaith, knewBefore, thirdShouldKnow, oldRestrictions, oldKnowledgeOpen, wrongThirdTime].map (fun f => output f.estate.estate f.findings [
    "Der sachliche frühere Verfügungsumfang, eine bereits vorher erloschene Nachbefugnis und der Status des Dritten beim bezeichneten Rechtsgeschäft sind eigenständige Befunde."]) ++
  [supportFromEstate, supportFromShare, supportFundsOpen, delivered, contradictingDelivery, strangerPregnancy].map
    (fun f => output f.estate f.findings [
      "Die entsprechende Anwendung von § 1963 bezieht die Geburtserwartung auf den Nacherbfall. Bedürftigkeit, Entbindung und weitere Berufungen haben eigene Belege."]) ++
  [output rejection.estate (rejection.findings ++ rejectedNominee.findings)
    ["Ausschlagung und mögliche Folgen für den bezeichneten späteren Anfall werden in derselben Akte geprüft."]] ++
  [alternative, beforeOriginal, unknownDirection, choiceWithNoFall].map (fun f => output f.estate f.findings [
    "Die frühe Möglichkeit der Nacherbenausschlagung, die gestaltende Erklärung und eine abweichend ausgelegte Testamentanordnung haben eigene Voraussetzungen."]) ++
  [debtFusion, burdenFusion, unrelatedFusion, fusionBeforeFall].map (fun f => output f.estate.estate f.findings [
    "Das tatsächlich durch Vereinigung erloschene Rechtsverhältnis und die spätere gesetzliche Fortgeltungsfiktion sind getrennt datiert."]) ++
  [activeFund, roleClaim, personalClaim, goodInventory, invalidInventory, openLaterInventory, relativeWithInitial, relativeWithStranger].map
    (fun f => output f.estate.estate f.findings [
      "Die Haftungsmasse und das wirksam errichtete Inventar beurteilen sich nach eigenen Voraussetzungen. Eine konkret zugeordnete Beschränkung zugunsten des Nacherben gegen den Vorerben wird gesondert geprüft."]) ++
  [liableGap, liableAllocation, noContinuingLiability, unlimitedInitial, paidCoverage, unclearBalance].map (fun f => output f.estate.estate f.findings [
    "Geprüft ist ein individuell bestimmter Forderungsausschnitt und der dem Vorerben für seine Berichtigung rechtlich verbleibende Vermögensumfang."]) ++
  [exercised, notExercised, securityTreated, protectedRank].map (fun f => output f.initial.estate.estate
    (f.initial.findings ++ f.findings) ["Die Voraussetzungen der §§ 1990 und 1991 werden im zugeordneten Ausschnitt entsprechend geprüft. Eine tatsächliche Einredeausübung, rechtskräftige Verurteilung, Rang und Befriedigungsvorgang bleiben getrennt."]) ++
  [noNotice, ownNotice, lateOwnNotice, substituted, interestConfirmed, interestUnknown, noticeDocketOpen].map (fun f => output f.estate.estate f.findings [
    "Gerichtszuständigkeit, zeitlich zugeordneter Zugang, mögliche Ersetzung durch den Nacherben und glaubhaft gemachtes rechtliches Interesse sind getrennte Befunde."])

end Examples

def package : Package := ⟨"successive-inheritance-effects", "BGB §§ 2139–2146 · Eintritt und Folgen der Nacherbfolge", Examples.cases⟩

end GermanLegalLean.BGB.SuccessiveInheritanceEffects
