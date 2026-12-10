import GermanLegalLean.Statutes.HGB.CommercialRegisterAccess

namespace GermanLegalLean.HGB.CommercialRegisterPublication

open BGB.AvoidanceGrounds (Moment Observation)
open CompanyRegister (Assessment)

abbrev publicEffectSource := "hgb.10.1.1.publication-through-first-retrievability"
abbrev commonSystemSource := "hgb.10.1.2.joint-system-and-processing-arrangements"
abbrev promptProvisionSource := "hgb.10.2.1.prompt-provision"
abbrev noticeSource := "hgb.10.3.1.additional-register-notices"
abbrev presumptionSource := "hgb.10.4.1.presumed-publication-at-day-end"
abbrev earlierSource := "hgb.10.4.2.1.proven-earlier-retrievability"
abbrev laterSource := "hgb.10.4.2.2.proven-later-first-retrievability"

def dirugStart : Moment := ⟨date("2022-08-01"),0⟩

structure Channel where
  assessment : Assessment
  register : CommercialRegister.Assessment
  system : String
  designatedUnderSection9 : Evidence := .unknown
  deriving Repr

def Channel.designated (c : Channel) (source : String) : Guard := .all [
  c.assessment.scope source,
  .check "Die elektronische Bekanntmachungsregel des DiRUG gilt am Prüfzeitpunkt"
    (dirugStart.noLaterThan c.assessment.asOf),
  c.register.officialElectronicRegister,
  .check "Das elektronische Informations- und Kommunikationssystem ist bezeichnet" (!c.system.isEmpty),
  .fact "Das System ist für dieses Handelsregister nach § 9 Abs. 1 bestimmt"
    c.designatedUnderSection9 [source]]

inductive JointArrangement where
  | system (rule : CommercialRegisterAccess.JointSystem)
  | processing (rule : CommercialRegisterAccess.ProcessingAgreement)
  deriving Repr

def JointArrangement.corresponds (r : JointArrangement) (coversPublication : Evidence) : Guard := .all [
  .fact "Die gemeinsame Anordnung oder Vereinbarung erfasst genau die Registerbekanntmachung oder ihre Abwicklung"
    coversPublication [commonSystemSource],
  match r with
  | .system selected => selected.allowed
  | .processing agreement => agreement.allowed]

structure Notice where
  channel : Channel
  id : String
  issuerCourt : String
  issued : Observation
  legalGroundPrescribed : Evidence := .unknown
  concernsOtherOrAdditionalFacts : Evidence := .unknown
  deriving Repr

def Notice.authorised (n : Notice) : Guard := .all [
  n.channel.designated noticeSource,
  .check "Bekanntmachung betrifft einen festgelegten Inhalt und das zuständige Registergericht"
    (!n.id.isEmpty && n.issuerCourt == n.channel.register.collection.keeper),
  .fact "Der Fall ist gesetzlich für eine Registerbekanntmachung bestimmt"
    n.legalGroundPrescribed [noticeSource],
  .fact "Bekanntgemacht werden sonstige oder zusätzliche Tatsachen"
    n.concernsOtherOrAdditionalFacts [noticeSource]]

inductive PublishedItem where
  | entry (actualEntry : CommercialRegisterEntry.EntryAssessment)
  | notice (courtNotice : Notice)
  deriving Repr

def PublishedItem.channelIdentity : PublishedItem → String
  | .entry e => e.register.collection.id
  | .notice n => n.channel.register.collection.id

def PublishedItem.identifier : PublishedItem → String
  | .entry e => e.entry
  | .notice n => n.id

def PublishedItem.origin : PublishedItem → Option Moment
  | .entry e => e.effectiveMoment
  | .notice n => n.issued.when?

def PublishedItem.recognised (item : PublishedItem) (c : Channel) : Guard := .all [
  c.designated publicEffectSource,
  .check "Eintragung oder Registerbekanntmachung gehört zu diesem Register"
    (item.channelIdentity == c.register.collection.id && !item.identifier.isEmpty),
  match item with
  | .entry e => .all [
    e.effect,
    match item.origin with
    | some atTime => .check "Die wirksame Eintragung liegt im Geltungszeitraum bis zum Prüfzeitpunkt"
        (dirugStart.noLaterThan atTime && atTime.noLaterThan c.assessment.asOf)
    | none => .fact "Wirksamkeitszeitpunkt der Eintragung" .unknown [publicEffectSource]]
  | .notice n => .all [
    .check "Registerbekanntmachung ist dem bezeichneten Abrufsystem zugeordnet" (n.channel.system == c.system),
    n.authorised,
    n.issued.seen c.assessment.asOf "Die gerichtliche Bekanntmachung trägt den bezeichneten Zeitpunkt"
      [publicEffectSource],
    match item.origin with
    | some atTime => .check "Der Tag der Registerbekanntmachung liegt im Geltungszeitraum des DiRUG"
        (dirugStart.noLaterThan atTime)
    | none => .fact "Tag der Registerbekanntmachung" .unknown [publicEffectSource]]]

structure RetrievalObservation where
  registerId : String
  itemId : String
  systemId : String
  retrieved : Observation
  knownAvailable : Evidence := .unknown
  verifiedFirstAvailable : Evidence := .unknown
  deriving Repr

inductive ProofState where
  | noContraryEvidence | recorded (event : RetrievalObservation) | unresolved
  deriving Repr

structure Publication where
  channel : Channel
  item : PublishedItem
  proof : ProofState
  deriving Repr

def Publication.nominalDayEnd (p : Publication) : Option Moment := p.item.origin.map fun start =>
  ⟨start.day.addDays 1,0⟩

def Publication.verifiedAccess (p : Publication) (event : RetrievalObservation) (source : String) : Guard := .all [
  .check "Nachweis gehört zu genau dieser Unterlage im dafür bestimmten System"
    (event.registerId == p.channel.register.collection.id &&
      event.itemId == p.item.identifier && event.systemId == p.channel.system),
  event.retrieved.seen p.channel.assessment.asOf "Belegter Zeitpunkt der Abrufmöglichkeit" [source],
  .fact "Die konkrete Information war im maßgeblichen System abrufbar" event.knownAvailable [source],
  match p.item.origin, event.retrieved.when? with
  | some origin, some whenAvailable =>
    .check "Der maßgebliche Registervorgang lag bereits vor" (origin.noLaterThan whenAvailable)
  | _, _ => .fact "Zeitverhältnis zwischen Registervorgang und Abrufmöglichkeit" .unknown [source]]

def Publication.firstAvailability (p : Publication) : Guard := .all [
  p.item.recognised p.channel,
  match p.proof with
  | .recorded event => .all [
    p.verifiedAccess event publicEffectSource,
    .fact "Genau dieser Zeitpunkt ist als erstmalige Abrufbarkeit belegt"
      event.verifiedFirstAvailable [publicEffectSource]]
  | _ => .fact "Zeitpunkt der tatsächlichen erstmaligen Abrufbarkeit" .unknown [publicEffectSource]]

def Publication.direction
    (p : Publication) (earlier : Bool) (source : String) : Guard :=
  match p.proof, p.nominalDayEnd with
  | .noContraryEvidence, _ => .bottom
  | .recorded event, some boundary => .all [
    p.verifiedAccess event source,
    match event.retrieved.when? with
    | some found =>
      if earlier then .check "Abruf war bereits vor Tagesablauf möglich" (!boundary.noLaterThan found)
      else .all [
        .check "Nachgewiesener Zeitpunkt liegt nach dem Tagesablauf" (!found.noLaterThan boundary),
        .fact "Frühere Abrufbarkeit ist ausgeschlossen und erstmalige Abrufbarkeit belegt"
          event.verifiedFirstAvailable [source]]
    | none => .fact "Zeitlicher Nachweis zur Abrufbarkeit der konkreten Information" .unknown [source]]
  | _, _ => .fact "Beweisbefund zu einer abweichenden Bekanntmachung" .unknown [source]

def Publication.earlier (p : Publication) : Guard :=
  .all [p.item.recognised p.channel,p.direction true earlierSource]

def Publication.later (p : Publication) : Guard :=
  .all [p.item.recognised p.channel,p.direction false laterSource]

def Publication.presumedAtEnd (p : Publication) : Guard := .all [
  p.item.recognised p.channel,
  match p.nominalDayEnd with
  | some boundary => .check "Ablauf des bezeichneten Registertages ist am Prüfzeitpunkt erreicht"
      (boundary.noLaterThan p.channel.assessment.asOf)
  | none => .fact "Tag der Eintragung oder Bekanntmachung" .unknown [presumptionSource],
  .deny (p.direction true earlierSource),
  .deny (p.direction false laterSource)]

def Publication.legallyEstablishedAt (p : Publication) : Option Moment :=
  if p.earlier.established || p.later.established then
    match p.proof with
    | .recorded event => event.retrieved.when?
    | _ => none
  else if p.presumedAtEnd.established then p.nominalDayEnd else none

inductive DisclosureMaterial where
  | registerEntry
  | filedDocument (submitted : Observation) (unrestrictedInspection : Evidence)
  | other
  deriving Repr

structure Provision where
  channel : Channel
  entry : CommercialRegisterEntry.EntryAssessment
  subjectId : String
  material : DisclosureMaterial
  linkedToEntry : Evidence := .unknown
  provided : Observation := .unknown
  withoutCulpableDelay : Evidence := .unknown
  deriving Repr

def Provision.required (p : Provision) : Guard := .all [
  (PublishedItem.entry p.entry).recognised p.channel,
  .check "Bereitzustellende Eintragung oder Unterlage ist bezeichnet" (!p.subjectId.isEmpty),
  .fact "Bereitstellung betrifft dieselbe Eintragung und dasselbe Registerblatt" p.linkedToEntry [promptProvisionSource],
  match p.material with
  | .registerEntry => .check "Bezeichnete Eintragung ist die geprüfte Registereintragung" (p.subjectId == p.entry.entry)
  | .filedDocument submitted unrestricted => .all [
    submitted.seen p.channel.assessment.asOf "Dokument wurde zum Handelsregister eingereicht" [promptProvisionSource],
    .fact "Eingereichtes Dokument unterliegt nach § 9 der unbeschränkten Einsicht" unrestricted [promptProvisionSource]]
  | .other => .bottom]

def Provision.timely (p : Provision) : Guard := .all [
  p.required,
  p.provided.seen p.channel.assessment.asOf "Dieselbe Information wurde im bestimmten System zum Abruf bereitgestellt"
    [promptProvisionSource],
  match (PublishedItem.entry p.entry).origin, p.provided.when? with
  | some registered, some madeAvailable =>
    .check "Abrufbereitstellung erfolgt nach wirksamer Eintragung" (registered.noLaterThan madeAvailable)
  | _, _ => .fact "Zeitverhältnis zwischen Eintragung und Abrufbereitstellung" .unknown [promptProvisionSource],
  .fact "Unverzüglichkeit der Bereitstellung ist im konkreten Fall belegt" p.withoutCulpableDelay [promptProvisionSource]]

end GermanLegalLean.HGB.CommercialRegisterPublication
