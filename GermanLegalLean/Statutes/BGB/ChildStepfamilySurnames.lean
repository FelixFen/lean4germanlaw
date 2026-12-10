import GermanLegalLean.Statutes.BGB.ChildSpecialSurnameBasis

namespace GermanLegalLean.BGB.ChildStepfamilySurnames

open ChildNameBasis ChildSpecialSurnameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap wellFormedName CurrentMarriage CommonNameAt)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology ordered)

abbrev commonNameSource := "bgb.1617e.1.1.1.confer-the-married-name-of-parent-and-stepparent"
abbrev doubleNameSource := "bgb.1617e.1.1.2.confer-double-name-with-the-childs-prior-birth-name"
abbrev componentSource := "bgb.1617e.1.2.apply-double-name-and-one-component-rules"
abbrev otherConsentSource := "bgb.1617e.2.1.other-parent-consent-for-name-or-joint-custody"
abbrev courtSource := "bgb.1617e.2.2.court-may-replace-consent-for-childs-welfare"
abbrev childConsentSource := "bgb.1617e.2.3.child-at-five-must-consent"
abbrev adultSource := "bgb.1617e.3.1.adult-child-may-self-incorporate-with-consent-of-both-spouses"
abbrev parentRestoreSource := "bgb.1617e.4.1.1.custodial-parent-may-restore-prior-name-after-specified-event"
abbrev selfRestoreSource := "bgb.1617e.4.1.2.adult-child-may-restore-prior-name-after-specified-event"
abbrev restoreConsentsSource := "bgb.1617e.4.2.minor-restoration-uses-consent-and-court-rules"
abbrev formSource := "bgb.1617e.5.1.name-declarations-need-public-authentication"
abbrev correspondingSource := "bgb.1617e.5.2.personal-child-action-and-own-spousal-joinder-apply"

structure Stepfamily where
  parent : String
  stepparent : String
  marriage : CurrentMarriage
  commonName : CommonNameAt
  exactSpouseIsNotAParentInThisMatter : Evidence := .unknown
  deriving Repr

def Stepfamily.applies (s : Stepfamily) (c : ChildContext) (d : NameDeclaration) (source : String) : Guard :=
  let k := s.marriage.context.marriage
  .all [
    c.scope source,
    .check "Bestimmter Elternteil und sein anderer Ehegatte bilden die beurteilte Stieffamilie"
      (c.family.containsParent s.parent && !s.stepparent.isEmpty && !c.family.containsParent s.stepparent &&
        s.parent != s.stepparent && c.family.child != s.stepparent && k.contains s.parent && k.contains s.stepparent),
    (if s.parent == c.family.firstParent then .top else c.pair source),
    fact source "Ehegatte ist rechtlich kein Elternteil dieses Kindes" s.exactSpouseIsNotAParentInThisMatter,
    .check "Die aktuell bestehende Ehe ist genau am Tag der Namenserklärung beurteilt"
      (d.act.atTime == s.marriage.atTime),
    s.marriage.applies source,s.commonName.bound s.marriage.context source d.act.atTime]

inductive Choice where
  | marriedSurname
  | doubleName (fromMarriedName fromBirthName : String) (marriedNameFirst : Bool) (expresslyWithoutHyphen : Evidence)
  deriving Repr

def Choice.source : Choice → String
  | .marriedSurname => commonNameSource
  | .doubleName .. => doubleNameSource

def Choice.components (choice : Choice) (step : Stepfamily) (before : BirthNameAt) (t : Tick) : DeterminationKind :=
  let a : NameAt := ⟨step.parent,t,step.commonName.id,step.commonName.name,.yes⟩
  match choice with
  | .marriedSurname => .wholeOrSubset a .whole
  | .doubleName first second order without =>
    .combined a before.evidence first second order without

structure EntryKey where
  family : Family
  parent : String
  stepparent : String
  marriage : String
  household : Option String
  originalDeclaration : String
  deriving BEq, Repr

structure Entry where
  key : EntryKey
  effect : Occurrence
  previousBirthName : RecordedFamilyName
  grantedBirthName : RecordedFamilyName
  deriving Repr

structure MinorInsertion where
  stepfamily : Stepfamily
  previousName : BirthNameAt
  choice : Choice
  filed : NameDeclaration
  effect : EffectPoint
  custody : CustodyReview
  household : HouseholdAdmission
  child : ChildParticipation
  otherParent : OtherParentReview
  deriving Repr

def MinorInsertion.applies (s : MinorInsertion) (c : ChildContext) : Guard :=
  let source := s.choice.source
  let parent := s.stepfamily.parent
  let spouses := [parent,s.stepfamily.stepparent]
  let t := s.filed.act.atTime
  .all [
    s.stepfamily.applies c s.filed source,s.previousName.matches c t source,
    s.filed.scope c spouses source,s.filed.authenticated formSource,s.effect.check s.filed c source,
    s.custody.heldBy c t parent source,declaredAge s.child s.filed c false source,
    s.household.applies c spouses s.filed source,
    (s.choice.components s.stepfamily s.previousName t).legalComponents parent c.family.child t componentSource,
    declaredChildConsent s.child s.filed c s.effect .always childConsentSource,
    s.otherParent.permits c parent s.filed s.custody s.effect .always
      (match s.otherParent.consent with | .replacedByCourt .. => courtSource | _ => otherConsentSource) (some s.child)]

def MinorInsertion.name (s : MinorInsertion) (c : ChildContext) : Datum RecordedFamilyName :=
  result (s.applies c) (s.choice.components s.stepfamily s.previousName s.filed.act.atTime).name

def MinorInsertion.entry (s : MinorInsertion) (c : ChildContext) : Option Entry :=
  (s.name c).value?.map fun n =>
    ⟨⟨c.family,s.stepfamily.parent,s.stepfamily.stepparent,s.stepfamily.marriage.context.marriage.marriage,
      some s.household.household,s.filed.act.name⟩,s.effect.event,s.previousName.evidence.name,n⟩

structure AdultInsertion where
  stepfamily : Stepfamily
  previousName : BirthNameAt
  choice : Choice
  filed : NameDeclaration
  effect : EffectPoint
  adult : ChildParticipation
  parentConsent : ParentPermission
  stepparentConsent : ParentPermission
  household : Option HouseholdAdmission := none
  deriving Repr

def AdultInsertion.applies (s : AdultInsertion) (c : ChildContext) : Guard :=
  let source := adultSource
  let t := s.filed.act.atTime
  .all [
    s.stepfamily.applies c s.filed source,s.previousName.matches c t source,
    s.filed.scope c [c.family.child] source,s.filed.authenticated formSource,s.effect.check s.filed c source,
    declaredAge s.adult s.filed c true source,
    (s.choice.components s.stepfamily s.previousName t).legalComponents s.stepfamily.parent c.family.child t componentSource,
    permission s.parentConsent s.stepfamily.parent s.filed c s.effect .always false source,
    permission s.stepparentConsent s.stepfamily.stepparent s.filed c s.effect .always false source]

def AdultInsertion.name (s : AdultInsertion) (c : ChildContext) : Datum RecordedFamilyName :=
  result (s.applies c) (s.choice.components s.stepfamily s.previousName s.filed.act.atTime).name

def AdultInsertion.entry (s : AdultInsertion) (c : ChildContext) : Option Entry :=
  (s.name c).value?.map fun n =>
    let household := s.household.filter fun file =>
      (file.applies c [s.stepfamily.parent,s.stepfamily.stepparent] s.filed adultSource).established
    ⟨⟨c.family,s.stepfamily.parent,s.stepfamily.stepparent,s.stepfamily.marriage.context.marriage.marriage,
      household.map (·.household),s.filed.act.name⟩,s.effect.event,s.previousName.evidence.name,n⟩

inductive LegacyBasis where | bgb1618BeforeMay2025 | bgb1706BeforeJuly1970 | gdr65BeforeOctober1990
  deriving BEq, Repr

structure EarlierInsertion where
  entry : Entry
  provision : LegacyBasis
  wasEffectiveUnderTheIdentifiedEarlierTextBeforeCutoff : Evidence := .unknown
  retainedProvidedRecordOfTheOriginalAndGrantedNames : Evidence := .unknown
  deriving Repr

def EarlierInsertion.applies (e : EarlierInsertion) (c : ChildContext) (source : String) : Guard :=
  let pinpoint := match e.provision with
    | .bgb1618BeforeMay2025 => "§ 1618 BGB a. F. vor dem 1. Mai 2025"
    | .bgb1706BeforeJuly1970 => "§ 1706 BGB a. F. vor dem 1. Juli 1970"
    | .gdr65BeforeOctober1990 => "§ 65 FGB DDR vor dem 2. Oktober 1990"
  .all [
    .check "Alt-Einbenennung, Kind und frühere Stiefehe sind rechtlich zugeordnet"
      (c.family == e.entry.key.family && c.family.containsParent e.entry.key.parent &&
       !e.entry.key.marriage.isEmpty && !e.entry.key.stepparent.isEmpty &&
       e.entry.key.stepparent != e.entry.key.parent && !e.entry.key.originalDeclaration.isEmpty &&
       !e.entry.effect.name.isEmpty && wellFormedName e.entry.previousBirthName && wellFormedName e.entry.grantedBirthName),
    e.entry.effect.observed c.assessedAt "Die konkret bezeichnete frühere Einbenennung ist belegt" [source],
    confirmedAfterBirth c e.entry.effect source,
    fact source ("Die wirksame Einbenennung erfüllt die konkret anwendbare Altvorschrift vor ihrem Stichtag · " ++ pinpoint)
      e.wasEffectiveUnderTheIdentifiedEarlierTextBeforeCutoff,
    fact source "Der historische Ausgangsname und die zugeordnete Änderung sind der Urkunde eindeutig zu entnehmen"
      e.retainedProvidedRecordOfTheOriginalAndGrantedNames]

inductive Origin where
  | ordinaryMinor (before : MinorInsertion)
  | ordinaryAdult (before : AdultInsertion)
  | transitional (before : EarlierInsertion)
  deriving Repr

def Origin.qualification (o : Origin) (c : ChildContext) (source : String) : Guard :=
  match o with
  | .ordinaryMinor e => e.applies c
  | .ordinaryAdult e => e.applies c
  | .transitional e => e.applies c source

def Origin.entry (o : Origin) (c : ChildContext) (source : String) : Option Entry :=
  match o with
  | .ordinaryMinor e => e.entry c
  | .ordinaryAdult e => e.entry c
  | .transitional e => if (e.applies c source).established then some e.entry else none

structure SubsequentHousehold where
  original : EntryKey
  household : String
  admitted : Occurrence
  sameStepparentsCommonHouseholdForThisChild : Evidence := .unknown
  admissionAfterInsertionAtSharedTick : Evidence := .unknown
  beforeExitAtSharedTick : Evidence := .unknown
  deriving Repr

def SubsequentHousehold.matches (h : SubsequentHousehold) (e : Entry) (household : String) (departed : Occurrence)
    (c : ChildContext) (source : String) : Guard :=
  if h.original != e.key || h.household != household || h.household.isEmpty then
    gap source "Späterer Haushalt ist der ursprünglichen Einbenennung und derselben Stiefehe zuzuordnen"
  else .all [
    .check "Späterer Eintritt ist als eigener Vorgang bestimmt" !h.admitted.name.isEmpty,
    h.admitted.observed c.assessedAt "Kind wurde später in den gemeinsamen Haushalt aufgenommen" [source],
    fact source "Zugeordneter späterer Haushalt war der gemeinsame Haushalt desselben Elternteils und Ehegatten"
      h.sameStepparentsCommonHouseholdForThisChild,
    ordered source "Aufnahme in den späteren Haushalt folgte auf die wirksame Einbenennung"
      e.effect h.admitted h.admissionAfterInsertionAtSharedTick,
    ordered source "Die Aufnahme in den konkreten Haushalt liegt vor dessen Verlassen"
      h.admitted departed h.beforeExitAtSharedTick,
    chronology source [e.effect,h.admitted,departed]]

inductive Trigger where
  | marriageEnded (marriage : String) (event : Occurrence) (legallyEffectiveForThisMarriage : Evidence)
      (beforeDeclarationAtSharedTick : Evidence := .unknown)
  | childLeftHousehold (household : String) (event : Occurrence) (reallyLeftThisCommonHousehold : Evidence)
      (beforeDeclarationAtSharedTick : Evidence := .unknown) (subsequent : Option SubsequentHousehold := none)
  deriving Repr

def Trigger.applies (trigger : Trigger) (e : Entry) (c : ChildContext) (d : NameDeclaration) (source : String) : Guard :=
  let check := fun (event : Occurrence) (specified earlier : Evidence) =>
    .all [
      event.observed c.assessedAt "Der konkrete nachfolgende Rückbenennungsgrund ist belegt" [source],
      fact source "Das zugeordnete Ereignis erfüllt den konkreten Rückbenennungsgrund" specified,
      ordered source "Die Auflösung oder das Ausscheiden folgt auf diese wirksame Einbenennung"
        e.effect event .unknown,
      ordered source "Der Rückbenennungsgrund liegt vor der einschlägigen Erklärung" event d.act earlier,
      chronology source [e.effect,event,d.act,d.received]]
  match trigger with
  | .marriageEnded marriage event effective atShared =>
    .all [.check "Aufgelöst wurde die Ehe, in der die Einbenennung erfolgt war" (e.key.marriage == marriage),check event effective atShared]
  | .childLeftHousehold household event left atShared subsequent =>
    let initial := if !household.isEmpty && e.key.household == some household then .top else .bottom
    let afterward := match subsequent with
      | some h => h.matches e household event c source
      | none => gap source "Zugeordneter späterer Eintritt in den gemeinsamen Haushalt derselben Stiefehe"
    .all [.any [initial,afterward],check event left atShared]

inductive RestoreBy where
  | parent (actor : String) (custody : CustodyReview) (other : OtherParentReview)
  | adult
  deriving Repr

def RestoreBy.source : RestoreBy → String
  | .parent .. => parentRestoreSource
  | .adult => selfRestoreSource

structure Restoration where
  original : Origin
  legalTrigger : Trigger
  before : BirthNameAt
  filed : NameDeclaration
  effect : EffectPoint
  byActor : RestoreBy
  ageAndParticipation : ChildParticipation
  deriving Repr

def Restoration.applies (r : Restoration) (c : ChildContext) : Guard :=
  let source := r.byActor.source
  match r.original.entry c source with
  | none =>
    let identified := r.original.qualification c source
    .all [gap source "Frühere rechtlich wirksame Einbenennung und ihr ursprünglicher Namensbestand",
      if identified.gaps.any (fun premise => premise.evidence == Evidence.disputed) then
        fact source "Die Tatsachen der konkret behaupteten früheren Einbenennung sind widersprüchlich" .disputed
      else .top]
  | some e => .all [
      r.legalTrigger.applies e c r.filed source,
      r.before.matches c r.filed.act.atTime source,
      .check "Die Rückbenennung betrifft den heute tatsächlich geführten Namen aus derselben Einbenennung"
        (ChildNameChanges.sameName e.grantedBirthName r.before.evidence.name),
      r.effect.check r.filed c source,r.filed.authenticated formSource,
      match r.byActor with
      | .adult => .all [declaredAge r.ageAndParticipation r.filed c true source,r.filed.scope c [c.family.child] source]
      | .parent actor custody other => .all [
          declaredAge r.ageAndParticipation r.filed c false source,r.filed.scope c [actor] source,
          custody.heldBy c r.filed.act.atTime actor source,
          declaredChildConsent r.ageAndParticipation r.filed c r.effect .always restoreConsentsSource,
          other.permits c actor r.filed custody r.effect .always restoreConsentsSource (some r.ageAndParticipation)]]

def Restoration.name (r : Restoration) (c : ChildContext) : Datum RecordedFamilyName :=
  let name := r.original.entry c r.byActor.source |>.map (·.previousBirthName)
  result (r.applies c) (name.elim .unknown .found)

def correspondingToOwnMarriedName (before : RecordedFamilyName) (name : Datum RecordedFamilyName) (change : EffectPoint)
    (c : ChildContext) (file : ChildNameChanges.ChildsMarriedName) : Guard :=
  name.checked "Änderung eines bestimmten Geburtsnamens liegt im geprüften Verfahren vor" [correspondingSource] fun chosen =>
    .all [
      .check "Eigener Ehename folgt genau der konkret geprüften Änderung des Geburtsnamens"
        (change.event.name == file.nameChange.name && change.event.atTime == file.nameChange.atTime &&
         ChildNameChanges.sameName before file.formerBirthName.name &&
         ChildNameChanges.sameName chosen file.resultingBirthName.name),
      file.extends c]

end GermanLegalLean.BGB.ChildStepfamilySurnames
