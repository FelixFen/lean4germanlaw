import GermanLegalLean.Statutes.BGB.ChildNameChanges

namespace GermanLegalLean.BGB.ChildNameTraditions

open ChildNameBasis ChildBirthNames ChildNameChanges
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap wellFormedName)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev frisianSingleSource := "bgb.1617g.1.1.1.frisian_name_from_a_parents_given_name"
abbrev frisianDoubleSource := "bgb.1617g.1.1.2.frisian_double_name_without_hyphen"
abbrev frisianMarriedSource := "bgb.1617g.2.1.qualified_renaming_when_child_has_parents_married_name"
abbrev frisianOtherConsentSource := "bgb.1617g.2.2.if_one_parent_acts_other_parent_must_consent"
abbrev frisianChildConsentSource := "bgb.1617g.2.3.child_from_five_must_consent"
abbrev frisianChildFormSource := "bgb.1617g.2.4.corresponding_personal_and_certification_rules"
abbrev frisianDerivedConsentSource := "bgb.1617g.3.1.consent_of_other_parent_for_name_derived_from_their_given_name"
abbrev frisianPaternitySource := "bgb.1617g.3.2.corresponding_change_after_final_exclusion_of_paternity"
abbrev frisianLaterChangeSource := "bgb.1617g.4.1.corresponding_child_joinder_after_parents_given_name_changes"
abbrev frisianGenderSource := "bgb.1617g.5.1.corresponding_gender_specific_ending_rule"
abbrev danishDoubleSource := "bgb.1617h.1.1.1.danish_double_name_relative_first_parent_second_without_hyphen"
abbrev danishSecondSource := "bgb.1617h.1.1.2.danish_parent_name_second"
abbrev danishComponentSource := "bgb.1617h.1.2.only_one_component_per_contributor"
abbrev danishMarriedSource := "bgb.1617h.2.1.prepend_close_relatives_surname_to_the_married_name_birth_name"
abbrev danishParentalSource := "bgb.1617h.2.2.corresponding_parent_and_child_requirements"
abbrev danishRelativeSource := "bgb.1617h.3.1.close_relative_consents_unless_deceased"
abbrev danishRelativeFormSource := "bgb.1617h.3.2.relatives_consent_requires_registry_and_authentication"

inductive TraditionOrigin where
  | marriedName (marriedAtBirth : ParentsCommonName) (currentBirthName : NameAt)
  | jointWithoutCommonName (parents : ParentsCommonName) (birthRecord : BirthRecording) (lastTimelyDay : Datum Tick)
  | soleWithoutCommonName (original : PriorSoleName) (parents : ParentsCommonName) (birthRecord : BirthRecording)
  | laterJoint (jointlyEstablished : Occurrence) (alreadyHadBirthName : Evidence) (parents : ParentsCommonName)
      (birthRecord : BirthRecording)
  deriving Repr

structure TraditionAuthority where
  origin : TraditionOrigin
  filing : NameDeclaration
  custody : CustodyReview
  soleActor : Option String
  child : ChildParticipation
  otherParent : Option String
  otherParentConsent : ParentPermission
  groupMembership : Evidence := .unknown
  deriving Repr

def TraditionAuthority.olderChildConsent (authority : TraditionAuthority) (context : ChildContext)
    (source : String) : Guard := authority.child.requireFromFive authority.filing context true source

def TraditionAuthority.otherConsent (authority : TraditionAuthority) (context : ChildContext)
    (source : String) (waivedAtDeath : Bool := false) : Guard :=
  match authority.otherParent,authority.soleActor with
  | some parent,some actor => .all [
    .check "Einwilligende Person ist der andere rechtliche Elternteil"
      (parent != actor && context.family.containsParent parent),
    context.confirmedParent parent source,
    authority.otherParentConsent.satisfied parent authority.filing context waivedAtDeath false source]
  | none,some _ => if context.family.secondParent.isNone && context.secondIsLegalParent == .no then .top
    else gap source "Andere Person mit rechtlicher Elternstellung und deren erforderliche Einwilligung"
  | _,none => .top

def TraditionAuthority.currentAuthority (authority : TraditionAuthority) (context : ChildContext) (source : String) : Guard :=
  let t := authority.filing.act.atTime
  match authority.soleActor with
  | none => .all [authority.custody.joint context t source,
    authority.filing.scope context context.family.parents source]
  | some actor => .all [authority.custody.sole context t actor source,
    authority.filing.scope context [actor] source]

def TraditionAuthority.permits (authority : TraditionAuthority) (context : ChildContext) (source : String) : Guard :=
  let t := authority.filing.act.atTime
  .all [authority.currentAuthority context source,
    authority.child.bound authority.filing.act context source,
    authority.child.completedYearsDetermined.checked "Rechtlich ermitteltes vollendetes Alter desselben Kindes bei dieser Namenserklärung"
      [source] (fun age => .check "Die konkret bezeichnete Person ist minderjährig" (age < 18)),
    fact source "Für die konkrete Namenswahl maßgebliche Zugehörigkeit zur bezeichneten Minderheit ist festgestellt"
      authority.groupMembership,
    match authority.origin with
    | .marriedName parents current => .all [
      current.matching context.family.child t source,
      (inheritedMarriedName context parents).checked "Der bisherige Geburtsname beruht auf dem Ehenamen nach § 1616"
        [source] (fun inherited => .check "Der geprüfte Name nach § 1616 ist derselbe wie der aktuell geführte"
          (sameName inherited current.name)),
      authority.filing.authenticated source,
      authority.otherConsent context frisianOtherConsentSource,
      authority.olderChildConsent context frisianChildFormSource]
    | .jointWithoutCommonName parents recording lastDay => .all [
      .check "Erklärung wird gemeinschaftlich abgegeben" authority.soleActor.isNone,
      parents.absence context t source,recording.formWhenNeeded authority.filing context source,
      lastDay.checked "Für die Erstbestimmung geltendes Ende der Monatsfrist nach § 1617 Abs. 4" [monthSource] fun last =>
        .check "Die ergänzende Namenswahl wurde innerhalb dieses Weges rechtzeitig erklärt"
          (context.birth.atTime ≤ last && authority.filing.received.atTime ≤ last)]
    | .soleWithoutCommonName prior parents recording => .all [
      .check "Rechtsweg betrifft den allein sorgeberechtigten Elternteil, von dem der bisherige Name stammt"
        (authority.soleActor == some prior.parent),
      parents.absence context t source,
      (prior.name context).checked "Geburtsname aus dem konkret bezeichneten Alleinsorgeweg" [source] (fun _ => .top),
      recording.formWhenNeeded authority.filing context source,
      authority.olderChildConsent context soleConsentSource]
    | .laterJoint established earlier parents recording => .all [
      .check "Beide Eltern erklären nach der konkret begründeten späteren gemeinsamen Sorge"
        (authority.soleActor.isNone && !established.name.isEmpty && established.atTime ≤ t),
      established.observed context.assessedAt "Begründung späterer gemeinsamer Sorge" [laterCustodySource],
      fact laterCustodySource "Zum Zeitpunkt der neu begründeten gemeinsamen Sorge wurde bereits ein Geburtsname geführt" earlier,
      parents.absence context t source,recording.formWhenNeeded authority.filing context source,
      authority.olderChildConsent context laterAssentSource]]

structure Patronymic where
  contributingParent : String
  givenName : String
  registeredAt : Tick
  givenNameOfThisParentConfirmed : Evidence := .unknown
  derivedName : String
  traditionalDerivation : Evidence := .unknown
  deriving Repr

def Patronymic.legal (p : Patronymic) (context : ChildContext) (declarationAt : Tick) : Guard := .all [
  context.confirmedParent p.contributingParent frisianSingleSource,
  .check "Konkreter Vorname und daraus gebildeter Name betreffen einen der rechtlichen Elternteile"
    (context.family.containsParent p.contributingParent && !p.givenName.isEmpty && !p.derivedName.isEmpty && p.registeredAt == declarationAt),
  fact frisianSingleSource "Der bezeichnete Vorname ist für genau diesen Elternteil zum maßgeblichen Zeitpunkt nachgewiesen"
    p.givenNameOfThisParentConfirmed,
  fact frisianSingleSource "Der bestimmte Name ist nach frisischer Tradition gerade von diesem Vornamen abgeleitet"
    p.traditionalDerivation]

inductive FrisianChoice where
  | derivedOnly
  | withParentSurname (surname : NameAt) (component : String) (derivedNameFirst : Bool)
  deriving Repr

structure FrisianBirthName where
  basis : TraditionAuthority
  derived : Patronymic
  chosen : FrisianChoice
  deriving Repr

def FrisianBirthName.valid (record : FrisianBirthName) (context : ChildContext) : Guard :=
  let t := record.basis.filing.act.atTime
  .all [record.basis.permits context frisianSingleSource,record.derived.legal context t,
    match record.chosen with
    | .derivedOnly => .top
    | .withParentSurname n part _ => .all [
      .check "Zum abgeleiteten Namen kommt genau ein amtlich erfasster Familiennamensbestandteil eines Elternteils"
        (context.family.containsParent n.person && !part.isEmpty && n.name.components.contains part),
      context.confirmedParent n.person frisianDoubleSource,
      n.matching n.person t frisianDoubleSource],
    match record.basis.origin,record.basis.soleActor with
    | .soleWithoutCommonName ..,some actor =>
      let surnameFromOther := match record.chosen with
        | .derivedOnly => false
        | .withParentSurname surname _ _ => surname.person != actor
      if record.derived.contributingParent != actor || surnameFromOther then
        record.basis.otherConsent context frisianDerivedConsentSource true else .top
    | _,_ => .top]

def FrisianBirthName.render (record : FrisianBirthName) : RecordedFamilyName :=
  match record.chosen with
    | .derivedOnly => ⟨record.derived.derivedName,[record.derived.derivedName]⟩
    | .withParentSurname _ part derivedFirst =>
      let (first,second) := if derivedFirst then (record.derived.derivedName,part) else (part,record.derived.derivedName)
      ⟨first ++ " " ++ second,[first,second]⟩

def FrisianBirthName.name (record : FrisianBirthName) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (record.valid context) record.render

structure FrisianPaternityCorrection where
  procedure : PaternityCorrection
  priorName : FrisianBirthName
  previousContext : ChildContext
  deriving Repr

def FrisianPaternityCorrection.qualifies (record : FrisianPaternityCorrection) (context : ChildContext) : Guard :=
  .all [record.procedure.procedure context,
    .check "Historische Namensableitung betraf dasselbe Kind und den konkret betroffenen Mann"
      (record.previousContext.family.child == context.family.child && record.priorName.derived.contributingParent == record.procedure.man &&
        record.previousContext.assessedAt ≤ record.procedure.finalDecision.atTime),
    (record.priorName.name record.previousContext).checked "Rechtlich zugeordneter früherer friesischer Geburtsname"
      [frisianPaternitySource] fun previous => .check "Der nachgewiesene friesische Name ist der maßgebliche frühere Geburtsname"
        (sameName previous record.procedure.formerBirthName.name)]

def FrisianPaternityCorrection.name (record : FrisianPaternityCorrection) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (record.qualifies context) record.procedure.maternalNameAtBirth.name

structure FrisianGivenNameChange where
  previous : FrisianBirthName
  previousContext : ChildContext
  currentChildName : NameAt
  changedFirstName : Occurrence
  newDerivation : Patronymic
  child : ChildParticipation
  deriving Repr

def FrisianGivenNameChange.qualifies (record : FrisianGivenNameChange) (context : ChildContext) : Guard :=
  .all [
    .check "Geänderter Vorname betrifft den rechtlichen Elternteil, von dem derselbe Geburtsname des Kindes abgeleitet ist"
      (record.previousContext.family == context.family && record.previous.derived.contributingParent == record.newDerivation.contributingParent &&
        record.previousContext.assessedAt ≤ record.changedFirstName.atTime && !record.changedFirstName.name.isEmpty &&
        record.previous.derived.givenName != record.newDerivation.givenName &&
        record.currentChildName.atTime ≤ record.changedFirstName.atTime),
    record.changedFirstName.observed context.assessedAt "Tatsächliche Änderung des für die Namensableitung maßgeblichen Vornamens"
      [frisianLaterChangeSource],
    record.currentChildName.matching context.family.child record.currentChildName.atTime frisianLaterChangeSource,
    (record.previous.name record.previousContext).checked "Der in der Vergangenheit gebildete friesische Geburtsname"
      [frisianLaterChangeSource] fun previous => .check "Der abgeleitete Name gilt bis zur Änderung"
        (sameName previous record.currentChildName.name),
    record.newDerivation.legal context record.changedFirstName.atTime,
    record.child.requireFromFiveForEvent record.changedFirstName context true frisianLaterChangeSource]

def FrisianGivenNameChange.name (record : FrisianGivenNameChange) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (record.qualifies context) ({record.previous with derived := record.newDerivation}.render)

structure RelativeName where
  relative : String
  surname : NameAt
  legallyRelevantDate : Datum Tick
  nearRelationInLaw : Evidence := .unknown
  permission : ParentPermission
  deriving Repr

def RelativeName.permits (relative : RelativeName) (authority : TraditionAuthority) (context : ChildContext) : Guard := .all [
  .check "Der konkret bezeichnete nahe Angehörige ist eine andere Person als das Kind"
    (!relative.relative.isEmpty && relative.relative != context.family.child),
  relative.legallyRelevantDate.checked "Rechtlich maßgeblicher Namenszeitpunkt des nahen Angehörigen" [danishRelativeSource] fun date =>
    .all [.check "Der berücksichtigte Name liegt zeitlich bei oder vor der Bestimmung" (date ≤ authority.filing.act.atTime),
      relative.surname.matching relative.relative date danishRelativeSource],
  fact danishRelativeSource "Die konkret bezeichnete Person ist für diesen Namensweg ein naher Angehöriger"
    relative.nearRelationInLaw,
  relative.permission.satisfied relative.relative authority.filing context true false danishRelativeFormSource]

inductive DanishSelection where
  | parentalCombination (parentName : NameAt) (relativeComponent parentComponent : String)
  | prependToExistingBirthName (existing : NameAt) (selectedRelativeName : RecordedFamilyName) (legalScopeOfRelativeName : Evidence)
  deriving Repr

structure DanishBirthName where
  authority : TraditionAuthority
  relative : RelativeName
  selection : DanishSelection
  deriving Repr

def DanishBirthName.qualifies (record : DanishBirthName) (context : ChildContext) : Guard :=
  let atTime := record.authority.filing.act.atTime
  .all [record.authority.permits context danishDoubleSource,record.relative.permits record.authority context,
    match record.authority.origin,record.selection with
    | .marriedName _ established,.prependToExistingBirthName existing chosen legal => .all [
      existing.matching context.family.child atTime danishMarriedSource,
      .check "Bei der Voranstellung bleibt genau der bisherige Geburtsname erhalten"
        (sameName established.name existing.name && wellFormedName chosen),
      .check "Die vorangestellten Teile stammen aus dem belegten Familiennamen des nahen Angehörigen"
        (chosen.components.length == 1 && chosen.components.all record.relative.surname.name.components.contains),
      fact danishMarriedSource "Die vorangestellte Form ist für den geprüften Fall ein gesetzlich geeigneter Familienname des Angehörigen" legal]
    | .marriedName ..,.parentalCombination .. => .bottom
    | _,.prependToExistingBirthName .. => .bottom
    | _,.parentalCombination parent r p => .all [
      .check "Zweite Stelle ist genau ein belegter Namensbestandteil eines Elternteils"
        (context.family.containsParent parent.person && !p.isEmpty && parent.name.components.contains p),
      context.confirmedParent parent.person danishSecondSource,
      parent.matching parent.person atTime danishComponentSource,
      .check "Erste Stelle ist genau ein Bestandteil des Namens des nachgewiesenen nahen Angehörigen"
        (!r.isEmpty && record.relative.surname.name.components.contains r),
      (match record.authority.origin,record.authority.soleActor with
      | .soleWithoutCommonName ..,some actor =>
        if actor != parent.person then record.authority.otherConsent context danishParentalSource true else .top
      | _,_ => .top)]]

def DanishBirthName.name (record : DanishBirthName) (context : ChildContext) : Datum RecordedFamilyName :=
  let name := match record.selection with
    | .parentalCombination _ first second => ⟨first ++ " " ++ second,[first,second]⟩
    | .prependToExistingBirthName existing selected _ =>
      ⟨selected.display ++ " " ++ existing.name.display,selected.components ++ existing.name.components⟩
  evaluateName (record.qualifies context) name

end GermanLegalLean.BGB.ChildNameTraditions
