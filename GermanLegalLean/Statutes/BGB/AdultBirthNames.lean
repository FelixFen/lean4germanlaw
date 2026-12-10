import GermanLegalLean.Statutes.BGB.ChildNameTraditions

namespace GermanLegalLean.BGB.AdultBirthNames

open ChildNameBasis ChildNameChanges ChildNameTraditions
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap SingleSelection wellFormedName CurrentMarriage)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev onceSource := "bgb.1617i.1.1.adult_can_redetermine_name_acquired_as_minor_once"
abbrev shortenSource := "bgb.1617i.1.1.1.adult_may_choose_some_components"
abbrev replaceSource := "bgb.1617i.1.1.2.a.adult_may_replace_single_parents_name_by_other_parents_name"
abbrev attachSource := "bgb.1617i.1.1.2.b.adult_may_prepend_or_append_other_parents_name"
abbrev componentsSource := "bgb.1617i.1.2.corresponding_rules_for_components_and_hyphen"
abbrev parentalConsentSource := "bgb.1617i.1.3.other_names_parent_must_consent_unless_deceased"
abbrev existingTraditionSource := "bgb.1617i.2.1.corresponding_new_choice_for_existing_traditional_name"
abbrev newTraditionSource := "bgb.1617i.2.2.single_new_traditional_name_for_eligible_adult"
abbrev referenceSource := "bgb.1617i.3.1.choice_of_family_names_looks_to_birth_or_adoption"
abbrev subsequentNameSource := "bgb.1617i.3.1.corresponding_nonmarital_change_and_spouse_joinder"
abbrev removeHyphenSource := "bgb.1617i.4.1.1.adult_double_name_can_drop_existing_hyphen"
abbrev addHyphenSource := "bgb.1617i.4.1.2.adult_double_name_can_add_hyphen"
abbrev spousesSource := "bgb.1617i.4.2.in_cases_of_common_married_name_spouses_declare_jointly"
abbrev filingSource := "bgb.1617i.5.1.registry_declaration_and_authentication_required"

structure AdultNameContext where
  person : String
  assessedAt : Tick
  ageAssessedAt : Tick
  legallyCompletedYears : Datum Nat
  namedRightApplies : Evidence := .unknown
  deriving Repr

def AdultNameContext.scope (context : AdultNameContext) (source : String) : Guard := .all [
  .check "Die erwachsene erklärende Person ist bestimmt" !context.person.isEmpty,
  context.legallyCompletedYears.checked "Rechtlich festgestelltes vollendetes Lebensalter" [source]
    (fun years => .check "Volljährigkeit nach § 2 BGB ist erreicht" (18 ≤ years)),
  fact source "Das gepinnte Namensrecht ist auf die konkret bezeichnete Erklärung anwendbar" context.namedRightApplies]

def AdultNameContext.filing (context : AdultNameContext) (statement : NameDeclaration) (makers : List String) : Guard := .all [
  context.scope filingSource,
  if context.ageAssessedAt == statement.act.atTime then .top else
    gap filingSource "Rechtlich festgestelltes vollendetes Alter bei genau dieser Erklärung",
  .check "Erklärung, Erklärende, betroffene Person und Standesamt sind gebunden"
    (statement.family.child == context.person && !statement.act.name.isEmpty && !statement.received.name.isEmpty &&
      !statement.office.isEmpty && statement.makers.length == makers.length &&
      statement.makers.length == statement.makers.eraseDups.length && statement.makers.all makers.contains),
  statement.act.observed context.assessedAt "Abgabe der konkreten Namenserklärung durch die bezeichneten Personen" [filingSource],
  statement.received.observed context.assessedAt "Zugang derselben Namenserklärung beim Standesamt" [filingSource],
  PaidBusinessManagement.chronology filingSource [statement.act,statement.received],
  .check "Der Zugang fällt bei oder nach Abgabe der Erklärung" (statement.act.atTime ≤ statement.received.atTime),
  fact filingSource "Die Erklärung ist beim rechtlich zuständigen Standesamt wirksam eingegangen"
    statement.officeCompetentAndReceiptEffective,
  statement.authenticated filingSource]

structure SingleUse where
  acquisition : Occurrence
  acquiredAsMinor : Evidence := .unknown
  nowBirthNameFromThatAcquisition : Evidence := .unknown
  previousExerciseOfThisRight : Evidence := .unknown
  deriving Repr

def SingleUse.verified (history : SingleUse) (context : AdultNameContext) (statement : NameDeclaration) (source : String) : Guard := .all [
  context.filing statement [context.person],
  .check "Der Namenerwerb ist historisch bestimmt und geht der Erwachsenenerklärung voran"
    (!history.acquisition.name.isEmpty && history.acquisition.atTime < statement.act.atTime),
  history.acquisition.observed context.assessedAt "Historischer Erwerb genau des zur Neubestimmung gestellten Geburtsnamens" [source],
  fact source "Der angegebene aktuelle Geburtsname geht auf diesen historischen Erwerb zurück"
    history.nowBirthNameFromThatAcquisition,
  .deny (fact source "Das konkret geprüfte einmalige Recht ist schon wirksam ausgeübt worden"
    history.previousExerciseOfThisRight)]

def SingleUse.scope (history : SingleUse) (context : AdultNameContext) (statement : NameDeclaration) : Guard := .all [
  history.verified context statement onceSource,
  fact onceSource "Die Person hat diesen Geburtsnamen bereits als Minderjährige erworben" history.acquiredAsMinor]

structure NonmaritalNameChange where
  person : String
  earlier : NameAt
  action : Occurrence
  legallyOperativeIndependentOfMarriage : Evidence := .unknown
  stillOperativeAtChoice : Evidence := .unknown
  deriving Repr

def NonmaritalNameChange.replaces (change : NonmaritalNameChange) (historical : Occurrence)
    (chosen : NameAt) (person : String) (statement : NameDeclaration) (context : AdultNameContext) : Guard := .all [
  .check "Spätere Änderung betrifft denselben Elternteil nach dem gesetzlichen Bezugstag und vor der konkreten Wahl"
    (change.person == person && !change.action.name.isEmpty && historical.atTime < change.action.atTime &&
      change.action.atTime ≤ statement.act.atTime),
  change.earlier.matching person historical.atTime referenceSource,
  chosen.matching person change.action.atTime subsequentNameSource,
  change.action.observed context.assessedAt "Tatsächlich wirksame Änderung des alternativ wählbaren Familiennamens" [subsequentNameSource],
  PaidBusinessManagement.chronology subsequentNameSource [historical,change.action,statement.act],
  fact subsequentNameSource "Die beurteilte Änderung ist auf andere Weise als durch Eheschließung erfolgt"
    change.legallyOperativeIndependentOfMarriage,
  fact subsequentNameSource "Dieser Name ist für den Elternteil bis zur Neubestimmung wirksam geblieben"
    change.stillOperativeAtChoice]

structure ParentNameSource where
  authority : ChildContext
  namedParent : String
  anotherParent : String
  legalReference : Occurrence
  dateIsRelevantBirthOrAdoption : Evidence := .unknown
  initialNameDerivedFromOnlyNamedParent : Evidence := .unknown
  usedName : NameAt
  alternativeName : NameAt
  approval : ParentPermission
  changedSinceReference : Option NonmaritalNameChange := none
  deriving Repr

def ParentNameSource.alternativeAtBasis (source : ParentNameSource) (context : AdultNameContext)
    (statement : NameDeclaration) : Guard := .all [
  source.authority.pair referenceSource,
  .check "Namensbelege gehören zum selben Kind und seinen zwei verschiedenen Elternteilen"
    (source.authority.family == statement.family && source.authority.family.child == context.person && source.namedParent != source.anotherParent &&
      source.authority.family.containsParent source.namedParent && source.authority.family.containsParent source.anotherParent &&
      source.authority.assessedAt == context.assessedAt && !source.legalReference.name.isEmpty &&
      source.authority.birth.atTime ≤ source.legalReference.atTime && source.legalReference.atTime ≤ statement.act.atTime),
  source.legalReference.observed context.assessedAt "Geburt oder Annahme als Kind für den historischen Namensvergleich" [referenceSource],
  PaidBusinessManagement.chronology referenceSource [source.authority.birth,source.legalReference,statement.act,statement.received],
  fact referenceSource "Die konkrete Zeitmarke bezeichnet die nach Absatz 3 maßgebliche Geburt oder Annahme"
    source.dateIsRelevantBirthOrAdoption,
  fact replaceSource "Als Geburtsname ist tatsächlich nur der Familienname des einen bezeichneten Elternteils zugeteilt worden"
    source.initialNameDerivedFromOnlyNamedParent,
  source.usedName.matching source.namedParent source.legalReference.atTime referenceSource,
  (match source.changedSinceReference with
  | none => source.alternativeName.matching source.anotherParent source.legalReference.atTime referenceSource
  | some change => change.replaces source.legalReference source.alternativeName source.anotherParent statement context),
  source.approval.satisfied source.anotherParent statement source.authority true false parentalConsentSource]

inductive AdultNameChoice where
  | shorten (choose : SingleSelection)
  | useOtherParent (basis : ParentNameSource) (choose : SingleSelection)
  | combineWithOtherParent (basis : ParentNameSource) (earlierPart addedPart : String)
      (earlierFirst : Bool) (expresslyWithoutHyphen : Evidence)
  deriving Repr

structure Redetermination where
  statement : NameDeclaration
  currentBirthName : NameAt
  history : SingleUse
  choice : AdultNameChoice
  deriving Repr

def Redetermination.currentName (record : Redetermination) (context : AdultNameContext) : Guard := .all [
  record.history.scope context record.statement,
  record.currentBirthName.matching context.person record.statement.act.atTime onceSource]

def Redetermination.qualification (record : Redetermination) (context : AdultNameContext) : Guard :=
  let t := record.statement.act.atTime
  .all [record.currentName context,match record.choice with
  | .shorten selection =>
    match selection with
    | .whole => .bottom
    | .subset _ _ => (DeterminationKind.wholeOrSubset record.currentBirthName selection).legalComponents context.person context.person t shortenSource
  | .useOtherParent basis selection =>
    let choice := DeterminationKind.wholeOrSubset basis.alternativeName selection
    .all [basis.alternativeAtBasis context record.statement,
      .check "Bisheriger Name stimmt mit dem nachgewiesenen Geburtsnamen aus dem einzigen Elternteil überein"
        (sameName record.currentBirthName.name basis.usedName.name),
      choice.legalComponents basis.anotherParent basis.anotherParent basis.alternativeName.atTime componentsSource]
  | .combineWithOtherParent basis earlier added _ without =>
    .all [basis.alternativeAtBasis context record.statement,
      .check "Aus dem bisherigen Geburtsnamen und dem anderen Elternnamen stammt genau je ein Bestandteil"
        (sameName record.currentBirthName.name basis.usedName.name && !earlier.isEmpty && !added.isEmpty &&
          record.currentBirthName.name.components.contains earlier && basis.alternativeName.name.components.contains added),
      if without == .disputed then fact componentsSource "Die Erklärung zum Verzicht auf einen Bindestrich ist streitig" .disputed
      else if without == .unknown then gap componentsSource "Ob die Erklärende den ausdrücklich bindestrichlosen Doppelnamen gewählt hat"
      else .top]]

private def choiceValue (qualification : Guard) (selected : Datum RecordedFamilyName) : Datum RecordedFamilyName :=
  if qualification.established then selected
  else if qualification.gaps.any (·.evidence == .disputed) then .disputed
  else .unknown

def Redetermination.name (record : Redetermination) (context : AdultNameContext) : Datum RecordedFamilyName :=
  let selected := match record.choice with
    | .shorten selection => .found (selection.name record.currentBirthName.name)
    | .useOtherParent basis selection => .found (selection.name basis.alternativeName.name)
    | .combineWithOtherParent basis earlier added earlierFirst without =>
      (DeterminationKind.combined record.currentBirthName basis.alternativeName earlier added earlierFirst without).name
  choiceValue (record.qualification context) selected

inductive Tradition where
  | frisian | danish
  deriving BEq, Repr

inductive OriginalNaming where
  | traditional (tradition : Tradition)
  | other
  deriving BEq, Repr

structure PriorNaming where
  person : String
  acquisition : Occurrence
  legalRoute : Datum OriginalNaming
  deriving Repr

def PriorNaming.isRoute (prior : PriorNaming) (history : SingleUse) (context : AdultNameContext)
    (route : OriginalNaming) (source : String) : Guard := .all [
  .check "Der belegte historische Namensweg gehört zum konkret für diese Person registrierten Erwerbsereignis"
    (prior.person == context.person && !prior.acquisition.name.isEmpty && prior.acquisition.name == history.acquisition.name &&
      prior.acquisition.atTime == history.acquisition.atTime),
  prior.acquisition.observed context.assessedAt "Damals nachweislich einschlägiger Weg des konkreten Geburtsnamenerwerbs" [source],
  prior.legalRoute.checked "Rechtsgrundlage für diesen früheren Erwerb des Geburtsnamens" [source] fun earlier =>
    .check "Die früher tatsächlich angewandte Geburtsnamensregel entspricht der zur Prüfung gestellten Alternative"
      (earlier == route)]

structure ExistingTraditionalName where
  redetermination : Redetermination
  tradition : Tradition
  membership : Evidence := .unknown
  earlierName : PriorNaming
  correspondingChoice : Evidence := .unknown
  deriving Repr

def ExistingTraditionalName.qualification (file : ExistingTraditionalName) (context : AdultNameContext) : Guard := .all [
  file.earlierName.isRoute file.redetermination.history context (.traditional file.tradition) existingTraditionSource,
  fact existingTraditionSource "Die erwachsene Person gehört der zur Neubestimmung maßgeblichen friesischen Volksgruppe oder dänischen Minderheit an"
    file.membership,
  fact existingTraditionSource "Die konkret vorgeschlagene Namensalternative entspricht dem Prüfzweig des Absatzes 1 sinngemäß"
    file.correspondingChoice,
  file.redetermination.qualification context]

def ExistingTraditionalName.name (file : ExistingTraditionalName) (context : AdultNameContext) : Datum RecordedFamilyName :=
  choiceValue (file.qualification context) (file.redetermination.name context)

structure HistoricalNames where
  family : ChildContext
  reference : Occurrence
  legalBirthOrAdoption : Evidence := .unknown
  deriving Repr

def HistoricalNames.bound (basis : HistoricalNames) (context : AdultNameContext) (statement : NameDeclaration) : Guard := .all [
  basis.family.scope referenceSource,
  .check "Die ausgewählten historischen Namen sind genau dieser erwachsenen Person und ihrer rechtlichen Familie zugeordnet"
    (basis.family.family == statement.family && basis.family.family.child == context.person && basis.family.assessedAt == context.assessedAt &&
      !basis.reference.name.isEmpty && basis.family.birth.atTime ≤ basis.reference.atTime && basis.reference.atTime ≤ statement.act.atTime),
  PaidBusinessManagement.chronology referenceSource [basis.family.birth,basis.reference,statement.act],
  basis.reference.observed context.assessedAt "Geburt oder Annahme als Kind für die wählbaren Namen" [referenceSource],
  fact referenceSource "Das belegte Ereignis ist für den beantragten Namen die rechtlich maßgebliche Geburt oder Annahme"
    basis.legalBirthOrAdoption]

inductive NewTraditionalChoice where
  | frisian (derived : Patronymic) (double : Option (NameAt × String × Bool))
  | danish (relative : RelativeName) (familyName : NameAt)
      (relativeComponent parentalComponent : String)
  deriving Repr

def NewTraditionalChoice.tradition : NewTraditionalChoice → Tradition
  | .frisian .. => .frisian
  | .danish .. => .danish

def NewTraditionalChoice.qualifies (choice : NewTraditionalChoice) (basis : HistoricalNames)
    (statement : NameDeclaration) : Guard :=
  let family := basis.family.family
  let source := newTraditionSource
  let component := fun (name : RecordedFamilyName) (part : String) => !part.isEmpty && name.components.contains part
  match choice with
  | .frisian derived additional => .all [
      derived.legal basis.family basis.reference.atTime,
      match additional with
      | none => .top
      | some (n,part,_) => .all [
        .check "Zum friesisch abgeleiteten Namen wird genau ein Bestandteil eines tatsächlichen Elternnamens hinzugefügt"
          (family.containsParent n.person && component n.name part),
        basis.family.confirmedParent n.person source,
        n.matching n.person basis.reference.atTime referenceSource]]
  | .danish relative parental first second => .all [
      .check "Der dänische Doppelname setzt den belegten Namen der nahen anderen Person vor den belegten Elternnamen"
        (relative.relative != family.child && !relative.relative.isEmpty && family.containsParent parental.person &&
          component relative.surname.name first && component parental.name second),
      relative.surname.matching relative.relative basis.reference.atTime referenceSource,
      fact danishRelativeSource "Die konkret bezeichnete Person ist ein naher Angehöriger" relative.nearRelationInLaw,
      relative.permission.satisfied relative.relative statement basis.family true false danishRelativeFormSource,
      basis.family.confirmedParent parental.person source,
      parental.matching parental.person basis.reference.atTime referenceSource]

def NewTraditionalChoice.render : NewTraditionalChoice → RecordedFamilyName
  | .frisian derived none => ⟨derived.derivedName,[derived.derivedName]⟩
  | .frisian derived (some (_,part,derivedFirst)) =>
    let (first,second) := if derivedFirst then (derived.derivedName,part) else (part,derived.derivedName)
    ⟨first ++ " " ++ second,[first,second]⟩
  | .danish _ _ first second => ⟨first ++ " " ++ second,[first,second]⟩

inductive TraditionalReplacementChoice where
  | replacePatronymic (previous alternative : Patronymic)
  | replaceTwoComponents (newNames : NewTraditionalChoice) (oldBothFromOneLine newBothFromOtherLine : Evidence)
  deriving Repr

structure TraditionalReplacement where
  statement : NameDeclaration
  history : SingleUse
  earlierName : PriorNaming
  chosenTradition : Tradition
  membership : Evidence := .unknown
  currentBirthName : NameAt
  names : HistoricalNames
  previousLineParent : String
  nextLineParent : String
  neededConsent : ParentPermission
  replacement : TraditionalReplacementChoice
  deriving Repr

def TraditionalReplacement.qualification (r : TraditionalReplacement) (context : AdultNameContext) : Guard :=
  let s := existingTraditionSource
  .all [r.history.scope context r.statement,r.earlierName.isRoute r.history context (.traditional r.chosenTradition) s,
    r.names.bound context r.statement,r.currentBirthName.matching context.person r.statement.act.atTime s,
    r.names.family.confirmedParent r.previousLineParent s,r.names.family.confirmedParent r.nextLineParent s,
    .check "Alte und neue Ursprungslinie gehören zu verschiedenen Elternteilen" (r.previousLineParent != r.nextLineParent),
    fact s "Die Person gehört der rechtlich maßgeblichen Minderheit an" r.membership,
    r.neededConsent.satisfied r.nextLineParent r.statement r.names.family true false parentalConsentSource,
    match r.replacement with
    | .replacePatronymic previous alternative => .all [
      .check "Der bisherige Geburtsname ist nach derselben Tradition vom einen Vornamen abgeleitet und wird aus dem anderen Elternvornamen neu gebildet"
        (r.chosenTradition == .frisian && previous.contributingParent == r.previousLineParent &&
          alternative.contributingParent == r.nextLineParent && r.currentBirthName.name.components == [previous.derivedName] &&
          r.currentBirthName.name.display == previous.derivedName),
      previous.legal r.names.family r.names.reference.atTime,alternative.legal r.names.family r.names.reference.atTime]
    | .replaceTwoComponents selected previous new => .all [
      .check "Beide alten und beide neu gewählten Teile gehören zu je einem Doppelnamen derselben Tradition"
        (r.currentBirthName.name.components.length == 2 && selected.render.components.length == 2 &&
          selected.tradition == r.chosenTradition),
      .check "Die konkret herangezogenen Elternnamen weisen auf den neu gewählten Elternteil"
        (match selected with
        | .frisian given (some (surname,_,_)) => given.contributingParent == r.nextLineParent && surname.person == r.nextLineParent
        | .danish _ surname .. => surname.person == r.nextLineParent
        | _ => false),
      selected.qualifies r.names r.statement,
      fact s "Beide bisherigen Namensbestandteile stammen rechtlich aus der belegten bisherigen Elternlinie" previous,
      fact s "Beide neu gewählten Namensbestandteile stammen rechtlich aus der anderen Elternlinie" new]]

def TraditionalReplacement.name (r : TraditionalReplacement) (context : AdultNameContext) : Datum RecordedFamilyName :=
  let chosen := match r.replacement with
    | .replacePatronymic _ alternative => ⟨alternative.derivedName,[alternative.derivedName]⟩
    | .replaceTwoComponents selected .. => selected.render
  evaluateName (r.qualification context) chosen

structure NewTraditionalName where
  statement : NameDeclaration
  currentBirthName : NameAt
  history : SingleUse
  earlierName : PriorNaming
  names : HistoricalNames
  choice : NewTraditionalChoice
  membership : Evidence := .unknown
  deriving Repr

def NewTraditionalName.qualification (file : NewTraditionalName) (context : AdultNameContext) : Guard := .all [
  file.history.verified context file.statement newTraditionSource,
  file.currentBirthName.matching context.person file.statement.act.atTime newTraditionSource,
  file.earlierName.isRoute file.history context .other newTraditionSource,
  fact newTraditionSource "Die Person gehört der Volksgruppe oder der Minderheit der konkret gewählten Namensart an" file.membership,
  file.names.bound context file.statement,
  file.choice.qualifies file.names file.statement]

def NewTraditionalName.name (file : NewTraditionalName) (context : AdultNameContext) : Datum RecordedFamilyName :=
  evaluateName (file.qualification context) file.choice.render

inductive DoubleNameUse where
  | personal (alsoCommonMarriedName : Evidence)
  | commonMarriedName (marriage : CurrentMarriage) (thisIsTheCurrentCommonName : Evidence)
  | unknown | disputed
  deriving Repr

inductive HyphenChange where
  | remove | add
  deriving BEq, Repr

structure AdultHyphenChoice where
  statement : NameDeclaration
  existing : NameAt
  useOfName : DoubleNameUse
  fallsUnderTraditionalException : Evidence := .unknown
  change : HyphenChange
  deriving Repr

def AdultHyphenChoice.qualification (file : AdultHyphenChoice) (context : AdultNameContext) : Guard :=
  let atTime := file.statement.act.atTime
  let source := if file.change == .remove then removeHyphenSource else addHyphenSource
  .all [file.existing.matching context.person atTime source,
    .deny (fact source "Genau dieser Doppelname fällt unter den gesetzlich ausgeschlossenen Fall des Absatzes 2"
      file.fallsUnderTraditionalException),
    (match file.existing.name.components with
    | [first,second] => .check "Rechtlich erfasster Doppelname hat genau die für die beantragte Änderung erforderliche Verbindung"
        (file.existing.name.display == first ++ (if file.change == .remove then "-" else " ") ++ second)
    | _ => .bottom),
    (match file.useOfName with
    | .personal common => .all [context.filing file.statement [context.person],
      .deny (fact spousesSource "Der konkret geänderte Doppelname ist der gemeinsame Ehename" common)]
    | .commonMarriedName marriage equal =>
      let parties := marriage.context.marriage
      .all [marriage.applies spousesSource,
        .check "Beide Ehegatten erklären zur bestehenden konkreten Ehe am rechtlich erheblichen Zeitpunkt"
          (marriage.atTime == atTime && (context.person == parties.first || context.person == parties.second)),
        fact spousesSource "Der zur Änderung gestellte Doppelname ist der konkret geführte Ehename beider Ehegatten" equal,
        context.filing file.statement [parties.first,parties.second]]
    | .unknown => gap spousesSource "Ob der geprüfte Doppelname ein gemeinsam geführter Ehename ist"
    | .disputed => fact spousesSource "Verwendung des Doppelnamens als gemeinsamer Ehename ist streitig" .disputed)]

def AdultHyphenChoice.name (file : AdultHyphenChoice) (context : AdultNameContext) : Datum RecordedFamilyName :=
  match file.existing.name.components with
  | [first,second] => evaluateName (file.qualification context)
    ⟨first ++ (if file.change == .add then "-" else " ") ++ second,[first,second]⟩
  | _ => .unknown

inductive AdultBirthChoice where
  | ordinary (file : Redetermination)
  | existingTraditional (file : ExistingTraditionalName)
  | replacingTraditional (file : TraditionalReplacement)
  | newTraditional (file : NewTraditionalName)
  deriving Repr

def AdultBirthChoice.declaration : AdultBirthChoice → NameDeclaration
  | .ordinary file => file.statement
  | .existingTraditional file => file.redetermination.statement
  | .replacingTraditional file => file.statement
  | .newTraditional file => file.statement

def AdultBirthChoice.name (choice : AdultBirthChoice) (authority : AdultNameContext) : Datum RecordedFamilyName :=
  match choice with
  | .ordinary file => file.name authority
  | .existingTraditional file => file.name authority
  | .replacingTraditional file => file.name authority
  | .newTraditional file => file.name authority

def AdultBirthChoice.priorName : AdultBirthChoice → NameAt
  | .ordinary file => file.currentBirthName
  | .existingTraditional file => file.redetermination.currentBirthName
  | .replacingTraditional file => file.currentBirthName
  | .newTraditional file => file.currentBirthName

structure AdultNameEffect where
  forDeclaration : String
  change : Occurrence
  legallyEffectiveResultOfThatDeclaration : Evidence := .unknown
  deriving Repr

def AdultNameEffect.bound (effect : AdultNameEffect) (choice : AdultBirthChoice) (authority : AdultNameContext) : Guard :=
  let declared := choice.declaration
  .all [.check "Das Wirkungsereignis ist genau der konkret geprüften Neubestimmung zuzuordnen"
      (effect.forDeclaration == declared.act.name && !effect.change.name.isEmpty &&
        declared.received.atTime ≤ effect.change.atTime),
    effect.change.observed authority.assessedAt "Rechtlich zugeordneter tatsächlicher Wirkungszeitpunkt der Neubestimmung" [subsequentNameSource],
    PaidBusinessManagement.chronology subsequentNameSource [declared.act,declared.received,effect.change],
    fact subsequentNameSource "Gerade die erklärte Neubestimmung wurde zum konkret bezeichneten Zeitpunkt wirksam"
      effect.legallyEffectiveResultOfThatDeclaration]

def appliesToAdultMarriedName (nameChange : ChildsMarriedName) (context : ChildContext)
    (authority : AdultNameContext) (choice : AdultBirthChoice) (effect : AdultNameEffect) : Guard := .all [
  .check "Nachträgliche Ehewirkung betrifft dieselbe volljährige Person und denselben Beurteilungsstichtag"
    (context.family.child == authority.person && context.assessedAt == authority.assessedAt),
  effect.bound choice authority,
  (let prior := choice.priorName
   let recorded := nameChange.formerBirthName
   let same := sameName prior.name recorded.name
   if !same && prior.person == authority.person && recorded.person == authority.person && prior.atTime == recorded.atTime &&
       (prior.matching authority.person prior.atTime subsequentNameSource).established &&
       (recorded.matching authority.person prior.atTime subsequentNameSource).established then
     fact subsequentNameSource "Zwei amtlich oder rechtlich belegte Geburtsnamen derselben Person zum selben Zeitpunkt widersprechen einander"
       .disputed
   else .check "Der frühere Geburtsname für die konkrete Neuwahl stimmt mit dem Ausgangsbeleg des Ehenamens überein" same),
  (choice.name authority).checked "Aus der geprüften erwachsenen Namenswahl folgt dieser Name" [subsequentNameSource] fun chosen =>
    .check "Anschlusserklärung betrifft den tatsächlich neu bestimmten Geburtsnamen und dasselbe konkrete Erwerbsereignis"
      (sameName chosen nameChange.resultingBirthName.name && nameChange.nameChange.name == effect.change.name &&
        nameChange.nameChange.atTime == effect.change.atTime),
  nameChange.extends context]

def appliesToAdultParentalChange (change : ParentalNameChange) (context : ChildContext)
    (authority : AdultNameContext) (choice : AdultBirthChoice) (effect : AdultNameEffect) : Guard := .all [
  .check "Spätere Änderung betrifft dieselbe Person und den Zeitraum nach der wirksamen Neubestimmung"
    (context.family.child == authority.person && context.assessedAt == authority.assessedAt &&
      effect.change.atTime ≤ change.oldChildName.atTime && effect.change.atTime < change.change.atTime),
  effect.bound choice authority,
  (choice.name authority).checked "Ein konkret gewählter Geburtsname dieses Erwachsenen ist bereits wirksam geworden"
    [subsequentNameSource] fun name => .check "Die später beurteilte Erstreckung setzt gerade am ausgewählten Geburtsnamen an"
      (sameName name change.oldChildName.name),
  match change.kind with | .otherChangeOfParentName .. => change.applies context | _ => .bottom]

end GermanLegalLean.BGB.AdultBirthNames
