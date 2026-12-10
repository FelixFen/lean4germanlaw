import GermanLegalLean.Statutes.BGB.ChildSpecialSurnameBasis

namespace GermanLegalLean.BGB.ChildReacquiredSurnames

open ChildNameBasis ChildSpecialSurnameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (Reacquisition SingleSelection fact gap wellFormedName)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology ordered)

abbrev parentNameSource := "bgb.1617d.1.1.1.custodial-parent-can-confer-the-reacquired-surname"
abbrev minorDoubleSource := "bgb.1617d.1.1.2.custodial-parent-can-confer-a-double-name"
abbrev componentSource := "bgb.1617d.1.2.child-double-name-and-component-rules-apply"
abbrev minorConsentSource := "bgb.1617d.2.1.child-at-five-must-consent"
abbrev otherConsentSource := "bgb.1617d.2.2.divorced-other-parent-must-consent-for-name-or-joint-custody"
abbrev substituteSource := "bgb.1617d.2.3.court-may-replace-other-parents-consent-for-childs-welfare"
abbrev adultJoinSource := "bgb.1617d.3.1.1.adult-child-can-join-the-parents-reacquisition"
abbrev adultDoubleSource := "bgb.1617d.3.1.2.adult-child-can-form-a-double-name-with-the-reacquired-surname"
abbrev regainParentConsentSource := "bgb.1617d.3.2.parent-who-reacquired-name-must-consent"
abbrev spouseSource := "bgb.1617d.3.3.childs-own-married-name-needs-spousal-joinder"
abbrev formSource := "bgb.1617d.4.1.name-declarations-must-be-publicly-authenticated"

structure ResumedName where
  formerSurnameReview : Reacquisition
  currentlyUsedByParent : NameAt
  receivedRegain : Occurrence
  receiptMatchesTheExactParentalFiling : Evidence := .unknown
  regainedBeforeChildDeclarationAtSharedTick : Evidence := .unknown
  concreteParentalSurnameWasNotDeterminedAsCommonName : Evidence := .unknown
  deriving Repr

def ResumedName.parent (r : ResumedName) : String := r.formerSurnameReview.former.person

def ResumedName.applies (r : ResumedName) (c : ChildContext) (d : NameDeclaration) (source : String) : Guard :=
  let earlier := r.formerSurnameReview
  let marriage := earlier.former.context.marriage
  .all [
    c.pair source,
    .check "Die frühere Ehe verband die beiden Elternteile des genau benannten Kindes"
      (c.family.parents.all marriage.contains && c.family.containsParent r.parent),
    earlier.effective,
    r.currentlyUsedByParent.matching r.parent d.act.atTime source,
    .check "Der geführte Name entspricht der tatsächlich in genau diesem Verfahren wieder angenommenen Form"
      (ChildNameChanges.sameName r.currentlyUsedByParent.name earlier.chosenName.name),
    .check "Der Eingang der Wiederannahme ist konkret identifiziert" !r.receivedRegain.name.isEmpty,
    r.receivedRegain.observed c.assessedAt "Wirksamer Eingang der früheren Wiederannahmeerklärung" [source],
    fact source "Die Eingangskennung ist genau der Wiederannahme des beurteilten Elternteils zugeordnet"
      r.receiptMatchesTheExactParentalFiling,
    (match earlier.filing.received.time with
     | some t =>
       if earlier.filing.received.occurred == .yes && r.receivedRegain.established == .yes && t != r.receivedRegain.atTime then
         fact source "Für denselben Eingang der Wiederannahmeerklärung liegen verschiedene positive Zeiten vor" .disputed
       else .check "Der Eingang der Wiederannahme entspricht dem fallgebundenen Wirksamkeitsbeleg" (t == r.receivedRegain.atTime)
     | none => gap source "Der rechtlich wirksame Eingang der ursprünglichen Wiederannahme"),
    chronology source [r.receivedRegain,d.act,d.received],
    ordered source "Die Namenserteilung oder der Anschluss folgt auf die wirksame Wiederannahme" r.receivedRegain d.act
      r.regainedBeforeChildDeclarationAtSharedTick]

inductive MinorChoice where
  | parentSurname (portion : SingleSelection)
  | doubleName (parentComponent childComponent : String) (parentFirst : Bool) (declaredWithoutHyphen : Evidence)
  deriving Repr

def MinorChoice.source : MinorChoice → String
  | .parentSurname _ => parentNameSource
  | .doubleName .. => minorDoubleSource

def MinorChoice.components (choice : MinorChoice) (resumed : ResumedName) (before : BirthNameAt) : DeterminationKind :=
  match choice with
  | .parentSurname portion => .wholeOrSubset resumed.currentlyUsedByParent portion
  | .doubleName parent child order without =>
    .combined resumed.currentlyUsedByParent before.evidence parent child order without

structure MinorGrant where
  sourceName : ResumedName
  currentBirthName : BirthNameAt
  choice : MinorChoice
  custody : CustodyReview
  household : HouseholdAdmission
  filed : NameDeclaration
  effect : EffectPoint
  child : ChildParticipation
  otherParent : OtherParentReview
  deriving Repr

def MinorGrant.qualifiedParent (g : MinorGrant) (c : ChildContext) : Guard :=
  let s := g.choice.source
  let atTime := g.filed.act.atTime
  let parent := g.sourceName.parent
  .all [
    g.sourceName.applies c g.filed s,
    fact s "Der eigene damalige Familienname dieses Elternteils war nicht Ehename geworden"
      g.sourceName.concreteParentalSurnameWasNotDeterminedAsCommonName,
    declaredAge g.child g.filed c false s,
    g.household.applies c [parent] g.filed s,
    (match g.sourceName.formerSurnameReview.former.kind with
     | .divorced => g.custody.heldBy c atTime parent s
     | .widowed => g.custody.sole c atTime parent s)]

def MinorGrant.consentRequirements (g : MinorGrant) (c : ChildContext) : Guard := .all [
  declaredChildConsent g.child g.filed c g.effect .always minorConsentSource,
  (match g.sourceName.formerSurnameReview.former.kind with
   | .widowed => .top
   | .divorced =>
     let s := match g.otherParent.consent with | .replacedByCourt .. => substituteSource | _ => otherConsentSource
     g.otherParent.permits c g.sourceName.parent g.filed g.custody g.effect .always s (some g.child))]

def MinorGrant.applies (g : MinorGrant) (c : ChildContext) : Guard :=
  let s := g.choice.source
  .all [g.qualifiedParent c,
    g.filed.scope c [g.sourceName.parent] s,g.effect.check g.filed c s,g.filed.authenticated formSource,
    g.currentBirthName.matches c g.filed.act.atTime s,
    (g.choice.components g.sourceName g.currentBirthName).legalComponents g.sourceName.parent c.family.child
      g.filed.act.atTime componentSource,
    g.consentRequirements c]

def MinorGrant.name (g : MinorGrant) (c : ChildContext) : Datum RecordedFamilyName :=
  result (g.applies c) (g.choice.components g.sourceName g.currentBirthName).name

inductive AdultChoice where
  | joinsParent
  | doubleName (wording : RecordedFamilyName) (usesBothNamesInThisLegallyAdmissibleForm : Evidence)
  deriving Repr

def AdultChoice.source : AdultChoice → String
  | .joinsParent => adultJoinSource
  | .doubleName .. => adultDoubleSource

def AdultChoice.proposed (choice : AdultChoice) (name : ResumedName) : RecordedFamilyName :=
  match choice with
  | .joinsParent => name.currentlyUsedByParent.name
  | .doubleName wording _ => wording

private def rendersComponentsInTheirOrder (wording first second : RecordedFamilyName) : Bool :=
  let spells := fun a b => wording.display == a ++ "-" ++ b || wording.display == a ++ " " ++ b
  let fullNames :=
    (wording.components == first.components ++ second.components && spells first.display second.display) ||
    (wording.components == second.components ++ first.components && spells second.display first.display)
  fullNames || (match wording.components with | [a,b] => spells a b | _ => false)

structure AdultChange where
  sourceName : ResumedName
  currentBirthName : BirthNameAt
  choice : AdultChoice
  filed : NameDeclaration
  effect : EffectPoint
  adult : ChildParticipation
  parentPermission : ParentPermission
  deriving Repr

def AdultChange.applies (g : AdultChange) (c : ChildContext) : Guard :=
  let s := g.choice.source
  .all [
    g.sourceName.applies c g.filed s,declaredAge g.adult g.filed c true s,
    g.currentBirthName.matches c g.filed.act.atTime s,
    g.filed.scope c [c.family.child] s,g.effect.check g.filed c s,g.filed.authenticated formSource,
    permission g.parentPermission g.sourceName.parent g.filed c g.effect .always false regainParentConsentSource,
    (match g.choice with
     | .joinsParent => .top
     | .doubleName wording parts =>
       let previous := g.currentBirthName.evidence.name
       let reacquired := g.sourceName.currentlyUsedByParent.name
       .all [
        .check "Der Doppelname hat Bestandteile aus beiden gesetzlich bestimmten Namen"
          (wellFormedName wording &&
            wording.components.any previous.components.contains &&
            wording.components.any reacquired.components.contains &&
            wording.components.all (fun part => previous.components.contains part || reacquired.components.contains part)),
        fact s "Die individuell bestimmte Zusammensetzung enthält die nach Abs. 3 rechtlich maßgeblichen Namen" parts,
        if rendersComponentsInTheirOrder wording previous reacquired then .top
        else if parts == .yes then
          fact s "Die bestätigten Namensbestandteile widersprechen der angegebenen Schreibweise des Doppelnamens" .disputed
        else gap s "Zuordnung der rechtlich belegten Namensbestandteile zur Schreibweise"])]

def AdultChange.name (g : AdultChange) (c : ChildContext) : Datum RecordedFamilyName :=
  result (g.applies c) (.found (g.choice.proposed g.sourceName))

def AdultChange.extendsToOwnMarriedName (g : AdultChange) (c : ChildContext)
    (later : ChildNameChanges.ChildsMarriedName) : Guard := .all [
  g.applies c,
  .check "Der belegte geänderte Geburtsname und genau dieser Änderungszeitpunkt sind der Ehe zugeordnet"
    (g.effect.event.name == later.nameChange.name && g.effect.event.atTime == later.nameChange.atTime &&
      ChildNameChanges.sameName later.formerBirthName.name g.currentBirthName.evidence.name &&
      ChildNameChanges.sameName later.resultingBirthName.name (g.choice.proposed g.sourceName)),
  later.extends c]

end GermanLegalLean.BGB.ChildReacquiredSurnames
