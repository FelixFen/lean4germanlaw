import GermanLegalLean.Statutes.BGB.ChildNameChanges

namespace GermanLegalLean.BGB.ChildSpecialSurnameBasis

open ChildNameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap wellFormedName)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open PaidBusinessManagement (ordered chronology)

structure BirthNameAt where
  evidence : NameAt
  registeredOrLegallyRecognisedAsBirthName : Evidence := .unknown
  deriving Repr

def BirthNameAt.matches (n : BirthNameAt) (c : ChildContext) (t : Tick) (source : String) : Guard := .all [
  n.evidence.matching c.family.child t source,
  .check "Der abgeglichene Geburtsname liegt im Zeitraum ab der Geburt bis zur Bewertung"
    (c.birth.atTime ≤ t && t ≤ c.assessedAt),
  fact source "Der gemeldete Name ist zu diesem Zeitpunkt rechtlich der Geburtsname"
    n.registeredOrLegallyRecognisedAsBirthName]

def declaredAge (p : ChildParticipation) (d : NameDeclaration) (c : ChildContext) (adult : Bool) (source : String) : Guard := .all [
  p.bound d.act c source,
  .check "Maßgeblicher Erklärungszeitpunkt liegt nach der tatsächlichen Geburt" (c.birth.atTime ≤ d.act.atTime),
  p.completedYearsDetermined.checked "Vollendetes Lebensalter ist zum Erklärungszeitpunkt rechtlich bestimmt" [source] fun years =>
    .check (if adult then "Person hat das 18. Lebensjahr vollendet" else "Betroffene Person ist noch minderjährig")
      ((18 ≤ years) == adult)]

def EventBeforeOrAt (earlier later : Occurrence) (source : String) : Guard :=
  .all [
    chronology source [earlier,later],
    .check "Die konkret zugeordnete Handlung liegt spätestens beim geprüften Wirksamkeitszeitpunkt"
      (earlier.atTime ≤ later.atTime)]

structure EffectPoint where
  family : Family
  declared : String
  event : Occurrence
  exactLegalTimeForThisFilingUnderProceduralLaw : Evidence := .unknown
  deriving Repr

def EffectPoint.check (e : EffectPoint) (d : NameDeclaration) (c : ChildContext) (source : String) : Guard :=
  if e.family != c.family || e.declared != d.act.name then
    gap source "Maßgeblicher Wirksamkeitszeitpunkt für dieselbe Namenserklärung"
  else .all [
    .check "Wirksamkeits- und Erklärungsvorgänge sind konkret bezeichnet" (!e.event.name.isEmpty && !d.act.name.isEmpty),
    e.event.observed c.assessedAt "Formal maßgeblicher Zeitpunkt der konkret bezeichneten Namensänderung" [source],
    chronology source [c.birth,d.act,d.received,e.event],
    EventBeforeOrAt d.received e.event source,
    fact source "Die Verfahrensakte ordnet diesen Wirkungszeitpunkt der konkret zu prüfenden Erklärung zu"
      e.exactLegalTimeForThisFilingUnderProceduralLaw]

inductive AuthenticationRule where
  | always
  | afterBirthEntry (entry : BirthRecording)
  deriving Repr

def AuthenticationRule.applies (r : AuthenticationRule) (d : NameDeclaration) (c : ChildContext)
    (source : String) : Guard := match r with
  | .always => d.authenticated source
  | .afterBirthEntry b => b.formWhenNeeded d c source

def declaredChildConsent (p : ChildParticipation) (d : NameDeclaration) (c : ChildContext)
    (effect : EffectPoint) (authentication : AuthenticationRule) (source : String) : Guard :=
  .all [
    p.requireFromFive d c false source,
    p.completedYearsDetermined.checked "Rechtlich bestimmtes Alter bei Erfordernis der Kindesmitwirkung" [source] fun age =>
      if age < 5 then .top
      else match p.action with
      | none => gap source "Erklärung des Kindes beziehungsweise seiner rechtlich zugeordneten Vertretung und Zugang"
      | some statement => .all [
        .check "Die Erklärung ist mindestens einer konkret bezeichneten Person zugeordnet" (!statement.makers.isEmpty),
        authentication.applies statement c source,
        chronology source [d.act,d.received,statement.act,statement.received,effect.event],
        EventBeforeOrAt statement.received effect.event source]]

def permission (p : ParentPermission) (who : String) (d : NameDeclaration) (c : ChildContext)
    (effect : EffectPoint) (authentication : AuthenticationRule) (courtMayReplace : Bool) (source : String) : Guard :=
  match p with
  | .consent statement associated => .all [
    statement.scope c [who] source,
    authentication.applies statement c source,
    fact source "Einwilligung erfasst genau die konkret bezeichnete Namensangelegenheit" associated,
    chronology source [d.act,d.received,statement.act,statement.received,effect.event],
    EventBeforeOrAt statement.received effect.event source]
  | .replacedByCourt decision _ _ => .all [
    p.satisfied who d c false courtMayReplace source,
    chronology source [d.act,d.received,decision,effect.event],
    EventBeforeOrAt decision effect.event source]
  | _ => p.satisfied who d c false courtMayReplace source

structure OtherParentReview where
  family : Family
  candidate : Option String
  forAct : String
  determinedAt : Tick
  childLegallyBearsNameOfOtherParent : Evidence := .unknown
  consent : ParentPermission := .unknown
  deriving Repr

def OtherParentReview.required (r : OtherParentReview) (c : ChildContext) (actor : String) (d : NameDeclaration)
    (custody : CustodyReview) (source : String) : Guard :=
  let nameCondition := fact source "Der Geburtsname des Kindes enthält rechtlich den Namen dieses anderen Elternteils"
    r.childLegallyBearsNameOfOtherParent
  match r.candidate with
  | none =>
    if c.family.secondParent.isNone && c.secondIsLegalParent == .no && actor == c.family.firstParent then .bottom
    else gap source "Ob es für diese Namensfrage einen anderen rechtlichen Elternteil gibt"
  | some other =>
    if r.family != c.family || !c.family.containsParent other || actor == other || r.forAct != d.act.name ||
       r.determinedAt != d.act.atTime then gap source "Erforderlichkeit der Einwilligung des anderen Elternteils zur konkreten Erklärung"
    else .all [c.pair source,.any [nameCondition,custody.joint c d.act.atTime source]]

private def consentEvents (p : ParentPermission) : List Occurrence :=
  match p with
  | .consent d .yes => [d.act,d.received]
  | .replacedByCourt decision .yes .yes => [decision]
  | _ => []

private def childConsentEvents (p : ChildParticipation) (d : NameDeclaration) (c : ChildContext) : List Occurrence :=
  if p.family != c.family || p.forFiling != d.act.name || p.atTime != d.act.atTime ||
      p.actualChildConsentOrJoinder != .yes || !(p.completedYearsDetermined.value?.any (5 ≤ ·)) then []
  else (p.action.filter (fun writing => writing.family == c.family)).toList.flatMap
    (fun writing => [writing.act,writing.received])

def OtherParentReview.permits (r : OtherParentReview) (c : ChildContext) (actor : String) (d : NameDeclaration)
    (custody : CustodyReview) (effect : EffectPoint) (forms : AuthenticationRule) (source : String)
    (child : Option ChildParticipation := none) : Guard :=
  let required := r.required c actor d custody source
  let granted := match r.candidate with
    | some other =>
      if r.family == c.family && r.forAct == d.act.name && r.determinedAt == d.act.atTime &&
         c.family.containsParent other && actor != other then
        .all [c.pair source,permission r.consent other d c effect forms true source,
          chronology source ([d.act,d.received,effect.event] ++ consentEvents r.consent ++
            child.toList.flatMap (fun p => childConsentEvents p d c))]
      else gap source "Die Einwilligungsakte ist dem anderen Elternteil und derselben Erklärung zuzuordnen"
    | none => gap source "Einwilligung des konkret betroffenen anderen Elternteils ist zuzuordnen"
  .any [.deny required,granted]

def confirmedAfterBirth (c : ChildContext) (event : Occurrence) (source : String) : Guard :=
  if c.birth.established == .yes && event.established == .yes && event.atTime < c.birth.atTime then
    fact source "Ein positiv behauptetes Ereignis des geborenen Kindes liegt vor der bestätigten Geburt" .disputed
  else .top

structure HouseholdAdmission where
  family : Family
  household : String
  householdMembersWhoAdmitted : List String
  admission : Occurrence
  forChildAndIdentifiedHousehold : Evidence := .unknown
  childStillIntegratedAtDeclaration : Evidence := .unknown
  deriving Repr

def HouseholdAdmission.applies (h : HouseholdAdmission) (c : ChildContext) (members : List String)
    (d : NameDeclaration) (source : String) : Guard := .all [
  .check "Haushalt, Beteiligte und das aufgenommene Kind sind genau bezeichnet"
    (h.family == c.family && !h.household.isEmpty && !h.admission.name.isEmpty &&
     h.householdMembersWhoAdmitted.length == members.length &&
     h.householdMembersWhoAdmitted.length == h.householdMembersWhoAdmitted.eraseDups.length &&
     h.householdMembersWhoAdmitted.all members.contains),
  h.admission.observed c.assessedAt "Dieses Kind wurde in den bezeichneten Haushalt aufgenommen" [source],
  confirmedAfterBirth c h.admission source,
  .check "Aufnahme in den gesetzlichen Haushalt geht der Erklärung nicht nach" (h.admission.atTime ≤ d.act.atTime),
  chronology source [c.birth,h.admission,d.act,d.received],
  fact source "Aufnahme betrifft genau diesen Haushalt und dieses Kind" h.forChildAndIdentifiedHousehold,
  fact source "Das Kind ist zum rechtlich maßgeblichen Zeitpunkt in diesen Haushalt aufgenommen"
    h.childStillIntegratedAtDeclaration]

def result (g : Guard) (value : Datum RecordedFamilyName) : Datum RecordedFamilyName :=
  if g.established then value
  else if g.gaps.any (fun p => p.evidence == Evidence.disputed) then .disputed else .unknown

def nameOf (n : Datum RecordedFamilyName) : String :=
  n.value?.map (·.display) |>.getD "Namensform offen"

end GermanLegalLean.BGB.ChildSpecialSurnameBasis
