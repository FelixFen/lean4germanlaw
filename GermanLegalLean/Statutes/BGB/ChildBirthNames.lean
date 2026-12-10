import GermanLegalLean.Statutes.BGB.ChildNameBasis

namespace GermanLegalLean.BGB.ChildBirthNames

open ChildNameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev commonNameSource := "bgb.1616.1.parents_married_name_is_the_childs_birth_name"
abbrev oneParentNameSource := "bgb.1617.1.1.1.chosen_surname_of_one_parent_at_declaration"
abbrev combinedParentsSource := "bgb.1617.1.1.2.double_name_from_both_parents"
abbrev hyphenSource := "bgb.1617.1.2.combine_with_hyphen_unless_parents_choose_otherwise"
abbrev subsetSource := "bgb.1617.2.1.1.some_parts_may_be_selected_from_one_parents_name"
abbrev singleComponentSource := "bgb.1617.2.1.2.use_at_most_one_component_from_each_parent_in_double_name"
abbrev authenticationSource := "bgb.1617.3.1.authentication_after_birth_registration"
abbrev monthSource := "bgb.1617.4.1.alphabetical_double_name_after_one_month_without_determination"
abbrev firstPartSource := "bgb.1617.4.2.first_alphabetical_component_of_each_multicomponent_name"
abbrev defaultHyphenSource := "bgb.1617.4.3.alphabetical_double_name_uses_hyphen"
abbrev objectionSource := "bgb.1617.4.4.objection_to_fallback_requires_family_court_to_assign_choice"
abbrev courtChoiceSource := "bgb.1617.4.5.assigned_parent_chooses_subject_to_the_designation_and_child_rules"
abbrev courtDeadlineSource := "bgb.1617.4.6.court_can_set_deadline_for_assigned_choice"
abbrev courtFallbackSource := "bgb.1617.4.7.alphabetical_name_after_unexercised_court_deadline"
abbrev siblingsSource := "bgb.1617.5.1.determined_name_applies_to_later_common_children"

def marriedNameAtBirth (context : ChildContext) (parents : ParentsCommonName) : Guard :=
  match parents with
  | .qualified first second actual =>
    let base := Guard.all [context.pair commonNameSource,
      first.matching context.family.firstParent context.birth.atTime commonNameSource,
      .check "Der Namensbeleg erfasst den zweiten rechtlichen Elternteil" (context.family.secondParent == some second.person),
      second.matching second.person context.birth.atTime commonNameSource,
      fact commonNameSource "Beide Eltern führen diesen konkreten Familiennamen als rechtlich wirksamen Ehenamen" actual]
    if base.established && (first.name.components != second.name.components || first.name.display != second.name.display) then
      fact commonNameSource "Zwei belegte Namen widersprechen dem behaupteten gemeinsamen Ehenamen" .disputed
    else base
  | .noName .. => .deny (parents.absence context context.birth.atTime commonNameSource)
  | .unknown => gap commonNameSource "Nachweis des gemeinsamen Ehenamens beider Eltern bei der Geburt"
  | .disputed => fact commonNameSource "Gemeinsamer Ehename bei der Geburt ist streitig" .disputed

def inheritedMarriedName (context : ChildContext) (parents : ParentsCommonName) : Datum RecordedFamilyName :=
  let guard := marriedNameAtBirth context parents
  if guard.established then
    match parents with | .qualified first _ _ => .found first.name | _ => .unknown
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure JointNameChoice where
  declaration : NameDeclaration
  custody : CustodyReview
  parents : ParentsCommonName
  selection : DeterminationKind
  registration : BirthRecording
  lastTimelyDayForInitialChoice : Datum Tick := .unknown
  deriving Repr

def JointNameChoice.sharedRequirements (record : JointNameChoice) (context : ChildContext) : Guard :=
  let source := match record.selection with
    | .wholeOrSubset _ _ => oneParentNameSource | .combined .. => combinedParentsSource
  match context.family.secondParent with
  | none => context.pair source
  | some second => .all [record.custody.joint context record.declaration.act.atTime source,
    record.parents.absence context record.declaration.act.atTime source,
    record.declaration.scope context context.family.parents source,
    record.selection.legalComponents context.family.firstParent second record.declaration.act.atTime source,
    record.registration.formWhenNeeded record.declaration context authenticationSource]

def JointNameChoice.applies (record : JointNameChoice) (context : ChildContext) : Guard := .all [
  record.sharedRequirements context,
  record.lastTimelyDayForInitialChoice.checked "Rechtlich bestimmter letzter Tag der freien Erstbestimmung nach der Geburt dieses Kindes"
    [monthSource] fun last => .check "Die freie Erstbestimmung ist innerhalb der gesetzlichen Monatsfrist zugegangen"
      (context.birth.atTime ≤ last && record.declaration.received.atTime ≤ last)]

def JointNameChoice.name (record : JointNameChoice) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := record.applies context
  if guard.established then record.selection.name
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

/-- The ordering is the ordered list of the distinct, correctly decomposed name
    components from both parents. The collation assessment is a separate input. -/
structure AlphabeticalNames where
  first : NameAt
  second : NameAt
  atTime : Tick
  lexicalOrder : List String
  orderVerifiedUnderApplicableCollation : Evidence := .unknown
  deriving Repr

def AlphabeticalNames.bind (entry : AlphabeticalNames) (context : ChildContext) : Guard :=
  let parts := (entry.first.name.components ++ entry.second.name.components).eraseDups
  .all [context.pair monthSource,
    entry.first.matching context.family.firstParent entry.atTime firstPartSource,
    .check "Zweiter Namensbeleg ist dem zweiten rechtlichen Elternteil zugeordnet" (context.family.secondParent == some entry.second.person),
    entry.second.matching entry.second.person entry.atTime firstPartSource,
    .check "Für die alphabetische Reihenfolge liegen genau alle erforderlichen verschiedenen Namensbestandteile vor"
      (entry.lexicalOrder.length == parts.length && entry.lexicalOrder.length == entry.lexicalOrder.eraseDups.length &&
        parts.all entry.lexicalOrder.contains && entry.atTime ≤ context.assessedAt),
    fact monthSource "Für die konkrete Schreibweise der Namen ist dies die rechtlich maßgebliche alphabetische Reihenfolge"
      entry.orderVerifiedUnderApplicableCollation]

def AlphabeticalNames.calculated (entry : AlphabeticalNames) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := entry.bind context
  if guard.established then
    let first := entry.lexicalOrder.find? entry.first.name.components.contains
    let second := entry.lexicalOrder.find? entry.second.name.components.contains
    match first,second with
    | some a, some b =>
      let (lead,trail) := if entry.lexicalOrder.idxOf a ≤ entry.lexicalOrder.idxOf b then (a,b) else (b,a)
      .found ⟨lead ++ "-" ++ trail,[lead,trail]⟩
    | _, _ => .unknown
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure OneMonthFallback where
  lastTimelyDay : Datum Tick
  legallyRelevantNameDate : Datum Tick
  custody : CustodyReview
  parents : ParentsCommonName
  names : AlphabeticalNames
  noTimelyValidJointChoice : Evidence := .unknown
  potentialEarlierChoice : Option JointNameChoice := none
  deriving Repr

def OneMonthFallback.byLaw (record : OneMonthFallback) (context : ChildContext) : Guard :=
  record.lastTimelyDay.checked "Rechtlich bestimmter letzter Tag innerhalb eines Monats nach der konkreten Geburt"
    [monthSource] fun cutoff => .all [
      .check "Der geprüfte Monatsablauf liegt nach der Geburt und vor dem Bewertungszeitpunkt"
        (context.birth.atTime ≤ cutoff && cutoff < context.assessedAt),
      record.legallyRelevantNameDate.checked "Rechtlich maßgeblicher Namensstichtag für die automatische Bestimmung" [monthSource]
        (fun date => .check "Namensbelege sind dem relevanten Stichtag zugeordnet" (record.names.atTime == date)),
      record.custody.joint context record.names.atTime monthSource,
      record.parents.absence context record.names.atTime monthSource,
      record.names.bind context,
      (match record.potentialEarlierChoice with
      | some choice =>
        if choice.declaration.family != context.family then .top else
          match choice.lastTimelyDayForInitialChoice with
          | .found stated => if stated == cutoff then .top else
              fact monthSource "Für dieselbe Geburt sind zwei verschiedene letzte Tage der gesetzlichen Monatsfrist als maßgeblich belegt" .disputed
          | .disputed => fact monthSource "Der zweite Beleg zur gesetzlichen Monatsfrist derselben Geburt ist streitig" .disputed
          | .unknown => .top
      | none => .top),
      let known := match record.potentialEarlierChoice with
        | some choice => (choice.sharedRequirements context).established && choice.declaration.received.atTime ≤ cutoff
        | none => false
      fact monthSource "Bis zum rechtlich festgelegten Monatsende wurde kein wirksamer Geburtsname bestimmt"
        (if known then CaseEvidence.merge record.noTimelyValidJointChoice .no
         else record.noTimelyValidJointChoice)]

def OneMonthFallback.name (record : OneMonthFallback) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := record.byLaw context
  if guard.established then record.names.calculated context
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure ObjectionToFallback where
  madeBy : String
  statement : NameDeclaration
  rejectedName : RecordedFamilyName
  jointlyFiled : Bool := false
  actualObjectionToThisBirthName : Evidence := .unknown
  deriving Repr

def ObjectionToFallback.opensTransfer (objection : ObjectionToFallback) (record : OneMonthFallback)
    (context : ChildContext) : Guard := .all [
  context.pair objectionSource,
  .check "Ablehnender Erklärender ist einer der beiden maßgeblichen Elternteile"
    (context.family.containsParent objection.madeBy),
  objection.statement.scope context
    (if objection.jointlyFiled then context.family.parents else [objection.madeBy]) objectionSource,
  record.lastTimelyDay.checked "Ende der Monatsfrist für den abgelehnten gesetzlich bestimmten Geburtsnamen" [monthSource] fun cutoff =>
    .check "Beim Zugang der Ablehnung ist die gesetzliche Bestimmung bereits eingetreten"
      (cutoff < objection.statement.received.atTime),
  record.name context |>.checked "Der durch die Fristregel bestimmte konkrete Name" [objectionSource] (fun name =>
    .check "Die Erklärung lehnt genau den berechneten Geburtsnamen des Kindes ab"
      (name.display == objection.rejectedName.display && name.components == objection.rejectedName.components)),
  fact objectionSource "Der konkret erklärte Inhalt ist eine Ablehnung gerade dieses Geburtsnamens"
    objection.actualObjectionToThisBirthName]

structure ChoiceAssignment where
  family : Family
  originalFallback : OneMonthFallback
  objection : ObjectionToFallback
  assignedParent : String
  judgeOrder : Occurrence
  legallyEffectiveAssignment : Evidence := .unknown
  transferAfterObjectionAtSharedTick : Evidence := .unknown
  lastDay : Datum (Option Tick)
  deriving Repr

def ChoiceAssignment.effective (order : ChoiceAssignment) (context : ChildContext) : Guard := .all [
  order.objection.opensTransfer order.originalFallback context,
  .check "Gerichtliche Übertragung betrifft genau dieses Kind und einen seiner rechtlichen Elternteile"
    (order.family == context.family && context.family.containsParent order.assignedParent && !order.judgeOrder.name.isEmpty),
  order.judgeOrder.observed context.assessedAt "Gerichtliche Übertragung des Bestimmungsrechts auf diesen Elternteil" [objectionSource],
  PaidBusinessManagement.chronology objectionSource [order.objection.statement.received,order.judgeOrder],
  PaidBusinessManagement.ordered objectionSource "Die wirksame Übertragung folgt der konkret zugeordneten Ablehnung"
    order.objection.statement.received order.judgeOrder order.transferAfterObjectionAtSharedTick,
  fact objectionSource "Die gerichtliche Entscheidung ist im geprüften Umfang wirksam geworden" order.legallyEffectiveAssignment]

def ChoiceAssignment.mayImposeDeadline (order : ChoiceAssignment) (context : ChildContext) : Guard :=
  order.effective context

def ChoiceAssignment.allowsChoiceAt (order : ChoiceAssignment) (declaration : NameDeclaration)
    (afterOrderAtSharedTick : Evidence) : Guard := .all [
  PaidBusinessManagement.chronology courtChoiceSource [order.judgeOrder,declaration.act,declaration.received],
  PaidBusinessManagement.ordered courtChoiceSource "Die Ausübung erfolgt nach dem Wirksamwerden des übertragenen Bestimmungsrechts"
    order.judgeOrder declaration.act afterOrderAtSharedTick,
  order.lastDay.checked "Belegte gerichtliche Frist für genau dieses Bestimmungsrecht" [courtDeadlineSource] fun
    | none => .top
    | some last => .check "Die Ausübung liegt innerhalb der rechtlich bestimmten Frist" (declaration.received.atTime ≤ last)]

structure AssignedChoice where
  assignment : ChoiceAssignment
  declaration : NameDeclaration
  currentParents : ParentsCommonName
  selection : DeterminationKind
  registration : BirthRecording
  child : ChildParticipation
  exercisedAfterOrderAtSharedTick : Evidence := .unknown
  deriving Repr

def AssignedChoice.valid (selection : AssignedChoice) (context : ChildContext) : Guard :=
  match context.family.secondParent with
  | none => context.pair courtChoiceSource
  | some second => .all [selection.assignment.effective context,
    selection.assignment.allowsChoiceAt selection.declaration selection.exercisedAfterOrderAtSharedTick,
    selection.currentParents.absence context selection.declaration.act.atTime courtChoiceSource,
    selection.declaration.scope context [selection.assignment.assignedParent] courtChoiceSource,
    selection.selection.legalComponents context.family.firstParent second selection.declaration.act.atTime courtChoiceSource,
    selection.registration.formWhenNeeded selection.declaration context authenticationSource,
    selection.child.requireFromFive selection.declaration context true courtChoiceSource]

def AssignedChoice.name (selection : AssignedChoice) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := selection.valid context
  if guard.established then selection.selection.name
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure ExpiredAssignment where
  assignment : ChoiceAssignment
  noEffectiveChoiceByDeadline : Evidence := .unknown
  possibleExercise : Option AssignedChoice := none
  deriving Repr

def ExpiredAssignment.reappliesFallback (record : ExpiredAssignment) (context : ChildContext) : Guard :=
  .all [record.assignment.effective context,
    record.assignment.lastDay.checked "Letzter zulässiger Zeitpunkt der gerichtlich zugewiesenen Bestimmung" [courtFallbackSource] fun
      | none => .bottom
      | some last => .all [
        .check "Die Frist endet nach Übertragung des Rechts und ist beim Bewertungszeitpunkt abgelaufen"
          (record.assignment.judgeOrder.atTime ≤ last && last < context.assessedAt),
        let known := match record.possibleExercise with
          | some choice => choice.assignment.judgeOrder.name == record.assignment.judgeOrder.name &&
              choice.assignment.judgeOrder.atTime == record.assignment.judgeOrder.atTime &&
              (choice.valid context).established && choice.declaration.received.atTime ≤ last
          | none => false
        fact courtFallbackSource "Das konkrete Bestimmungsrecht wurde bis zum Ablauf der gerichtlichen Frist nicht wirksam ausgeübt"
          (if known then CaseEvidence.merge record.noEffectiveChoiceByDeadline .no else record.noEffectiveChoiceByDeadline)]]
def ExpiredAssignment.name (record : ExpiredAssignment) (context : ChildContext) : Datum RecordedFamilyName :=
  let assessed := record.reappliesFallback context
  if assessed.established then record.assignment.originalFallback.name context
  else if assessed.gaps.any (·.evidence == .disputed) then .disputed else .unknown

inductive EarlierDetermination where
  | joint (performed : JointNameChoice)
  | assigned (performed : AssignedChoice)
  deriving Repr

def EarlierDetermination.givenName (previous : EarlierDetermination) (older : ChildContext) : Datum RecordedFamilyName :=
  match previous with
  | .joint performed => performed.name older
  | .assigned performed => performed.name older

def laterCommonChild (older younger : ChildContext) : Guard :=
  .all [older.pair siblingsSource, younger.pair siblingsSource,
    .check "Das zweite Kind wurde später geboren und hat dieselben beiden rechtlichen Eltern"
      (older.family.child != younger.family.child && older.birth.atTime < younger.birth.atTime &&
        older.family.parents.all younger.family.parents.contains && older.assessedAt ≤ younger.assessedAt)]

def laterSiblingGoverned (older younger : ChildContext) (previous : EarlierDetermination) : Guard :=
  .all [laterCommonChild older younger,
    match previous with | .joint performed => performed.applies older | .assigned performed => performed.valid older]

def nameForLaterSibling (older younger : ChildContext) (previous : EarlierDetermination) : Datum RecordedFamilyName :=
  let shared := laterSiblingGoverned older younger previous
  if shared.established then previous.givenName older else .unknown

end GermanLegalLean.BGB.ChildBirthNames
