import GermanLegalLean.Statutes.BGB.PerformanceBreach
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.JointTestamentaryExecutors

open PerformanceBreach (Occurrence)
open TestamentaryExecutorAppointment (OfficeKey)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)

abbrev jointSource := "bgb.2224.1.1.joint-management-by-multiple-executors"
abbrev disagreementSource := "bgb.2224.1.1.probate-court-resolves-disagreement"
abbrev remainingSource := "bgb.2224.1.2.remaining-executors-continue-on-vacancy"
abbrev alternativeSource := "bgb.2224.1.3.testator-may-make-different-orders"
abbrev preservationSource := "bgb.2224.2.1.independent-necessary-preservation-of-jointly-managed-asset"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (refs : List String) (g : Guard) (t : Tick) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then some t else none⟩

private def sameEstate (a b : OfficeKey) : Bool :=
  a.caseId == b.caseId && a.estate == b.estate && a.testator == b.testator && a.fall == b.fall

structure Member where
  office : OfficeState
  body : String
  assignedToThisJointFunction : Evidence := .unknown
  deriving Repr

structure Group where
  context : TestamentaryExecutorAppointment.Context
  id : String
  business : String
  atTime : Tick
  members : List Member
  rosterComplete : Evidence := .unknown
  deriving Repr

def Group.scope (g : Group) (source : String) : Guard :=
  let names := g.members.map (·.office.accepted.person)
  .all [g.context.bound [source],
    .check "Vollstreckergruppe, gemeinsame Aufgabe und Stichtag sind bestimmt"
      (!g.id.isEmpty && !g.business.isEmpty && g.context.fall ≤ g.atTime && g.atTime ≤ g.context.asOf),
    if names.eraseDups.length != names.length then
      fact source "Dieselbe Person ist in der Gruppe mehrfach als Amtsinhaber erfasst" .disputed
    else .top]

def Member.named (m : Member) (g : Group) (source : String) : Guard :=
  let o := m.office
  .all [o.context.bound [source],
    .check "Die Amtsstellung bezieht sich auf diesen gemeinsamen Auftrag in demselben Erbfall und Bewertungszeitpunkt"
      (m.body == g.id && sameEstate o.context.key g.context.key && o.atTime == g.atTime &&
        !o.ref.id.isEmpty && !o.ref.person.isEmpty && o.ref.person != g.context.will.testator),
    fact source "Die bezeichnete Amtsstellung ist der gemeinsamen Funktion rechtlich zugeordnet" m.assignedToThisJointFunction]

def Member.active (m : Member) (g : Group) (source : String) : Guard :=
  .all [m.named g source,m.office.operative [source]]

def Member.acceptedBefore (m : Member) (t : Tick) (source : String) : Guard :=
  let acceptance := m.office.accepted.accepted
  .all [acceptance.byTime "Die wirksame Annahme dieser Ernennung ist bis zum Ereignis belegt" t [source],
    if acceptance.time == some t then gap source "Amtsannahme und geprüftes Ereignis an derselben Zeitmarke sind geordnet"
    else .top]

def Group.activeMembers (g : Group) (source : String) : List Member :=
  g.members.filter fun m => (m.active g source).established

def Group.activeMember (g : Group) (ref : AppointmentRef) (source : String) : Guard :=
  match g.members.find? (·.office.ref == ref) with
  | some m => m.active g source
  | none => if g.rosterComplete == .yes then .bottom
    else gap source "Die konkret bezeichnete Amtsstellung ist für diese gemeinsame Aufgabe geprüft"

def Group.memberAcceptedBefore (g : Group) (ref : AppointmentRef) (t : Tick) (source : String) : Guard :=
  match g.members.find? (·.office.ref == ref) with
  | some m => .all [m.active g source,m.acceptedBefore t source]
  | none => g.activeMember ref source

def Group.complete (g : Group) (source : String) : Guard := .all [g.scope source,
  fact source "Vollständige Zusammensetzung der Gruppe für diesen Auftrag ist rechtlich geprüft"
    (if g.rosterComplete == .no then .unknown else g.rosterComplete),
  .all (g.members.map fun m => .all [m.named g source,
    match m.office.stillHoldsThisOfficeAtTime with
    | .yes => m.active g source
    | .no => .top
    | status => fact source "Zum Stichtag besteht oder fehlt die konkrete Amtsstellung nachweislich" status])]

def Group.several (g : Group) (source : String) : Guard :=
  let count := (g.activeMembers source).length
  .all [g.scope source,
    if 2 ≤ count then .check "Mindestens zwei bezeichnete Personen üben das gemeinsame Amt aus" true
    else if (g.complete source).established then .bottom
    else gap source "Mindestens zwei aktive Amtsinhaber sind für diesen gemeinsamen Auftrag festgestellt"]

inductive DecisionDomain where
  | administration | dispute | vacancy
  deriving BEq, Repr

structure DirectionReview where
  group : String
  estate : OfficeKey
  matter : String
  domain : DecisionDomain
  determinedAt : Tick
  examinedAndApplies : Evidence := .unknown
  deriving Repr

inductive Arrangement where
  | statutory (review : DirectionReview)
  | different (review : DirectionReview) (instrumentAndClause : String)
  | unknown | disputed
  deriving Repr

def DirectionReview.bound (d : DirectionReview) (g : Group) (kind : DecisionDomain) : Guard :=
  if d.group != g.id || d.estate != g.context.key || d.matter != g.business ||
      d.domain != kind || d.determinedAt != g.atTime then
    gap alternativeSource "Auslegungsbefund betrifft diesen Erbfall, diesen Prüfgegenstand und die konkrete Verfahrensfrage"
  else fact alternativeSource "Die testamentarischen Anordnungen für die bezeichnete Frage sind vollständig geprüft"
    d.examinedAndApplies

def Arrangement.usesDefault (a : Arrangement) (g : Group) (kind : DecisionDomain) : Guard :=
  match a with
  | .statutory d => d.bound g kind
  | .different d label =>
    let declared := d.bound g kind
    if declared.established && !label.isEmpty then .deny declared
    else if declared.gaps.any (·.evidence == .disputed) then
      fact alternativeSource "Abweichende Anordnung ist streitig" .disputed
    else gap alternativeSource "Geltung des gesetzlichen Grundmodells ist geklärt"
  | .unknown => gap alternativeSource "Geltung einer anderen Bestimmung des Erblassers ist geprüft"
  | .disputed => fact alternativeSource "Geltung einer anderen Bestimmung des Erblassers ist streitig" .disputed

def Arrangement.otherApplies (a : Arrangement) (g : Group) (kind : DecisionDomain) : Guard :=
  .all [g.scope alternativeSource,match a with
    | .statutory d =>
      let assessed := d.bound g kind
      if assessed.established then .deny assessed
      else gap alternativeSource "Die abweichende Anordnung ist für genau diese Frage geprüft"
    | .different d label => .all [d.bound g kind,
        .check "Die abweichende testamentarische Anordnung ist konkret bezeichnet" !label.isEmpty]
    | .unknown => gap alternativeSource "Eine für diese Frage wirksame andere Anordnung ist belegt"
    | .disputed => fact alternativeSource "Eine andere Anordnung ist streitig" .disputed]

def Group.jointAdministration (g : Group) (a : Arrangement) : Guard :=
  .all [g.several jointSource,a.usesDefault g .administration]

def Group.administrationFindings (g : Group) (a : Arrangement) : List (Branch String) := [
  emit "2224-executors-in-the-same-assignment-administer-jointly" g.business
    "Die betreffenden Testamentsvollstrecker führen dieses Amt gemeinschaftlich."
    [jointSource,alternativeSource] (g.jointAdministration a) g.atTime,
  emit "2224-testator-provided-a-different-rule-for-the-assigned-function" g.business
    "Für die bezeichnete Frage gilt eine wirksame abweichende Anordnung des Erblassers."
    [alternativeSource] (a.otherApplies g .administration) g.atTime]

structure Disagreement where
  group : String
  ofFirst : AppointmentRef
  ofSecond : AppointmentRef
  firstProposal : String
  secondProposal : String
  issue : String
  raised : Occurrence
  bothDisagreeAsRelatedCoexecutorsAtTheEvent : Evidence := .unknown
  deriving Repr

def Disagreement.mayDecide (d : Disagreement) (g : Group) (a : Arrangement) : Guard := .all [
  g.several disagreementSource,a.usesDefault g .dispute,
  g.memberAcceptedBefore d.ofFirst d.raised.atTime disagreementSource,
  g.memberAcceptedBefore d.ofSecond d.raised.atTime disagreementSource,
  .check "Die Meinungsverschiedenheit betrifft zwei verschiedene Amtsinhaber, dieselbe Aufgabe und konkrete Alternativen"
    (d.group == g.id && d.ofFirst.person != d.ofSecond.person && d.issue == g.business &&
      !d.firstProposal.isEmpty && !d.secondProposal.isEmpty && d.firstProposal != d.secondProposal && !d.raised.name.isEmpty),
  d.raised.observed g.atTime "Konkrete Meinungsverschiedenheit ist aufgetreten" [disagreementSource],
  fact disagreementSource "Beide waren zu dieser Frage gemeinsam zuständig und hatten entgegengesetzte Positionen"
    d.bothDisagreeAsRelatedCoexecutorsAtTheEvent]

structure ProbateDecision where
  group : String
  court : String
  disagreement : String
  resolution : String
  effect : Occurrence
  operativeInThisSpecificDispute : Evidence := .unknown
  deriving Repr

def ProbateDecision.resolves (q : ProbateDecision) (d : Disagreement) (g : Group) (a : Arrangement) : Guard :=
  .all [d.mayDecide g a,g.context.courtIdentified q.court [disagreementSource],
    .check "Gerichtliche Entscheidung betrifft genau diese Meinungsverschiedenheit und bestimmt eine konkrete Lösung"
      (q.group == g.id && q.disagreement == d.raised.name && !q.resolution.isEmpty && !q.effect.name.isEmpty &&
        d.raised.atTime ≤ q.effect.atTime),
    q.effect.observed g.atTime "Wirksamwerden der konkreten gerichtlichen Entscheidung" [disagreementSource],
    if q.effect.name == d.raised.name && q.effect.established == .yes && d.raised.established == .yes then
      fact disagreementSource "Der Streit und seine gerichtliche Entscheidung sind unter derselben Ereigniskennung belegt" .disputed
    else .top,
    fact disagreementSource "Die richterliche Entscheidung regelt den genau bezeichneten Streit mit Rechtswirkung"
      q.operativeInThisSpecificDispute]

def Disagreement.findings (d : Disagreement) (g : Group) (a : Arrangement)
    (decision : Option ProbateDecision := none) : List (Branch String) := [
  emit "2224-probate-court-is-to-resolve-the-specific-disagreement" d.issue
    "Über die bezeichnete Meinungsverschiedenheit der Testamentsvollstrecker entscheidet das Nachlassgericht."
    [disagreementSource,alternativeSource] (d.mayDecide g a) d.raised.atTime,
  emit "2224-the-identified-court-order-effectively-resolved-the-disagreement" d.issue
    "Das Nachlassgericht hat die genau bezeichnete Meinungsverschiedenheit rechtswirksam entschieden."
    [disagreementSource] (match decision with
     | some q => q.resolves d g a
     | none => gap disagreementSource "Wirksame Entscheidung über die bezeichnete Meinungsverschiedenheit liegt vor")
    (decision.map (·.effect.atTime) |>.getD g.atTime)]

structure Vacancy where
  group : String
  formerMember : AppointmentRef
  gone : Occurrence
  eliminatedExactlyThisJointOffice : Evidence := .unknown
  deriving Repr

def Vacancy.established (v : Vacancy) (g : Group) : Guard :=
  let source := remainingSource
  .all [g.scope source,
    .check "Wegfall ist dem bezeichneten gemeinsamen Amt und Erbfall zugeordnet"
      (v.group == g.id && !v.gone.name.isEmpty && g.context.fall ≤ v.gone.atTime),
    v.gone.observed g.atTime "Tatsächlicher Wegfall des Mitglieds" [source],
    (match g.members.find? (·.office.ref == v.formerMember) with
     | none => gap source "Frühere Zugehörigkeit gerade dieses Amts ist belegt"
     | some m =>
       let belongs := m.named g source
       let acceptance := m.office.accepted.accepted
       let accepted := m.office.accepted.established m.office.context m.office.ref.person [source]
       let laterAcceptance := accepted.established && (acceptance.time.any (v.gone.atTime < ·))
       .all [belongs,
         if belongs.established && v.gone.established == .yes && v.gone.atTime ≤ g.atTime &&
             v.eliminatedExactlyThisJointOffice == .yes &&
             (laterAcceptance || m.office.stillHoldsThisOfficeAtTime == .yes || m.office.stillHoldsThisOfficeAtTime == .disputed) then
           fact source "Der belegte Wegfall und die fortdauernde Amtsführung derselben Ernennung sind streitig" .disputed
         else if accepted.established && acceptance.time == some v.gone.atTime then
           gap source "Reihenfolge von Amtsannahme und Wegfall an derselben Zeitmarke ist geklärt"
         else .top]),
    fact source "Das Ereignis beseitigte genau diese Stellung in der Gruppe" v.eliminatedExactlyThisJointOffice]

def Vacancy.currentCandidates (v : Vacancy) (g : Group) : List Member :=
  (g.activeMembers remainingSource).filter (·.office.ref != v.formerMember)

def Vacancy.remainingMembers (v : Vacancy) (g : Group) : List Member :=
  (v.currentCandidates g).filter fun m => (m.acceptedBefore v.gone.atTime remainingSource).established

def Vacancy.remainingContinue (v : Vacancy) (g : Group) (a : Arrangement) : Guard := .all [
  v.established g,g.complete remainingSource,a.usesDefault g .vacancy,
  .any ((v.currentCandidates g).map (·.acceptedBefore v.gone.atTime remainingSource))]

def Vacancy.finding (v : Vacancy) (g : Group) (a : Arrangement) : Branch String :=
  let names := (v.remainingMembers g).map (·.office.accepted.person)
  let text := match names with
    | [] => "Die Fortführung durch die beim Wegfall bereits amtierenden Vollstrecker ist zum Stichtag zu prüfen."
    | _ => s!"Die beim Wegfall bereits amtierenden Personen {String.intercalate ", " names} führen diese Aufgabe am Stichtag fort."
  emit "2224-remaining-executors-alone-continue-the-specified-assignment" g.business
    text
    [remainingSource,alternativeSource] (v.remainingContinue g a) g.atTime

structure Preservation where
  group : String
  byMember : AppointmentRef
  asset : String
  action : String
  belongsToJointlyAdministeredEstateAtAction : Evidence := .unknown
  measureNecessaryForPreservation : Evidence := .unknown
  deriving Repr

def Preservation.mayActAlone (p : Preservation) (g : Group) : Guard := .all [
  g.several preservationSource,g.activeMember p.byMember preservationSource,
  .check "Maßregel und Gegenstand gehören zur bezeichneten gemeinsamen Testamentsvollstreckung"
    (p.group == g.id && !p.asset.isEmpty && !p.action.isEmpty),
  fact preservationSource "Genau dieser Nachlassgegenstand unterliegt der gemeinschaftlichen Verwaltung"
    p.belongsToJointlyAdministeredEstateAtAction,
  fact preservationSource "Gerade diese Maßregel ist für die Erhaltung dieses Gegenstands notwendig"
    p.measureNecessaryForPreservation]

def Preservation.finding (p : Preservation) (g : Group) : Branch String :=
  emit "2224-individual-executor-may-take-the-necessary-preservation-measure" p.action
    "Der bezeichnete Testamentsvollstrecker darf die notwendige Erhaltungsmaßregel ohne Zustimmung der anderen treffen."
    [preservationSource] (p.mayActAlone g) g.atTime

namespace Examples

open InheritanceAcceptance (Observed)
open TestamentaryExecutorLitigation.Examples (office)

private def second : OfficeState :=
  let ctx := {office.context with clause := "Gemeinsame Amtsführung L42"}
  ⟨ctx,⟨ctx.key,"Till Brede","Ernennung R91",Observed.at 495,.yes⟩,office.atTime,.yes⟩

private def g : Group := ⟨office.context,"Auftrag G15","Gemeinsam verwaltete Werkstatt W2",office.atTime,
  [⟨office,"Auftrag G15",.yes⟩,⟨second,"Auftrag G15",.yes⟩],.yes⟩

private def checked (kind : DecisionDomain) : DirectionReview :=
  ⟨g.id,g.context.key,g.business,kind,g.atTime,.yes⟩

private def noAlternative (kind : DecisionDomain) : Arrangement := .statutory (checked kind)
private def alternate : Arrangement := .different (checked .administration) "Zusatztestament V31 benennt Einzelzuständigkeit"

private def dispute : Disagreement :=
  ⟨g.id,office.ref,second.ref,"Lagerung beenden","Lagerung verlängern",g.business,⟨"Uneinigkeit U68",760,.yes⟩,.yes⟩
private def courtDecision : ProbateDecision := ⟨g.id,g.context.probateCourt,dispute.raised.name,"Lagerung verlängern",
  ⟨"Wirksame Entscheidung L31",850,.yes⟩,.yes⟩

private def oneLeft : Group := {g with members := [⟨office,g.id,.yes⟩,
  ⟨{second with stillHoldsThisOfficeAtTime := .no},g.id,.yes⟩]}
private def vacated : Vacancy := ⟨g.id,second.ref,⟨"Nachgewiesener Wegfall W16",805,.yes⟩,.yes⟩
private def replacement : OfficeState :=
  let c := {office.context with clause := "Gesonderte spätere Ernennung E55"}
  ⟨c,⟨c.key,"Fjodor Grit", "Ernennung E55",Observed.at 870,.yes⟩,office.atTime,.yes⟩
private def withReplacement : Group := {oneLeft with members := oneLeft.members ++ [⟨replacement,g.id,.yes⟩]}

private def neverAcceptedThenLeft : Group :=
  let absent := {second with accepted.accepted := Observed.absent,stillHoldsThisOfficeAtTime := .no}
  {g with members := [⟨office,g.id,.yes⟩,⟨absent,g.id,.yes⟩]}

private def ineffectiveAcceptance : Group :=
  let inactive := {second with accepted.effectiveForThisAppointment := .no,stillHoldsThisOfficeAtTime := .no}
  {g with members := [⟨office,g.id,.yes⟩,⟨inactive,g.id,.yes⟩]}

private def preserve : Preservation := ⟨g.id,office.ref,"Druckmaschine D3","Werkstattdach zum Schutz der Maschine abdichten",.yes,.yes⟩
private def openGuard (r : Guard) : Bool := !r.established && !r.established false

set_option maxRecDepth 19000
set_option maxHeartbeats 44000000

theorem joint_administration_needs_two_executors_for_the_same_function_and_allows_a_valid_alternative :
    (g.jointAdministration (noAlternative .administration)).established &&
    (g.jointAdministration alternate).established false && (alternate.otherApplies g .administration).established &&
    (oneLeft.jointAdministration (noAlternative .administration)).established false &&
    openGuard (g.jointAdministration .unknown) &&
    openGuard (g.jointAdministration (noAlternative .dispute)) := by decide

theorem the_court_resolves_the_identified_dispute_only_after_a_proven_effective_order :
    (dispute.mayDecide g (noAlternative .dispute)).established &&
    (courtDecision.resolves dispute g (noAlternative .dispute)).established &&
    ({courtDecision with court := "Ein anderes Gericht"}.resolves dispute g (noAlternative .dispute)).established false &&
    ({courtDecision with effect.atTime := 730}.resolves dispute g (noAlternative .dispute)).established false &&
    ({dispute with raised.atTime := 480}.mayDecide g (noAlternative .dispute)).established false &&
    ({courtDecision with effect.name := dispute.raised.name}.resolves dispute g (noAlternative .dispute)).gaps.any (·.evidence == Evidence.disputed) &&
    openGuard ({courtDecision with operativeInThisSpecificDispute := .unknown}.resolves dispute g (noAlternative .dispute)) &&
    ({dispute with ofSecond := office.ref}.mayDecide g (noAlternative .dispute)).established false := by decide

theorem the_survivors_continue_when_the_identified_member_actually_leaves :
    (vacated.remainingContinue oneLeft (noAlternative .vacancy)).established &&
    (vacated.remainingContinue g (noAlternative .vacancy)).gaps.any (·.evidence == .disputed) &&
    ({vacated with gone.atTime := 480}.remainingContinue oneLeft (noAlternative .vacancy)).gaps.any (·.evidence == Evidence.disputed) &&
    ({vacated with gone.atTime := 480}.remainingContinue ineffectiveAcceptance (noAlternative .vacancy)).established &&
    (vacated.remainingContinue neverAcceptedThenLeft (noAlternative .vacancy)).established &&
    openGuard (vacated.remainingContinue {oneLeft with rosterComplete := .unknown} (noAlternative .vacancy)) &&
    (vacated.remainingContinue oneLeft (.different (checked .vacancy) "Abweichender Nachfolger Z29")).established false := by decide

theorem a_person_with_a_later_appointment_is_not_an_incumbent_continuing_after_the_vacancy :
    let resigned := {office with stillHoldsThisOfficeAtTime := .no}
    let noOriginalRemaining := {withReplacement with members := ⟨resigned,g.id,.yes⟩ :: withReplacement.members.drop 1}
    (vacated.remainingContinue withReplacement (noAlternative .vacancy)).established &&
    (vacated.remainingMembers withReplacement).map (·.office.ref) == [office.ref] &&
    (vacated.remainingContinue noOriginalRemaining (noAlternative .vacancy)).established false := by decide

theorem necessary_preservation_by_one_does_not_require_the_other_members_consent :
    (preserve.mayActAlone g).established &&
    ({preserve with measureNecessaryForPreservation := .no}.mayActAlone g).established false &&
    ({preserve with belongsToJointlyAdministeredEstateAtAction := .no}.mayActAlone g).established false &&
    openGuard ({preserve with measureNecessaryForPreservation := .unknown}.mayActAlone g) &&
    ({preserve with byMember := second.ref}.mayActAlone oneLeft).established false := by decide

private def row (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"JTE-" ++ id,description,findings,some g.atTime,[],
    ["Die gemeinsame Verwaltung und mögliche Anordnungen des Erblassers sind an den konkreten Gegenstand gebunden."]⟩

def cases : List PackageCase := [
  row "JOINT" "Zwei bezeichnete Testamentsvollstrecker sind für den gemeinsamen Auftrag im Amt."
    (g.administrationFindings (noAlternative .administration)),
  row "ALTERNATE" "Eine wirksame andere Anordnung des Erblassers legt für diese Aufgabe eine Einzelzuständigkeit fest."
    (g.administrationFindings alternate),
  row "DISPUTE" "Zwei gemeinsam in der Werkstattverwaltung tätige Testamentsvollstrecker sind sich über die Lagerung uneinig."
    (dispute.findings g (noAlternative .dispute)),
  row "DECISION" "Das zuständige Nachlassgericht hat die konkrete Meinungsverschiedenheit durch wirksame Entscheidung geregelt."
    (dispute.findings g (noAlternative .dispute) (some courtDecision)),
  row "FOREIGN-DECISION" "Eine Entscheidung liegt vor, stammt aber von einem anderen Gericht."
    (dispute.findings g (noAlternative .dispute) (some {courtDecision with court := "Anderes Gericht"})),
  row "DISPUTE-BEFORE-ASSUMPTION" "Die Meinungsverschiedenheit liegt vor der wirksamen Annahme des Amts durch den zweiten Vollstrecker."
    ({dispute with raised.atTime := 480}.findings g (noAlternative .dispute)),
  row "SAME-EVENT-ID" "Für den Streit und die gerichtliche Entscheidung ist dieselbe Ereigniskennung angegeben."
    (dispute.findings g (noAlternative .dispute) (some {courtDecision with effect.name := dispute.raised.name})),
  row "REMAINING" "Für den gemeinsamen Auftrag ist ein Amtsinhaber weggefallen. Der verbleibende Testamentsvollstrecker führt ihn fort."
    [vacated.finding oneLeft (noAlternative .vacancy)],
  row "UNRESOLVED-REMAINING" "Ein Mitglied ist ausgeschieden. Die Vollständigkeit der verbleibenden Amtsinhaber ist offen."
    [vacated.finding {oneLeft with rosterComplete := .unknown} (noAlternative .vacancy)],
  row "VACANCY-BEFORE-ACCEPTANCE-CLAIMED" "Für dieselbe Ernennung sind ein früheres Wegfallen und eine später wirksame Amtsannahme belegt."
    [{vacated with gone.atTime := 480}.finding oneLeft (noAlternative .vacancy)],
  row "AFTER-REPLACEMENT" "Zum späteren Stichtag ist auch ein gesondert ernannter Ersatzvollstrecker im Amt. Der ursprüngliche verbleibende Vollstrecker führt seine Aufgabe nach dem Wegfall fort."
    [vacated.finding withReplacement (noAlternative .vacancy)],
  row "PRESERVE" "Zum Erhalt der gemeinschaftlich verwalteten Druckmaschine ist eine konkrete notwendige Maßregel belegt."
    [preserve.finding g],
  row "ORDINARY-ACT" "Die Maßnahme betrifft die Druckmaschine, ist für ihre Erhaltung aber nicht notwendig."
    [{preserve with measureNecessaryForPreservation := .no}.finding g]]

end Examples

def package : Package :=
  ⟨"joint-testamentary-executors","Führung des gemeinsamen Amts nach § 2224 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentaryExecutors
