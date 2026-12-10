import GermanLegalLean.Statutes.BGB.JointTestamentForms
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.JointTestamentMutualAppointment

open JointTestamentForms (JointInstrument Originator)
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)
open TestamentaryDesignations (Will)

abbrev successorSource := "bgb.2269.1.1.default-third-party-is-heir-of-last-dying-spouse-for-the-whole-estate"
abbrev legacySource := "bgb.2269.2.1.default-deferred-legacy-accrues-only-on-death-of-surviving-spouse"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

inductive Interpretation where
  | doubtAfterReview (interpretationActuallyRemainsDoubtful : Evidence)
  | settledAfterReview (clearIndividualMeaning : Evidence)
  | unknown | disputed
  deriving Repr

def Interpretation.permitsFallback (i : Interpretation) (source : String) : Guard :=
  let expected := fun label e => fact source label (if e == .no then .unknown else e)
  match i with
  | .doubtAfterReview e => expected "Die Auslegung der konkret geprüften Anordnung führt nach vollständiger Prüfung zur gesetzlichen Zweifelslage" e
  | .settledAfterReview e => .deny (expected "Eine konkrete, bereits feststehende Bedeutung entscheidet den Fall ohne die Zweifelsregel" e)
  | .unknown => gap source "Die rechtlich erhebliche Zweifelslage der konkreten Anordnung ist geprüft"
  | .disputed => fact source "Der Auslegungsbefund der konkreten Anordnung ist streitig" .disputed

structure HeirAppointment where
  testament : String
  clause : String
  author : String
  appointed : String
  isActuallyAppointmentAsHeir : Evidence := .unknown
  deriving Repr

def HeirAppointment.namesOther (h : HeirAppointment) (j : JointInstrument) (who : Originator) (source : String) : Guard :=
  let author := (j.part who).will.testator
  let other := (j.part who.other).will.testator
  .all [.check "Erbeinsetzung betrifft das gemeinsame Testament, die bezeichnete Person und den anderen Ehegatten"
      (h.testament == j.subject && !h.clause.isEmpty && h.author == author && h.appointed == other),
    fact source "Diese Klausel setzt die konkret bezeichnete andere Person als Erbin oder Erben ein" h.isActuallyAppointmentAsHeir]

structure ThirdPartyDesignation where
  testament : String
  clause : String
  third : String
  appliesToEstatesOfBothParties : Evidence := .unknown
  appliesOnDeathOfSurvivingParty : Evidence := .unknown
  jointlyDeterminedThisDesignation : Evidence := .unknown
  deriving Repr

structure MutualAppointment where
  joint : JointInstrument
  previouslyOperative : Evidence := .unknown
  firstAppointment : HeirAppointment
  secondAppointment : HeirAppointment
  thirdParty : ThirdPartyDesignation
  deriving Repr

def MutualAppointment.arrangement (m : MutualAppointment) (source : String) : Guard :=
  let j := m.joint
  let d := m.thirdParty
  .all [j.qualified source,
    fact source "Die sonstigen Voraussetzungen der bezeichneten gemeinschaftlichen Grundanordnung sind geprüft"
      m.previouslyOperative,
    m.firstAppointment.namesOther j .first source,m.secondAppointment.namesOther j .second source,
    .check "Zuweisung des beiderseitigen Nachlasses betrifft genau dieses Testament und einen bezeichneten Dritten"
      (d.testament == j.subject && !d.clause.isEmpty && !d.third.isEmpty &&
        d.third != j.first.will.testator && d.third != j.second.will.testator),
    fact source "Die Anordnung betrifft den beiderseitigen Nachlass im bezeichneten Umfang" d.appliesToEstatesOfBothParties,
    fact source "Die Anordnung erfasst gerade den Tod des überlebenden Testierenden" d.appliesOnDeathOfSurvivingParty,
    fact source "Beide Erklärungen tragen diese gemeinsame Anordnung zum beiderseitigen Nachlass"
      d.jointlyDeterminedThisDesignation]

structure DeathProof where
  person : String
  death : Occurrence
  actualDeath : Evidence := .unknown
  deriving Repr

def DeathProof.bound (d : DeathProof) (j : JointInstrument) (who : Originator) (source : String) : Guard := .all [
  .check "Todesergebnis betrifft die genau bezeichnete testierende Person"
    (d.person == (j.part who).will.testator && !d.death.name.isEmpty),
  d.death.observed j.asOf "Tatsächlicher Tod der zugeordneten Person" [source],
  fact source "Dieser Todesfall ist für die geprüfte erbrechtliche Wirkung festgestellt" d.actualDeath,
  match (j.part who).will.executed.time with
  | some signed =>
    if signed == d.death.atTime then gap source "Die zeitliche Reihenfolge von persönlicher Errichtung und Tod ist am selben Zeitmarker bestimmt"
    else if d.death.atTime < signed && (j.part who).will.executed.occurred == .yes &&
      d.death.established == .yes && d.actualDeath == .yes then
      fact source "Der belegte Tod derselben Person liegt vor ihrer ebenfalls belegten persönlichen Errichtung" .disputed
    else .check "Dieser Tod folgt auf die persönliche Errichtung" (signed < d.death.atTime)
  | none => gap source "Todeszeitpunkt und persönlicher Errichtungsvorgang sind zeitlich verbunden"]

structure SuccessionChronology where
  earlier : Originator
  diedFirst : DeathProof
  diedLast : DeathProof
  deriving Repr

def SuccessionChronology.firstDeathAfterJointExecution (c : SuccessionChronology) (j : JointInstrument)
    (source : String) : Guard :=
  let a := j.first.will.executed
  let b := j.second.will.executed
  match a.time,b.time with
  | some first,some second =>
    let jointlyExecutedAt := max first second
    if jointlyExecutedAt == c.diedFirst.death.atTime then
      gap source "Reihenfolge des letzten persönlichen Errichtungsbeitrags und des ersten Todesfalls am selben Zeitmarker"
    else if c.diedFirst.death.atTime < jointlyExecutedAt && c.diedFirst.death.established == .yes &&
      c.diedFirst.actualDeath == .yes && a.occurred == .yes && b.occurred == .yes then
      fact source "Der erste belegte Tod liegt vor einem ebenfalls belegten Beitrag desselben als gemeinschaftlich errichtet bezeichneten Testaments" .disputed
    else .check "Beide persönlichen Errichtungsbeiträge liegen vor dem ersten Erbfall" (jointlyExecutedAt < c.diedFirst.death.atTime)
  | _,_ => gap source "Zeitpunkte beider persönlichen Errichtungsbeiträge sind dem ersten Erbfall zugeordnet"

def SuccessionChronology.laterDeath (c : SuccessionChronology) (j : JointInstrument) (source : String) : Guard := .all [
  c.diedFirst.bound j c.earlier source,c.diedLast.bound j c.earlier.other source,
  c.firstDeathAfterJointExecution j source,
  (if c.diedFirst.death.name == c.diedLast.death.name then
    fact source "Zwei als verschieden belegte Todesfälle verwenden dieselbe Ereigniskennung" .disputed
   else .top),
  if c.diedFirst.death.atTime == c.diedLast.death.atTime then
    gap source "Reihenfolge beider Todesfälle am gleichen Zeitmarker ist bestimmt"
  else .check "Die benannte Person überlebte den zuerst verstorbenen Ehegatten" (c.diedFirst.death.atTime < c.diedLast.death.atTime)]

structure ThirdPartySuccession where
  arrangement : MutualAppointment
  interpretation : Interpretation := .unknown
  chronology : Option SuccessionChronology := none
  deriving Repr

def ThirdPartySuccession.designated (s : ThirdPartySuccession) : Guard := .all [
  s.arrangement.arrangement successorSource,s.interpretation.permitsFallback successorSource]

def ThirdPartySuccession.findings (s : ThirdPartySuccession) : List (Branch String) :=
  let j := s.arrangement.joint
  let third := s.arrangement.thirdParty.third
  [emit "2269-default-third-party-designated-as-heir-of-last-dying-party-for-the-whole-estate"
    (j.subject ++ " · " ++ third)
    "Die Zweifelsregel legt die Anordnung als Erbeinsetzung des Dritten für den gesamten Nachlass des zuletzt Versterbenden aus."
    successorSource s.designated,
   emit "2269-last-dying-party-identified-for-the-interpreted-heir-appointment" (j.subject ++ " · " ++ third)
    ("Die Auslegungsregel bezieht die Erbeinsetzung des Dritten auf die zuletzt verstorbene Person " ++
      (s.chronology.map (·.diedLast.person)).getD "noch nicht zeitlich bestimmten Testierenden" ++ ".")
    successorSource (.all [s.designated,match s.chronology with
      | some c => c.laterDeath j successorSource
      | none => gap successorSource "Festgestellt ist, welcher Ehegatte den anderen tatsächlich überlebt hat"])
    (s.chronology.map (·.diedLast.death.atTime))]

structure DeferredLegacy where
  arrangement : MutualAppointment
  testament : String
  clause : String
  legatee : String
  qualifiedAsLegacyActuallyOrdered : Evidence := .unknown
  dueAfterDeathOfSurvivingParty : Evidence := .unknown
  interpretation : Interpretation := .unknown
  chronology : Option SuccessionChronology := none
  deriving Repr

def DeferredLegacy.accruesWithLastDeath (l : DeferredLegacy) : Guard := .all [
  l.arrangement.arrangement legacySource,
  .check "Vermächtnisklausel und Bedachter sind genau demselben gemeinschaftlichen Testament zugeordnet"
    (l.testament == l.arrangement.joint.subject && !l.clause.isEmpty && !l.legatee.isEmpty),
  fact legacySource "Die bezeichnete Klausel ordnet für diese Person tatsächlich ein Vermächtnis an"
    l.qualifiedAsLegacyActuallyOrdered,
  fact legacySource "Das Vermächtnis soll nach dem Tod des überlebenden Testierenden erfüllt werden"
    l.dueAfterDeathOfSurvivingParty,
  l.interpretation.permitsFallback legacySource]

def DeferredLegacy.accrualTimeEstablished (l : DeferredLegacy) : Guard := .all [
  l.accruesWithLastDeath,
  match l.chronology with
  | some c => c.laterDeath l.arrangement.joint legacySource
  | none => gap legacySource "Rechtlich maßgeblicher Tod des überlebenden Testierenden ist festgestellt"]

def DeferredLegacy.findings (l : DeferredLegacy) : List (Branch String) :=
  let subject := l.testament ++ " · " ++ l.clause
  [emit "2269-pursuant-to-the-interpretive-default-deferred-legacy-accrues-only-at-last-death" subject
    "Die Zweifelsregel legt die Vermächtnisanordnung dahin aus, dass der Anfall erst mit dem Tod des Überlebenden eintritt."
    legacySource l.accruesWithLastDeath,
   emit "2269-deferred-legacy-accrual-time-established-at-substantiated-last-death" subject
    "Der nach § 2269 bestimmte Zeitpunkt des Vermächtnisanfalls entspricht dem festgestellten Tod des Überlebenden."
    legacySource l.accrualTimeEstablished (l.chronology.map (·.diedLast.death.atTime))]

namespace Examples

open TestamentaryDesignations.Execution (Facts)

private def w : Will := ⟨⟨"Auslegungsakte R90","Prüfung beiderseitiger Anordnungen",955,.yes⟩,
  "Gemeinschaftliches Testament R90","Mirna Koch",Observed.at 230⟩
private def v : Will := {w with testator := "Leyla Koch",executed := Observed.at 234}
private def personal (w : Will) : Facts := ⟨w,.yes,.personal w.testator .yes⟩
private def joint : JointInstrument := ⟨personal w,personal v,"Ehe Koch",.spouses .yes,.yes⟩
private def h1 : HeirAppointment := ⟨w.id,"Erbeinsetzung Mirna an Leyla",w.testator,v.testator,.yes⟩
private def h2 : HeirAppointment := ⟨w.id,"Erbeinsetzung Leyla an Mirna",v.testator,w.testator,.yes⟩
private def third : ThirdPartyDesignation := ⟨w.id,"Schlusseinsetzung S3","Büchereiverein Nord",.yes,.yes,.yes⟩
private def arrangement : MutualAppointment := ⟨joint,.yes,h1,h2,third⟩
private def chronology : SuccessionChronology := ⟨.first,
  ⟨w.testator,⟨"Erster Tod F8",610,.yes⟩,.yes⟩,⟨v.testator,⟨"Tod der Überlebenden G6",735,.yes⟩,.yes⟩⟩
private def successor : ThirdPartySuccession := ⟨arrangement,.doubtAfterReview .yes,some chronology⟩
private def deferred : DeferredLegacy :=
  ⟨arrangement,w.id,"Vermächtnis Musikarchiv","Musikarchivverein",.yes,.yes,.doubtAfterReview .yes,some chronology⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def firstDiedBeforeOtherSigned : SuccessionChronology := {chronology with diedFirst.death.atTime := 232}
private def firstDeathAtSigning : SuccessionChronology := {chronology with diedFirst.death.atTime := 230}

set_option maxRecDepth 20000
set_option maxHeartbeats 42000000

theorem the_entire_estate_default_requires_mutual_inheritance_and_the_actual_doubt :
    successor.designated.established &&
    ({successor with arrangement.secondAppointment.appointed := "Andere Erbin"}.designated).established false &&
    ({successor with arrangement.thirdParty.appliesToEstatesOfBothParties := .no}.designated).established false &&
    ({successor with interpretation := .settledAfterReview .yes}.designated).established false &&
    openGuard ({successor with interpretation := .doubtAfterReview .no}.designated) := by decide

theorem the_deferred_time_of_performance_and_actual_accrual_are_independent_findings :
    deferred.accruesWithLastDeath.established && deferred.accrualTimeEstablished.established &&
    ({deferred with dueAfterDeathOfSurvivingParty := .no}.accruesWithLastDeath).established false &&
    ({deferred with interpretation := .settledAfterReview .yes}.accruesWithLastDeath).established false &&
    ({deferred with chronology := none}.accruesWithLastDeath).established &&
    openGuard ({deferred with chronology := none}.accrualTimeEstablished) &&
    openGuard ({deferred with chronology := some {chronology with diedLast.death.atTime := 610}}.accrualTimeEstablished) := by decide

theorem an_actual_succession_time_relies_on_two_execution_dates_before_the_first_death :
    ({deferred with chronology := some firstDiedBeforeOtherSigned}.accruesWithLastDeath).established &&
    openGuard ({deferred with chronology := some firstDiedBeforeOtherSigned}.accrualTimeEstablished) &&
    contested ({deferred with chronology := some firstDiedBeforeOtherSigned}.accrualTimeEstablished) &&
    openGuard (firstDeathAtSigning.laterDeath joint successorSource) &&
    (firstDeathAtSigning.laterDeath joint successorSource).gaps.any (·.evidence == .unknown) := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"JMA-" ++ id,description,results,some joint.asOf,[],
    ["Auslegung der bezeichneten Anordnung nach § 2269, bei ausdrücklich bezeichnetem Todesnachweis zusätzlicher Zeitpunkt der Wirkung."]⟩

def cases : List PackageCase := [
  row "HEIR-OF-LAST-DYING" "Gegenseitige Erbeinsetzung und Anordnung für den beiderseitigen Nachlass nach dem Tod des Überlebenden sind mit einem rechtlichen Auslegungszweifel festgestellt."
    successor.findings,
  row "SAME-CLAUSE-NO-MUTUAL-APPOINTMENT" "Die zweite Ehegattin hat statt ihrer Ehegattin eine andere Person als Erbin eingesetzt."
    ({successor with arrangement.secondAppointment.appointed := "Andere Erbin"}.findings),
  row "ONLY-ONE-ESTATE" "Die spätere Zuweisung betrifft nachweislich nur einen der beiden Nachlässe."
    ({successor with arrangement.thirdParty.appliesToEstatesOfBothParties := .no}.findings),
  row "EXPLICIT-ASSESSMENT" "Eine feststehende konkrete Auslegung entscheidet die Anordnung."
    ({successor with interpretation := .settledAfterReview .yes}.findings),
  row "LEGACY-LATER-ACCRUAL" "Das im gemeinschaftlichen Testament auf einen späteren Erfüllungszeitpunkt gerichtete Vermächtnis fällt im geprüften Zweifelsfall mit dem Tod der Überlebenden an."
    deferred.findings,
  row "LEGACY-OTHER-DUE-DATE" "Der Erfüllungstermin des Vermächtnisses ist ausdrücklich nicht an die Zeit nach dem Tod der überlebenden Ehegattin gebunden."
    ({deferred with dueAfterDeathOfSurvivingParty := .no}.findings),
  row "LEGACY-UNRESOLVED-DEATHS" "Die Auslegung bestimmt den Anfall mit dem Tod der überlebenden Ehegattin. Die Todesfolge ist noch nicht festgestellt."
    ({deferred with chronology := none}.findings),
  row "DIED-BEFORE-THE-OTHER-SIGNED" "Der erste nachgewiesene Tod liegt vor dem später aufgezeichneten zweiten Beitrag zu demselben als gemeinschaftlich bezeichneten Testament."
    ({deferred with chronology := some firstDiedBeforeOtherSigned}.findings),
  row "DEATH-AT-EXECUTION-MARKER" "Für die erste persönliche Errichtung und den Tod dieser Person sind gleiche Zeitmarken angegeben. Die Reihenfolge bleibt offen."
    ({successor with chronology := some firstDeathAtSigning}.findings)]

end Examples

def package : Package := ⟨"joint-testament-mutual-appointment",
  "Gegenseitige Erbeinsetzung und späterer Vermächtnisanfall nach § 2269 BGB",Examples.cases⟩

end GermanLegalLean.BGB.JointTestamentMutualAppointment
