import GermanLegalLean.Statutes.BGB.SuccessiveInheritance
import GermanLegalLean.Statutes.BGB.TestamentaryConditionsAndStatus

namespace GermanLegalLean.BGB.SuccessiveInheritanceContinuation

open InheritanceAcceptance (Observed)
open SuccessiveInheritance
open TestamentaryConditionsAndStatus (ConditionalGift)
open TestamentaryConditionsAndStatus.Survival (EntryPath VitalRecord)
open TestamentaryHeirShares
open Std.Internal (Rat mkRat)

private def childlessId := "bgb.2107.1.childless-descendant-succession-presumption"
private def capacityId := "bgb.2108.1.1.capacity-at-successive-fall"
private def transmissionId := "bgb.2108.2.1.successive-right-passes-to-own-heirs"
private def survivalId := "bgb.2108.2.2.suspensive-condition-preserves-2074"
private def limitId := "bgb.2109.1.1.thirty-years-from-original-opening"
private def personalId := "bgb.2109.1.2.1.event-in-person-alive-at-original-opening"
private def siblingId := "bgb.2109.1.2.2.birth-of-the-designated-sibling"
private def corporateId := "bgb.2109.2.1.corporate-event-bearer-remains-limited"
private def accretionId := "bgb.2110.1.1.successive-right-includes-accretion-in-doubt"
private def legacyId := "bgb.2110.2.1.successive-right-excludes-advance-legacy-in-doubt"
private def livingRef := "bgb.1923.1.1.alive-at-death"
private def conceivedRef := "bgb.1923.2.1.conceived-before-death"
private def suspendedRef := "bgb.2074.1.presumptive-survival-at-suspensive-condition"
private def accrualRef := "bgb.2094.1.1.proportional-accrual-when-intestacy-excluded"
private def ownEstateRef := "bgb.1922.1.1.universal-succession"
private def advanceRef := "bgb.2150.1.advance-legacy-character-reference"
private def calculationRef := "bgb.188.2.1.year-deadline-reference-for-successive-succession"

private def fact (label : String) (evidence : Evidence) (refs : List String) : Guard := .fact label evidence refs
private def gap (label : String) (refs : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) refs
private def before (earlier later : Tick) (label : String) (refs : List String) : Guard :=
  if earlier == later then gap (label ++ " · Reihenfolge an gemeinsamer Zeitmarke ist geklärt") refs
  else .check s!"{label}, t={earlier} < t={later}" (earlier < later)
private def emit (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, refs, subject, outcome, guard, time⟩

structure Position where
  earlier : TimingFacts
  clock : ClockKind
  nominee : String
  deriving Repr

def Position.matter (p : Position) : Matter := p.earlier.legal.arrangement.matter

def Position.referenceTime (p : Position) : Option Tick := p.earlier.moment p.clock

def Position.asOf (p : Position) : Tick := p.matter.gift.will.review.asOf

def Position.triggerIdentity (p : Position) : Option (String × String) := match p.clock with
  | .specified => match p.earlier.legal.arrangement.timing with
    | .specified id subject _ => some (id, subject)
    | _ => none
  | .deathOfInitial => p.earlier.initial.map (fun h => ("Tod des Vorerben", h.initialPerson))
  | .birth => some ("Lebendgeburt", p.nominee)
  | .formation => some ("Entstehung", p.nominee)

def Position.sameAssessment (p q : Position) : Bool :=
  p.matter.link == q.matter.link && p.matter.gift.will.testator == q.matter.gift.will.testator &&
    p.matter.gift.deathAt == q.matter.gift.deathAt && p.asOf == q.asOf && p.clock == q.clock &&
    p.nominee == q.nominee && p.referenceTime == q.referenceTime && p.triggerIdentity == q.triggerIdentity &&
    p.earlier.initial.map (·.initialPerson) == q.earlier.initial.map (·.initialPerson)

def Position.identified (p : Position) (refs : List String) : Guard := .all [p.matter.guard refs,
  .check "Die betrachtete Nacherbenstellung und ihre Person sind bezeichnet"
    (!p.nominee.isEmpty && p.nominee != p.matter.gift.will.testator && p.earlier.initial.all (·.initialPerson != p.nominee)),
  p.earlier.legal.arrangement.asSuccessive,
  p.earlier.designatesLater p.nominee p.referenceTime refs]

def Position.firstIs (p : Position) (person : String) (refs : List String) : Guard :=
  .all [p.earlier.actualFirstHolding refs,
    match p.earlier.initial with
    | some held => .check "Die Person ist Vorerbe gerade dieser Nachlassposition" (person == held.initialPerson)
    | none => gap "Erste erworbene Erbenstellung ist dieser Person zugeordnet" refs]

def Position.checkNomineeKind (p : Position) (isLegalEntity : Bool) (refs : List String) : Guard :=
  let kind : Option SubjectAtOpening := p.earlier.legal.arrangement.candidate.map SuccessiveInheritance.Candidate.status
  match kind with
  | some (.natural _) => if isLegalEntity then
      fact "Die Erbeinsetzung bezeichnet die Person als natürlich, der andere Befund als juristisch" .disputed refs else .top
  | some (.legalEntity _) => if !isLegalEntity then
      fact "Die Erbeinsetzung bezeichnet die Person als juristisch, der andere Befund als natürlich" .disputed refs else .top
  | some .disputed => fact "Art der in der Erbeinsetzung bezeichneten Person ist streitig" .disputed refs
  | _ => .top

structure PendingRecord where
  link : Link
  nominee : String
  through : Tick
  includesThrough : Bool
  noEntry : Evidence := .unknown
  deriving Repr

structure FallRecord where
  position : Position
  pending : Option PendingRecord := none
  deriving Repr

def FallRecord.actual (f : FallRecord) : Guard :=
  .all [f.position.identified [], f.position.earlier.path f.position.clock]

def FallRecord.moment (f : FallRecord) : Option Tick :=
  if f.actual.established then f.position.referenceTime else none

def FallRecord.pendingAt (f : FallRecord) (time : Tick) (inclusive : Bool) (refs : List String) : Guard :=
  match f.pending with
  | some d =>
    if d.link == f.position.matter.link && d.nominee == f.position.nominee && d.through ≤ f.position.asOf &&
        (time < d.through || (time == d.through && (!inclusive || d.includesThrough))) then
      fact "Für diese Person, die Nachlassposition und das Prüfintervall ist der Nacherbfall als noch nicht eingetreten geprüft" d.noEntry refs
    else gap "Ereignisakte deckt diese Nachlassposition und das geprüfte Zeitintervall vollständig ab" refs d.noEntry
  | none => gap "Ereignisakte bis zum maßgeblichen Zeitpunkt ist für diese Nacherbfolge vollständig geprüft" refs

def FallRecord.noEntry (f : FallRecord) (time : Tick) (inclusive : Bool) (refs : List String) : Guard :=
  let docket := f.pendingAt time inclusive refs
  .all [.check "Prüfung der Ereignisgeschichte liegt bis zum Bewertungszeitpunkt" (time ≤ f.position.asOf),
    match f.moment with
    | none => docket
    | some t =>
      let outOfTime := if inclusive then time < t else time ≤ t
      if docket.established (!outOfTime) then
        fact "Vollständige Ereignisakte und festgestellter Eintritt widersprechen einander im selben Zeitintervall" .disputed refs
      else
        .check s!"Festgestellter Nacherbfall bei t={t} liegt außerhalb des geprüften Intervalls bis t={time}" outOfTime]

def FallRecord.beforeEntry (f : FallRecord) (event : Tick) (refs : List String) : Guard :=
  if f.moment == some event then gap "Die Reihenfolge des geprüften Vorgangs und des Nacherbfalls an derselben Zeitmarke ist geklärt" refs
  else f.noEntry event true refs

namespace ChildlessInitial

structure ExecutionFacts where
  link : Link
  initialPerson : String
  testator : String
  atExecution : Option Tick := none
  initialIsTestatorsDescendant : Evidence := .unknown
  initialAlreadyHadDescendant : Evidence := .unknown
  testatorKnewOfDescendant : Evidence := .unknown
  deriving Repr

structure DeathFacts where
  event : Event
  atDeath : Option Tick := none
  hadQualifyingDescendants : Evidence := .unknown
  deriving Repr

structure Facts where
  fall : FallRecord
  execution : ExecutionFacts
  orderedForAfterThisInitialDeath : Evidence := .unknown
  contraryIntent : Evidence := .unknown
  death : Option DeathFacts := none
  deriving Repr

def Facts.executionScope (f : Facts) : Guard :=
  let p := f.fall.position
  let m := p.matter
  let e := f.execution
  let refs := [childlessId]
  .all [p.identified refs, p.firstIs e.initialPerson refs,
    .check "Errichtungsbefund betrifft denselben Erblasser, Erbteil und Vorerben"
      (e.link == m.link && e.testator == m.gift.will.testator),
    match e.atExecution, m.gift.will.executed.time with
    | some assessed, some made => .check "Abstammung und Kenntnis sind zur Errichtung der Verfügung beurteilt" (assessed == made)
    | _, _ => gap "Zeitpunkt des Abstammungs- und Kenntnisbefunds ist der Errichtung zugeordnet" refs]

def Facts.openingClause (f : Facts) : Guard :=
  let e := f.execution
  let refs := [childlessId]
  .all [f.executionScope,
    fact "Der konkret eingesetzte Vorerbe ist im rechtlich maßgeblichen Sinn Abkömmling dieses Erblassers"
      e.initialIsTestatorsDescendant refs,
    fact "Nacherbfolge ist für die Zeit nach dem Tod gerade dieses Vorerben angeordnet"
      f.orderedForAfterThisInitialDeath refs]

def Facts.presumption (f : Facts) : Guard :=
  let e := f.execution
  let refs := [childlessId]
  .all [f.openingClause,
    if e.initialAlreadyHadDescendant == .no && e.testatorKnewOfDescendant == .yes then
      fact "Feststehende Kinderlosigkeit und behauptete Kenntnis eines tatsächlichen Abkömmlings passen bei Errichtung nicht zusammen"
        .disputed refs
    else .any [.deny (fact "Der Vorerbe hatte bei Testamentserrichtung einen Abkömmling" e.initialAlreadyHadDescendant refs),
      .deny (fact "Der Erblasser kannte bei Errichtung das Vorhandensein eines Abkömmlings dieses Vorerben" e.testatorKnewOfDescendant refs)],
    .deny (fact "Der ermittelte Wille ordnet die Nacherbfolge auch beim Tod des Vorerben mit Nachkommenschaft an" f.contraryIntent refs)]

def Facts.deathScope (f : Facts) : Guard :=
  let p := f.fall.position
  let refs := [childlessId]
  match f.death with
  | some d => .all [f.fall.actual,
      match p.clock, p.earlier.legal.arrangement.timing with
      | .deathOfInitial, _ => .all [
          d.event.bound p.matter f.execution.initialPerson "Tod des Vorerben" "Tatsächlicher Tod des Abkömmlings" refs,
          match p.earlier.deathOfInitial with
          | some recorded => .check "Tod des Abkömmlings und der maßgebliche Tod des Vorerben sind dasselbe Ereignis"
              (recorded.link == d.event.link && recorded.person == d.event.person && recorded.observed.time == d.event.observed.time)
          | none => gap "Der maßgebliche Tod des Vorerben ist dem konkreten Befund zugeordnet" refs]
      | .specified, .specified id subject _ => .all [
          .check "Der von der Verfügung bezeichnete Auslöser ist an diesen Vorerben gebunden" (subject == f.execution.initialPerson),
          d.event.bound p.matter subject id "Als Nacherbfall bezeichneter Tod dieses Abkömmlings" refs]
      | _, _ => .bottom,
      match f.fall.moment, d.event.observed.time, d.atDeath with
      | some atFall, some deathAt, some assessed => .check "Abkömmlingsstatus ist beim wirklichen Tod dieses Vorerben geprüft"
          (atFall == deathAt && deathAt == assessed)
      | _, _, _ => gap "Abkömmlingsstatus und Tod sind demselben Nacherbfall zeitlich zugeordnet" refs]
  | none => gap "Der tatsächliche Tod dieses Vorerben und seine Nachkommenschaft sind geprüft" refs

def Facts.hasDescendantsAtDeath (f : Facts) : Guard :=
  .all [f.deathScope, fact "Der Vorerbe hinterließ rechtlich für diese Klausel maßgebliche Nachkommenschaft"
    (f.death.map (·.hadQualifyingDescendants) |>.getD .unknown) [childlessId]]

def Facts.satisfied (f : Facts) : Guard := .all [f.presumption, f.deathScope, .deny f.hasDescendantsAtDeath]

def Facts.barred (f : Facts) : Guard := .all [f.presumption, f.hasDescendantsAtDeath]

def Facts.findings (f : Facts) : List (Branch String) :=
  let p := f.fall.position
  let refs := [childlessId]
  [emit "2107-appointed-only-for-death-without-descendants" p.nominee
     "Die Nacherbeneinsetzung hängt nach der gesetzlichen Auslegung davon ab, dass der Vorerbe ohne Nachkommenschaft stirbt." refs
     f.presumption p.matter.gift.will.executed.time,
   emit "2107-childlessness-at-death-satisfies-presumed-restriction" p.nominee
      "Beim maßgeblichen Tod hinterließ der Vorerbe im für § 2107 maßgeblichen Sinn keine Nachkommenschaft." refs
     f.satisfied f.fall.moment,
   emit "2107-descendants-at-death-bar-presumed-succession" p.nominee
     "Die beim Tod festgestellte Nachkommenschaft sperrt die auf Kinderlosigkeit bezogene Nacherbeneinsetzung." refs
     f.barred f.fall.moment]

end ChildlessInitial

private def recordedNomineeDeath (e : Event) (p : Position) : Bool :=
  e.link == p.matter.link && e.person == p.nominee && e.id == "Tod des Nacherben" && e.legallyIdentified == .yes

namespace Capacity

inductive AtFall where
  | natural (person : IntestateSuccession.Person)
  | legalEntity (id : String) (capacityOtherwiseEstablished : Evidence)
  | unclear | disputed
  deriving Repr

structure Facts where
  fall : FallRecord
  link : Link
  examinedAt : Option Tick := none
  basis : AtFall := .unclear
  death : Option Event := none
  deriving Repr

private def Facts.frame (f : Facts) (time : Tick) : IntestateSuccession.Context :=
  let p := f.fall.position
  let m := p.matter
  { id := m.gift.will.review.caseId, description := "Erbfähigkeitsmaßstab beim Nacherbfall",
    decedent := m.gift.will.testator, estate := m.gift.estate, fallAt := time, asOf := p.asOf }

def Facts.bound (f : Facts) : Guard :=
  let p := f.fall.position
  .all [f.fall.actual,
    .check "Erbfähigkeitsbefund gehört zu genau dieser Nachlassposition" (f.link == p.matter.link),
    match f.fall.moment, f.examinedAt with
    | some fell, some atTime => .check "Erbfähigkeit ist beim rechtlich maßgeblichen Nacherbfall beurteilt" (fell == atTime)
    | _, _ => gap "Bezugszeitpunkt der Erbfähigkeit beim Nacherbfall ist geklärt" [capacityId]]

def Facts.consistentDeath (f : Facts) (person : IntestateSuccession.Person) (time : Tick) : Guard :=
  let p := f.fall.position
  let refs := [capacityId, livingRef, conceivedRef]
  match f.death with
  | some e =>
    if recordedNomineeDeath e p && e.observed.occurred == .disputed then
      fact "Der Zeitpunkt des eigenen Todes des eingesetzten Nacherben ist streitig" .disputed refs
    else if (e.bound p.matter p.nominee "Tod des Nacherben" "Bezeichneter Tod dieser Person" refs).established then
      match e.observed.time with
      | some t =>
        if person.life.laterLiveBirthEstablished == .yes && person.life.laterLiveBirthAt.any (t < ·) then
          fact "Für dieselbe Person soll eine Lebendgeburt erst nach ihrem festgestellten Tod liegen" .disputed refs
        else if t < time && (person.life.atFall == .living || person.life.atFall == .notYetBorn) then
          fact "Vorgelagerter Tod widerspricht dem Lebens- oder Geburtsbefund zum Nacherbfall" .disputed refs
        else if time < t && person.life.atFall == .predeceased then
          fact "Nachgelagerter Tod widerspricht einem Vorversterben beim Nacherbfall" .disputed refs
        else if t == time then gap "Reihenfolge von Tod und Nacherbfall bei gemeinsamer Zeitmarke ist geklärt" refs
        else .top
      | none => .top
    else .top
  | none => .top

def Facts.natural (f : Facts) (forLiveBirthFiction : Bool) : Guard :=
  let refs := [capacityId, livingRef, conceivedRef]
  .all [f.bound, match f.basis, f.fall.moment with
    | .natural person, some time => .all [
        .check "Feststellungen betreffen dieselbe eingesetzte natürliche Person" (person.id == f.fall.position.nominee),
        f.fall.position.checkNomineeKind false refs,
        f.consistentDeath person time,
        if forLiveBirthFiction then person.birthFiction (f.frame time) else person.status .living]
    | .legalEntity _ _, _ => .bottom
    | .disputed, _ => fact "Art der Erbfähigkeitsakte ist streitig" .disputed refs
    | _, _ => gap "Erbfähigkeit und Lebenszustand dieser Person beim Nacherbfall sind eingeordnet" refs]

def Facts.entity (f : Facts) : Guard := .all [f.bound, match f.basis with
  | .legalEntity name evidence => .all [
      .check "Rechtlich bestehende juristische Person ist dieselbe bedachte Person" (name == f.fall.position.nominee),
      f.fall.position.checkNomineeKind true [capacityId],
      fact "Erbfähigkeit dieser juristischen Person ist zum Nacherbfall rechtlich geprüft" evidence [capacityId]]
  | .natural _ => .bottom
  | .unclear => gap "Erbfähigkeit der hierzu geprüften juristischen Person ist bekannt" [capacityId]
  | .disputed => fact "Art der Erbfähigkeitsakte ist streitig" .disputed [capacityId]]

def Facts.capable (f : Facts) : Guard := .any [f.natural false, f.natural true, f.entity]

def Facts.findings (f : Facts) : List (Branch String) :=
  let who := f.fall.position.nominee
  [emit "2108-natural-person-lives-at-successive-fall" who
    "Die ausgewiesene Person lebt beim Nacherbfall und erfüllt die entsprechende Voraussetzung des § 1923 Abs. 1."
    [capacityId, livingRef] (f.natural false) f.fall.moment,
   emit "2108-conception-and-live-birth-qualify-at-successive-fall" who
    "Die beim Nacherbfall bereits gezeugte und anschließend lebend geborene Person gilt zu diesem Zeitpunkt als geboren."
    [capacityId, conceivedRef] (f.natural true) f.fall.moment,
   emit "2108-legal-entity-capacity-established-at-successive-fall" who
    "Die Erbfähigkeit der juristischen Person ist aus der ausgewiesenen Fallprämisse zum richtigen Zeitpunkt festgestellt."
    [capacityId] f.entity f.fall.moment]

end Capacity

inductive Dossier (α : Type) where
  | documented (record : α)
  | ruledOut (completeReview : Evidence)
  | openRecord | disputed
  deriving Repr

def Dossier.check (d : Dossier α) (label : String) (refs : List String) (read : α → Guard) : Guard :=
  match d with
  | .documented record => read record
  | .ruledOut .yes => .bottom
  | .ruledOut value => gap label refs value
  | .openRecord => gap label refs
  | .disputed => fact label .disputed refs

namespace Limitation

structure Deadline where
  link : Link
  actualOpening : Tick
  firstExcluded : Option Tick := none
  legallyDeterminedThirtyYears : Evidence := .unknown
  deriving Repr

def Deadline.guard (deadline : Deadline) (p : Position) : Guard :=
  let refs := [limitId, calculationRef]
  .all [.check "Dreißigjahresgrenze gehört zu dieser Nachlassposition und dem tatsächlichen ursprünglichen Erbfall"
      (deadline.link == p.matter.link && deadline.actualOpening == p.matter.gift.deathAt),
    fact "Erster Zeitpunkt nach Ablauf der gesetzlichen dreißig Jahre ist für diesen Erbfall kalendarisch bestimmt"
      deadline.legallyDeterminedThirtyYears refs,
    match deadline.firstExcluded with
    | some t => .check "Rechtlich vorgeprüfte Ausschlusszeitmarke liegt nach dem ursprünglichen Erbfall" (deadline.actualOpening < t)
    | none => gap "Erste ausgeschlossene Zeitmarke nach dreißig Jahren ist bestimmt" refs]

inductive HolderRole where
  | initial | examinedNominee | furtherNominee (specificallyAppointed : Evidence)
  deriving Repr

def HolderRole.applies (role : HolderRole) (p : Position) (person : String) (refs : List String) : Guard :=
  .all [.check "Person in der Nacherbanordnung ist bezeichnet" (!person.isEmpty && person != p.matter.gift.will.testator),
    match role with
    | .initial => p.firstIs person refs
    | .examinedNominee => .check "Der genannte andere Stufeninhaber ist der hier betrachtete Nacherbe" (p.nominee == person)
    | .furtherNominee appointed => .all [.check "Zusätzlicher konkret bezeichneter Nacherbe ist von der gerade betrachteten Person verschieden"
          (p.nominee != person),
        fact "Die weitere Person ist in derselben Nachlassposition rechtsgeprüft als Nacherbe eingesetzt" appointed refs]]

inductive EventNature where
  | natural (aliveAtOriginalOpening : Evidence)
  | legalEntity
  | unclear | disputed
  deriving Repr

inductive PersonalRoute where
  | stated (triggerId : String)
  | initialDeath
  | unclear | disputed
  deriving Repr

structure PersonalEvent where
  link : Link
  person : String
  role : HolderRole
  route : PersonalRoute
  assessedAtOriginalOpening : Option Tick := none
  nature : EventNature := .unclear
  inherentlyPersonalEvent : Evidence := .unknown
  deriving Repr

def PersonalEvent.attachment (e : PersonalEvent) (p : Position) : Guard :=
  let a := p.earlier.legal.arrangement
  let refs := [personalId, corporateId]
  .all [.check "Personenereignis ist dieser konkreten Nacherbanordnung zugeordnet" (e.link == p.matter.link),
    e.role.applies p e.person refs,
    match e.route, p.clock, a.timing with
    | .stated id, .specified, .specified chosen subject _ => .all [
        a.selectedTrigger refs,
        .check "Angeordnet ist gerade das bezeichnete Ereignis in der Person des ausgewiesenen Trägers"
          (id == chosen && e.person == subject)]
    | .initialDeath, .deathOfInitial, .leftUnspecified checked =>
      .all [p.firstIs e.person refs,
        a.regularSuccessive, .deny (.any [a.specialPresumption false, a.specialPresumption true]),
        fact "Die Anordnung ohne besonderen Zeitpunkt knüpft im geprüften Ausschnitt an den Tod dieses Vorerben an" checked refs]
    | .unclear, _, _ => gap "Angeordneter persönlicher Eintrittsweg ist geklärt" refs
    | .disputed, _, _ => fact "Persönlicher Eintrittsweg ist streitig" .disputed refs
    | _, _, _ => .bottom]

private def PersonalEvent.evaluate (e : PersonalEvent) (p : Position) (specific : Guard) : Guard :=
  let refs := [personalId, corporateId]
  let bound := e.attachment p
  if !bound.established then .any [bound, gap "Ausnahmeakte muss gerade zum vorgesehenen Ereignis und zu dessen Person gehören" refs]
  else
    let kind := if e.person == p.nominee then
        match e.nature with
        | .natural _ => p.checkNomineeKind false refs
        | .legalEntity => p.checkNomineeKind true refs
        | _ => .top
      else .top
    if kind.established then .all [
      fact "Angeordneter Nacherbfall ist ein Ereignis in der Person dieses Vor- oder Nacherben"
        e.inherentlyPersonalEvent refs, specific]
    else kind

def PersonalEvent.applies (e : PersonalEvent) (p : Position) : Guard := e.evaluate p .top

def PersonalEvent.alive (e : PersonalEvent) (p : Position) : Guard := e.evaluate p (
  match e.nature with
  | .natural value =>
      match e.assessedAtOriginalOpening with
      | some atTime =>
        if atTime == p.matter.gift.deathAt then
          fact "Die natürliche Person lebte beim tatsächlichen Erbfall" value [personalId]
        else gap "Lebensbefund ist dem ursprünglichen tatsächlichen Erbfall zeitlich zugeordnet" [personalId] value
      | none => gap "Lebensbefund ist dem ursprünglichen tatsächlichen Erbfall zeitlich zugeordnet" [personalId] value
  | .legalEntity => .bottom
  | .unclear => gap "Natürliche oder juristische Person als Ereignisträger und ihr Lebensstatus sind geklärt" [personalId, corporateId]
  | .disputed => fact "Art der das Ereignis betreffenden Person ist streitig" .disputed [personalId, corporateId])

def PersonalEvent.corporate (e : PersonalEvent) (p : Position) : Guard := e.evaluate p (
  fact "Juristische Person ist gerade der vom angeordneten Ereignis betroffene Vor- oder Nacherbe"
    (match e.nature with | .legalEntity => .yes | .natural _ => .no | .unclear => .unknown | .disputed => .disputed) [corporateId])

structure SiblingOrder where
  link : Link
  recipientOfSibling : String
  personRole : HolderRole
  prospectiveSibling : String
  triggerId : String
  birthOfThisBrotherOrSisterIsSpecified : Evidence := .unknown
  deriving Repr

def SiblingOrder.applies (s : SiblingOrder) (p : Position) : Guard :=
  let a := p.earlier.legal.arrangement
  let refs := [siblingId]
  let tied := Guard.all [.check "Geburtsakte betrifft dieselbe Nachlassposition" (s.link == p.matter.link),
    s.personRole.applies p s.recipientOfSibling refs,
    match p.clock, a.timing with
    | .specified, .specified id subject _ => .all [a.selectedTrigger refs,
        .check "Anordnung und Geburtsereignis beziehen sich auf dieselbe künftige Person" (s.triggerId == id && subject == s.prospectiveSibling)]
    | _, .unclear => gap "Die den Nacherbfall auslösende Geschwistergeburt ist in der Klausel bestimmt" refs
    | _, .disputed => fact "Die Zuordnung der Geschwistergeburt ist streitig" .disputed refs
    | _, _ => .bottom]
  if tied.established then .all [
    .check "Das als Auslöser bezeichnete und das als Nacherbe eingesetzte Geschwister sind dieselbe Person"
      (s.prospectiveSibling == p.nominee && s.recipientOfSibling != s.prospectiveSibling),
    fact "Geburt gerade dieses Bruders oder dieser Schwester des bezeichneten Vor- oder Nacherben ist als Auslöser angeordnet"
      s.birthOfThisBrotherOrSisterIsSpecified refs]
  else .any [tied, gap "Geschwisterbefund stimmt mit dem tatsächlich vorgesehenen Geburtsereignis überein" refs]

structure Facts where
  fall : FallRecord
  deadline : Deadline
  personal : Dossier PersonalEvent := .openRecord
  sibling : Dossier SiblingOrder := .openRecord
  deriving Repr

def Facts.personalException (f : Facts) : Guard :=
  f.personal.check "Anordnung eines Ereignisses in der Person eines beim Erbfall Lebenden ist geprüft" [personalId]
    (·.alive f.fall.position)

def Facts.juridicalBearer (f : Facts) : Guard :=
  f.personal.check "Rechtsform des konkreten persönlichen Ereignisträgers ist geprüft" [corporateId]
    (·.corporate f.fall.position)

def Facts.siblingException (f : Facts) : Guard :=
  f.sibling.check "Anordnung zugunsten eines wegen der Geburt berufenen Bruders oder einer Schwester ist geprüft" [siblingId]
    (·.applies f.fall.position)

def Facts.exceptions (f : Facts) : Guard := .any [f.personalException, f.siblingException]

def Facts.beforeDeadline (f : Facts) (t : Tick) : Guard :=
  .all [f.deadline.guard f.fall.position,
    match f.deadline.firstExcluded with
    | some bound => .check s!"Verglichener Zeitpunkt t={t} liegt vor der ersten ausgeschlossenen Zeitmarke t={bound}" (t < bound)
    | none => gap "Die gesetzliche Ausschlusszeitmarke ist bestimmt" [limitId]]

def Facts.noEntryBeforeDeadline (f : Facts) : Guard := .all [f.deadline.guard f.fall.position,
  match f.deadline.firstExcluded with
  | some bound => f.fall.noEntry bound false [limitId]
  | none => gap "Vor der gesetzlich bestimmten Ausschlusszeitmarke ist der Fall der Nacherbfolge noch nicht eingetreten" [limitId]]

def Facts.entryBeforeDeadline (f : Facts) : Guard := .all [f.deadline.guard f.fall.position, f.fall.actual,
  match f.deadline.firstExcluded, f.fall.moment with
  | some bound, some time => .all [.check "Der festgestellte Nacherbfall liegt strikt vor Ablauf" (time < bound),
      .deny (f.fall.noEntry bound false [limitId])]
  | _, _ => gap "Der Nacherbfall ist zeitlich vor dem gesetzlichen Ablauf festgestellt" [limitId]]

def Facts.preservedAt (f : Facts) (t : Tick) : Guard :=
  let p := f.fall.position
  .all [p.identified [limitId], .check "Bewerteter Zeitpunkt liegt vom tatsächlichen Erbfall bis zur Bewertung"
      (p.matter.gift.deathAt ≤ t && t ≤ p.asOf),
    .any [f.beforeDeadline t, f.entryBeforeDeadline, f.exceptions]]

def Facts.expired (f : Facts) : Guard :=
  let p := f.fall.position
  .all [p.identified [limitId], f.deadline.guard p, .deny (f.beforeDeadline p.asOf), f.noEntryBeforeDeadline, .deny f.exceptions]

def Facts.findings (f : Facts) : List (Branch String) :=
  let p := f.fall.position
  let limit := f.deadline.firstExcluded
  [emit "2109-appointment-lapses-at-thirty-year-boundary-without-prior-fall-or-exception" p.nominee
     "Die Nacherbeneinsetzung wurde mit dem Dreißigjahresablauf unwirksam. Zuvor trat in dieser Position kein Nacherbfall ein und die gesetzlichen Ausnahmen sind ausgeschlossen."
     [limitId] f.expired limit,
   emit "2109-preserved-for-event-in-person-alive-at-original-opening" p.nominee
     "Das Ereignis in der Person eines beim ursprünglichen Erbfall lebenden Vor- oder Nacherben trägt die gesetzliche Ausnahme von der Dreißigjahresgrenze."
     [personalId, corporateId] (.all [p.identified [personalId], f.personalException]),
   emit "2109-preserved-for-birth-of-designated-sibling" p.nominee
     "Die testamentarisch bezeichnete Geschwistergeburt trägt die gesetzliche Ausnahme von der Dreißigjahresgrenze."
     [siblingId] (.all [p.identified [siblingId], f.siblingException]),
   emit "2109-corporate-event-bearer-does-not-extend-boundary" p.nominee
     "Für die juristische Person als vorgesehenen Ereignisträger bleibt die Dreißigjahresgrenze anwendbar."
     [corporateId, limitId] (.all [p.identified [corporateId], f.juridicalBearer]),
   emit "2109-thirty-year-limit-does-not-bar-at-assessment" p.nominee
     "Die Dreißigjahresgrenze sperrt die ausgewiesene Nacherbeneinsetzung zum geprüften Zeitpunkt nicht."
     [limitId, personalId, siblingId] (f.preservedAt p.asOf) (some p.asOf)]

end Limitation

namespace Transmission

open TestamentaryConditionsAndStatus

structure Term where
  link : Link
  survival : Survival.Facts
  survivalDispensedByWill : Evidence := .unknown
  deriving Repr

inductive Conditions where
  | withoutSuspensive (verified : Evidence)
  | suspensive (term : Term)
  | unclear | disputed
  deriving Repr

structure HeirRecord where
  link : Link
  predecessor : String
  otherEstate : String
  otherOpening : Option Tick := none
  heir : String
  inheritsFromPredecessor : Evidence := .unknown
  deriving Repr

structure Facts where
  continuation : Limitation.Facts
  deathOfNominee : Event
  conditions : Conditions := .unclear
  excludesTransmission : Evidence := .unknown
  heir : Option HeirRecord := none
  deriving Repr

def Facts.deathKnown (f : Facts) : Guard :=
  let p := f.continuation.fall.position
  let refs := [transmissionId]
  .all [p.identified refs,
    f.deathOfNominee.bound p.matter p.nominee "Tod des Nacherben" "Tatsächlicher Tod des bezeichneten eingesetzten Nacherben" refs,
    match f.deathOfNominee.observed.time with
    | some t => before p.matter.gift.deathAt t "Tod des Nacherben liegt nach dem ursprünglichen Erbfall" refs
    | none => gap "Tod des Nacherben ist nach dem tatsächlichen Erbfall zeitlich festgestellt" refs]

def Term.tied (term : Term) (p : Position) : Guard :=
  let m := p.matter
  let c := term.survival.matter
  .all [.check "Aufschiebende Bedingung, bedachte Person, Nachlass und Testament stimmen mit der Nacherbanordnung überein"
      (term.link == m.link && c.beneficiary == p.nominee && c.gift.clause == m.gift.clause &&
        c.gift.estate == m.gift.estate && c.gift.will.id == m.gift.will.id && c.gift.will.testator == m.gift.will.testator &&
        c.gift.deathAt == m.gift.deathAt && c.gift.will.review.asOf == p.asOf),
    fact "Für diese Nacherbeneinsetzung ist genau die zugeordnete Bedingung aufschiebend"
      term.survival.isSuspensive [survivalId, suspendedRef]]

def Facts.survivalForTerm (f : Facts) (term : Term) : Guard :=
  let c := term.survival
  let refs := [survivalId, suspendedRef]
  .all [f.deathKnown, term.tied f.continuation.fall.position, c.presumption, c.entry,
    .deny (fact "Der Erblasser ließ die Nacherbeneinsetzung unabhängig vom Erleben der Bedingung bestehen"
      term.survivalDispensedByWill refs),
    match f.deathOfNominee.observed.time, c.entryTime with
    | some died, some entered =>
      if died == entered then gap "Reihenfolge von Tod und Bedingungseintritt an gemeinsamer Zeitmarke ist geklärt" refs
      else if died < entered then
        if c.survival.established then fact "Behauptetes Erleben des Bedingungseintritts widerspricht dem früheren Tod der Person" .disputed refs
        else .check "Der eingesetzte Nacherbe starb vor Eintritt der aufschiebenden Bedingung" false
      else c.survival
    | _, _ => gap "Bedingungseintritt, Tod und Überleben sind im selben Vorgang zeitlich geklärt" refs]

def Facts.conditionAllowsPassing (f : Facts) : Guard :=
  let p := f.continuation.fall.position
  let refs := [survivalId, suspendedRef]
  match f.conditions with
  | .withoutSuspensive checked => fact "Die geprüfte Nacherbeneinsetzung steht unter keiner aufschiebenden Bedingung" checked refs
  | .suspensive term => .all [term.tied p, .any [
      fact "Für diese Bedingung verzichtet der ermittelte Wille auf das Erleben durch den ursprünglich Bedachten"
        term.survivalDispensedByWill refs,
      f.survivalForTerm term]]
  | .unclear => gap "Aufschiebende Bedingung und etwaige Überlebensanforderung sind bestimmt" refs
  | .disputed => fact "Art der aufschiebenden Bedingung oder Bedeutung des Überlebens ist streitig" .disputed refs

def Facts.qualifyingTime (f : Facts) : Guard := .all [f.deathKnown,
  match f.deathOfNominee.observed.time with
  | some t => .all [f.continuation.fall.beforeEntry t [transmissionId], f.continuation.preservedAt t]
  | none => gap "Tod des eingesetzten Nacherben liegt in der Zeit eines fortbestehenden Nacherbrechts vor dem Nacherbfall" [transmissionId]]

def Facts.passes (f : Facts) : Guard := .all [f.qualifyingTime, f.conditionAllowsPassing,
  .deny (fact "Ein anderer Wille des Erblassers schließt den Übergang gerade dieses Nacherbrechts aus"
    f.excludesTransmission [transmissionId])]

def Facts.passesToNamedHeir (f : Facts) : Guard :=
  let p := f.continuation.fall.position
  let refs := [transmissionId, ownEstateRef]
  .all [f.passes, match f.heir with
    | some h => .all [
        .check "Der zweite Erbfall und die ererbte Position betreffen den tatsächlich verstorbenen Nacherben und dessen eigenen Nachlass"
          (h.link == p.matter.link && h.predecessor == p.nominee && h.otherEstate != p.matter.gift.estate &&
            !h.otherEstate.isEmpty && !h.heir.isEmpty && h.heir != p.nominee),
        match h.otherOpening, f.deathOfNominee.observed.time with
        | some inheritedAt, some t => .check "Erbe des Nacherben ist für dessen tatsächlichen Tod geprüft" (inheritedAt == t)
        | _, _ => gap "Der maßgebliche eigene Erbfall des Nacherben ist der Erbenakte zeitlich zugeordnet" refs,
        fact "Die bezeichnete Person ist rechtsgeprüft Erbe des verstorbenen Nacherben geworden" h.inheritsFromPredecessor refs]
    | none => gap "Erben des tatsächlich verstorbenen Nacherben sind konkret geprüft" refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let who := f.continuation.fall.position.nominee
  let died := f.deathOfNominee.observed.time
  let conditional := match f.conditions with
    | .suspensive term => .all [f.deathKnown, term.tied f.continuation.fall.position, term.survival.presumption]
    | .withoutSuspensive checked => .deny (fact "Eine aufschiebende Bedingung fehlt" checked [survivalId])
    | .unclear => gap "Aufschiebende Bedingung der Nacherbschaft ist geklärt" [survivalId]
    | .disputed => fact "Aufschiebende Bedingung der Nacherbschaft ist streitig" .disputed [survivalId]
  [emit "2108-right-passes-by-nominees-own-death-before-successive-fall" who
    "Beim tatsächlichen Tod des Nacherben geht seine Nacherbenstellung im bezeichneten Umfang auf seine Erben über."
    [transmissionId] f.passes died,
   emit "2108-right-passes-to-verified-heir-of-nominee" (f.heir.map (·.heir) |>.getD who)
    "Die ausgewiesene Person erwirbt die Nacherbenstellung aus dem eigenen Erbfall des verstorbenen Nacherben. Der spätere Anfall der Erbschaft wird gesondert geprüft."
    [transmissionId, ownEstateRef] f.passesToNamedHeir died,
   emit "2108-presumptive-survival-remains-relevant-for-suspensive-condition" who
    "Bei dieser aufschiebend bedingten Nacherbeneinsetzung bleibt die Rechtsvermutung des § 2074 für das Erleben des Bedingungseintritts maßgeblich."
    [survivalId, suspendedRef] conditional]

end Transmission

namespace Extent

structure AdditionalShare where
  link : Link
  sourceId : String
  initialPerson : String
  departedCoheir : String
  departedClause : String
  legallyEffectiveAt : Option Tick := none
  increaseCausedByLoss : Evidence := .unknown
  /-- Die rechtliche Zeitmarke des zusätzlichen Erwerbs und der tatsächliche
      Ausfallvorgang sind unterschiedliche Felder. -/
  actualVacancy : Event
  deriving Repr

inductive GainEvidence where
  | computed (origin : Accrual.Facts) (route : Accrual.Route)
  | checkedOther (positivePortion : Rat) (legallyVerified : Evidence)
  | unclear | disputed
  deriving Repr

structure Gain where
  scope : AdditionalShare
  evidence : GainEvidence := .unclear
  contraryIntent : Evidence := .unknown
  deriving Repr

structure AdvanceLegacy where
  link : Link
  legacyClause : String
  subject : String
  awardedTo : String
  qualifiesAsAdvanceLegacy : Evidence := .unknown
  contraryIntent : Evidence := .unknown
  deriving Repr

structure Facts where
  continuation : Limitation.Facts
  gain : Option Gain := none
  legacy : Option AdvanceLegacy := none
  deriving Repr

def Gain.amount (g : Gain) : Option Rat := match g.evidence with
  | .computed origin route => (origin.additions route).bind fun shares =>
    (shares.find? (·.person == g.scope.initialPerson)).map (·.increment)
  | .checkedOther amount .yes => some amount
  | _ => none

def Gain.computedGuard (g : Gain) (p : Position) (origin : Accrual.Facts) (route : Accrual.Route) : Guard :=
  let m := p.matter
  let refs := [accretionId, accrualRef]
  .all [origin.admitted route,
    .check "Berechnete Anwachsung betrifft denselben Erblasser, Erbfall, Nachlass und Ausfallvorgang"
      (origin.gift.will.id == m.gift.will.id && origin.gift.will.testator == m.gift.will.testator &&
        origin.gift.estate == m.gift.estate && origin.gift.deathAt == m.gift.deathAt &&
        origin.gift.will.review.asOf == p.asOf && origin.vacancy.person == g.scope.departedCoheir &&
        origin.vacancy.appointmentClause == g.scope.departedClause &&
        origin.vacancy.event.time == g.scope.actualVacancy.observed.time && origin.vacancy.event.occurred == g.scope.actualVacancy.observed.occurred),
    match p.earlier.legal.arrangement.first, origin.layout with
    | .named h clause _, some layout => .check "Anwachsung fällt an genau die bezeichnete testamentarische Stellung des Vorerben"
        (h == g.scope.initialPerson && layout.positions.any (fun q => q.person == h && q.appointmentClause == clause))
    | _, _ => gap "Berechneter Anwachsungsempfänger und Vorerbenstellung sind eindeutig zugeordnet" refs,
    match g.amount with
    | some share => .check "Rechtlich und rechnerisch gestützter Zuwachs ist für diesen Vorerben positiv" (0 < share)
    | none => gap "Der von der Anwachsung getragene Zuwachs ist für diesen Vorerben bestimmt" refs]

def Gain.proven (g : Gain) (f : Limitation.Facts) : Guard :=
  let p := f.fall.position
  let s := g.scope
  let refs := [accretionId, accrualRef]
  .all [p.identified refs, p.firstIs s.initialPerson refs,
    .check "Zusätzlicher Erbteil, bisheriger Vorerbe und weggefallener anderer Miterbe sind konkret bezeichnet"
      (s.link == p.matter.link && !s.sourceId.isEmpty && !s.departedClause.isEmpty &&
        s.departedCoheir != s.initialPerson && !s.departedCoheir.isEmpty),
    s.actualVacancy.bound p.matter s.departedCoheir s.actualVacancy.id "Wegfall gerade dieses Miterben ist festgestellt" refs,
    fact "Gerade der festgestellte Wegfall hat diesen zusätzlichen Erbteil dem Vorerben verschafft"
      s.increaseCausedByLoss refs,
    match s.legallyEffectiveAt with
    | some t => .all [
        .check "Rechtlich bestimmter Anfall des zusätzlichen Erbteils liegt frühestens beim ursprünglichen Erbfall"
          (p.matter.gift.deathAt ≤ t),
        f.preservedAt t, f.fall.beforeEntry t refs]
    | none => gap "Rechtlich erheblicher Erwerbszeitpunkt des zusätzlichen Teils einschließlich etwaiger Rückwirkung ist bestimmt" refs,
    match g.evidence with
    | .computed origin route => g.computedGuard p origin route
    | .checkedOther amount checked => .all [.check "Rechtlich zugeordneter zusätzlicher Erbteil ist positiv und höchstens der Nachlass"
        (0 < amount && amount ≤ 1),
        fact "Außerhalb der geprüften Anwachsungsrechnung ist dieser bestimmte Anfall durch Wegfall eines Miterben rechtlich festgestellt" checked refs]
    | .unclear => gap "Herkunft und Umfang des rechtlich zusätzlich erlangten Erbteils sind geklärt" refs
    | .disputed => fact "Herkunft oder Umfang des zusätzlich erlangten Erbteils ist streitig" .disputed refs]

def Facts.accretionIncluded (f : Facts) : Guard :=
  let refs := [accretionId]
  match f.gain with
  | some g => .all [g.proven f.continuation, f.continuation.fall.position.matter.gift.inDoubt refs,
      .deny (fact "Der Erblasser erfasste den zusätzlich angefallenen Erbteil nach Auslegung nicht mit dem Nacherbrecht"
        g.contraryIntent refs)]
  | none => gap "Zusätzlich angefallener Erbteil aus dem Wegfall eines Miterben ist geprüft" refs

def Facts.advanceExcluded (f : Facts) : Guard :=
  let p := f.continuation.fall.position
  let refs := [legacyId, advanceRef]
  match f.legacy with
  | some legacy => .all [p.identified refs, p.firstIs legacy.awardedTo refs,
      f.continuation.preservedAt p.matter.gift.deathAt,
      .check "Vorausvermächtnis ist demselben Nachlass und derselben Vorerbenstellung zugeordnet und als eigene Zuwendung bezeichnet"
        (legacy.link == p.matter.link && !legacy.subject.isEmpty && !legacy.legacyClause.isEmpty &&
          legacy.legacyClause != p.matter.gift.clause),
      fact "Die Zuwendung ist ein dem Vorerben gewährtes Vorausvermächtnis" legacy.qualifiesAsAdvanceLegacy refs,
      p.matter.gift.inDoubt refs,
      .deny (fact "Die Auslegung ergibt eine Erstreckung des Nacherbrechts auf dieses Vorausvermächtnis"
        legacy.contraryIntent refs)]
  | none => gap "Eigenständiges Vorausvermächtnis an den Vorerben und sein Gegenstand sind bestimmt" refs

def Facts.findings (f : Facts) : List (Branch String) :=
  let p := f.continuation.fall.position
  let who := p.nominee
  let gainId := f.gain.map (·.scope.sourceId) |>.getD who
  let detail := match f.gain.bind Gain.amount with
    | some amount => s!"Das Nacherbrecht erfasst im Zweifel den zugeordneten Zuwachs von {amount} des Nachlasses."
    | none => "Das Nacherbrecht erfasst im Zweifel den nachgewiesenen zusätzlichen Erbteil aus dem Wegfall eines Miterben."
  [emit "2110-presumptively-includes-additional-share-from-coheir-vacancy" gainId detail
    [accretionId, accrualRef] f.accretionIncluded (f.gain.bind (·.scope.legallyEffectiveAt)),
   emit "2110-presumptively-excludes-initial-heirs-advance-legacy" (f.legacy.map (·.subject) |>.getD who)
    "Ein dem Vorerben gewährtes Vorausvermächtnis wird im Prüfungszweifel vom Nacherbrecht nicht erfasst."
    [legacyId, advanceRef] f.advanceExcluded]

end Extent

structure AcquisitionCheck where
  expiration : Limitation.Facts
  capacity : Capacity.Facts
  childlessness : Dossier ChildlessInitial.Facts := .openRecord
  otherConditionsEstablished : Evidence := .unknown
  deriving Repr

def AcquisitionCheck.requirements (f : AcquisitionCheck) : Guard :=
  let p := f.expiration.fall.position
  let refs := [capacityId, limitId, childlessId]
  .all [.check "Erbfähigkeit, Frist und Nacherbfall prüfen dieselbe Person und Nachlassposition"
      (p.sameAssessment f.capacity.fall.position),
    f.capacity.capable,
    match f.expiration.fall.moment with
    | some t => f.expiration.preservedAt t
    | none => gap "Erwerbszeitpunkt für die Dreißigjahresgrenze ist festgestellt" [limitId],
    match f.childlessness with
    | .ruledOut checked => fact "§ 2107 enthält nach rechtlicher Prüfung keine zusätzliche Einschränkung für diese Nacherbschaft" checked [childlessId]
    | .documented assessed => .all [
        .check "Befund zur Kinderlosigkeit betrifft denselben Nachlass und Nacherbfall" (p.sameAssessment assessed.fall.position),
        assessed.executionScope,
        .any [.deny assessed.presumption, assessed.satisfied]]
    | .openRecord => gap "Eine mögliche Einschränkung nach § 2107 ist geprüft" [childlessId]
    | .disputed => fact "Eine mögliche Einschränkung nach § 2107 ist streitig" .disputed [childlessId],
    fact "Sonstige Voraussetzungen der konkreten Nacherbfolge sind rechtlich festgestellt"
      f.otherConditionsEstablished refs]

def AcquisitionCheck.toEarlier? (f : AcquisitionCheck) : Option TimingFacts := do
  let p := f.expiration.fall.position
  let t ← f.expiration.fall.moment
  if !f.requirements.established then none
  else if p.earlier.acquiredByLater.any (fun prior => prior.link != p.matter.link || prior.person != p.nominee ||
      prior.asOfEvent != some t || prior.legallyDeterminedCapacity == .no || prior.legallyDeterminedCapacity == .disputed ||
      prior.remainingEligibility == .no || prior.remainingEligibility == .disputed) then none
  else some { p.earlier with acquiredByLater := some ⟨p.matter.link, p.nominee, some t, .yes, .yes⟩ }

def AcquisitionCheck.finding (f : AcquisitionCheck) : Branch String :=
  let p := f.expiration.fall.position
  let refs := [capacityId, childlessId, limitId]
  emit "2107-2109-acquisition-conditions-feed-earlier-rule" p.nominee
    "Die geprüften tatsächlichen und rechtlichen Voraussetzungen tragen den Nacherbanfall im bezeichneten Ausschnitt."
    refs
    (match f.toEarlier? with
     | some adjusted => adjusted.acquisition p.clock
     | none => .all [f.requirements, gap "Eine widerspruchsfreie Anschlussakte ist mit dem bisherigen Erwerbsbefund verbunden" refs])
    f.expiration.fall.moment

structure Case where
  limitation : Limitation.Facts
  childless : Option ChildlessInitial.Facts := none
  capacity : Option Capacity.Facts := none
  transmission : Option Transmission.Facts := none
  extent : Option Extent.Facts := none
  acquisition : Option AcquisitionCheck := none
  deriving Repr

def Case.recordedDeath (c : Case) (p : Position) : Option Event :=
  let capacityDeath := c.capacity.bind fun v =>
    if (v.fall.position.sameAssessment p) then v.death.filter (recordedNomineeDeath · p) else none
  let transmissionDeath := c.transmission.bind fun v =>
    if v.continuation.fall.position.sameAssessment p && recordedNomineeDeath v.deathOfNominee p then
      some v.deathOfNominee else none
  match capacityDeath, transmissionDeath with
  | some life, some succession => some { life with
      observed := TestamentaryConditionsAndStatus.combineActualOccurrence life.observed succession.observed }
  | some life, none => some life
  | none, possible => possible

def Case.checkedCapacity (c : Case) (f : Capacity.Facts) : Capacity.Facts :=
  match c.recordedDeath f.fall.position with
  | some death => { f with death := some death }
  | none => f

def Case.checkedTransmission (c : Case) (f : Transmission.Facts) : Transmission.Facts :=
  match c.recordedDeath f.continuation.fall.position with
  | some death => { f with deathOfNominee := death }
  | none => f

def Case.findings (c : Case) : List (Branch String) :=
  c.limitation.findings ++ c.childless.elim [] ChildlessInitial.Facts.findings ++
    c.capacity.elim [] (fun f => (c.checkedCapacity f).findings) ++
    c.transmission.elim [] (fun f => (c.checkedTransmission f).findings) ++
    c.extent.elim [] Extent.Facts.findings ++
    c.acquisition.elim [] (fun f => [({ f with capacity := c.checkedCapacity f.capacity } : AcquisitionCheck).finding])

def Case.toPackageCase (c : Case) : PackageCase :=
  c.limitation.fall.position.matter.gift.will.review.toCase c.findings [
    "Der ursprüngliche Erbfall, der Eintritt der Nacherbfolge und ein eigener Erbfall des eingesetzten Nacherben haben jeweils einen eigenen Zeitbezug.",
    "Die Dreißigjahresgrenze ist eine rechtlich vorgeprüfte Kalenderangabe. Fehlende Ereignisse setzen eine für die konkrete Stellung und das Prüfintervall vollständige Akte voraus.",
    "Der Übergang der Nacherbenstellung, der spätere Anfall der Erbschaft und der Umfang des Rechts werden einzeln geprüft."]

namespace Examples

private def base (id description : String) (asOf : Tick := 170) : Matter :=
  ⟨⟨⟨⟨id, description, asOf, .yes⟩, "Testament S", "Susanna", .at 8⟩,
     "Klausel N18", "Nachlass Susanna", 26, .yes, .yes, .unknown, .yes⟩, "Gartenteil", .yes⟩

private def event (m : Matter) (id who : String) (atTime : Tick) : Event :=
  ⟨m.link, id, who, .at atTime, .yes⟩

private def arrangement (m : Matter) (first : String := "Mara") (conceived : Evidence := .yes)
    (timing : EndRule := .leftUnspecified .yes) : Arrangement :=
  ⟨m, .named first m.position .yes, .named ⟨m.link, "Noemi", some 26, .natural conceived, .yes, none, .unclear⟩,
    timing, .other, ⟨.yes, .no, .no, .no⟩⟩

private def defaultPosition (id description : String) (fall : Option Tick := some 90) (asOf : Tick := 170)
    (conceived : Evidence := .yes) (doubt : Evidence := .yes) : Position :=
  let original := base id description asOf
  let m := { original with gift := { original.gift with interpretiveDoubt := doubt } }
  ⟨{ legal := { arrangement := arrangement m "Mara" conceived }, initial := some ⟨m.link, "Mara", .at 26, .yes⟩,
     deathOfInitial := fall.map (event m "Tod des Vorerben" "Mara") }, .deathOfInitial, "Noemi"⟩

private def specificPosition (id description first trigger subject : String) (happened : Option Tick)
    (conceived : Evidence := .yes) (doubt : Evidence := .yes) : Position :=
  let original := base id description
  let m := { original with gift := { original.gift with interpretiveDoubt := doubt } }
  ⟨{ legal := {
      arrangement := arrangement m first conceived (.specified trigger subject .yes)
      trigger := happened.map (event m trigger subject) }, initial := some ⟨m.link, first, .at 26, .yes⟩ }, .specified, "Noemi"⟩

private def deadline (p : Position) : Limitation.Deadline := ⟨p.matter.link, 26, some 120, .yes⟩
private def withoutExceptions (p : Position) (dossier : Option PendingRecord := none) : Limitation.Facts :=
  ⟨⟨p, dossier⟩, deadline p, .ruledOut .yes, .ruledOut .yes⟩
private def beforeDefault (p : Position) (dossier : Option PendingRecord := none) : Limitation.Facts :=
  ⟨⟨p, dossier⟩, deadline p, .openRecord, .ruledOut .yes⟩

private def lineage (p : Position) (had known atDeath : Evidence) : ChildlessInitial.Facts :=
  ⟨⟨p, none⟩, ⟨p.matter.link, "Mara", "Susanna", some 8, .yes, had, known⟩,
    .yes, .no, some ⟨event p.matter "Tod des Vorerben" "Mara" 90, some 90, atDeath⟩⟩

private def childlessBoth (id description : String) (had known atDeath : Evidence) : Case :=
  let p := defaultPosition id description
  ⟨beforeDefault p, some (lineage p had known atDeath), none, none, none, none⟩

private def knewNone := childlessBoth "T2107-descendant-is-childless-at-execution-and-death"
  "Mara ist Abkömmling von Susanna und war bei Errichtung kinderlos. Die spätere Erbfolge ist für die Zeit nach Maras Tod bestimmt. Bei t90 stirbt Mara ohne Nachkommenschaft."
  .no .no .no
private def unknownToTestator := childlessBoth "T2107-existing-descendant-was-unknown-to-testator"
  "Mara hatte bei Errichtung einen Abkömmling, dessen Vorhandensein Susanna nicht kannte. Beim Tod Maras ist rechtlich maßgebliche Nachkommenschaft festgestellt."
  .yes .no .yes
private def wantedAnyway : Case := childlessBoth "T2107-known-descendant-at-execution-precludes-default"
    "Susanna wusste bei Errichtung von Maras bereits vorhandenem Abkömmling. Es gibt keinen weiteren eigenständigen Beleg für eine Bedingung der Kinderlosigkeit."
    .yes .yes .yes
private def lineageUnknown := childlessBoth "T2107-death-known-but-descendants-status-open"
  "Susanna kannte bei Errichtung keinen Abkömmling Maras. Mara stirbt bei t90, die rechtliche Einordnung der Nachkommenschaft beim Tod ist ungeklärt."
  .unknown .no .unknown
private def dateMisbound : Case :=
  let c := childlessBoth "T2107-wrong-execution-snapshot-does-not-open-acquisition-bridge"
    "Die Abstammungs- und Kenntnisakte betrifft t9. Die Verfügung wurde bei t8 errichtet."
    .no .no .no
  { c with childless := c.childless.map (fun v => { v with execution := { v.execution with atExecution := some 9 } }) }

private def ability (p : Position) (life : IntestateSuccession.VitalFacts) (time : Tick := 90) : Capacity.Facts :=
  ⟨⟨p, none⟩, p.matter.link, some time, .natural ⟨"Noemi", life⟩, none⟩
private def birthEvidence (conception : Tick := 87) : IntestateSuccession.VitalFacts :=
  ⟨.notYetBorn, some conception, .yes, some 98, .yes⟩
private def lifeCase (id description : String) (life : IntestateSuccession.VitalFacts) (time : Tick := 90)
    (asOf : Tick := 170) : Case :=
  let p := if life.atFall == .notYetBorn then defaultPosition id description (some 90) asOf .no .no
    else defaultPosition id description (some 90) asOf
  ⟨beforeDefault p, none, some (ability p life time), none, none, none⟩
private def living := lifeCase "T2108-1923-living-at-the-successive-fall"
  "Noemi lebt beim tatsächlichen Nacherbfall t90. Der ursprüngliche Erbfall lag bei t26."
  { atFall := .living }
private def laterBirth := lifeCase "T2108-1923-conceived-before-successive-fall-and-later-born-alive"
  "Bei t90 war die bedachte Person bereits gezeugt. Die nachgeholte Prüfung belegt ihre Lebendgeburt t98."
  (birthEvidence 87)
private def birthPending := lifeCase "T2108-1923-later-live-birth-still-in-the-future"
  "Bei Bewertung t94 ist der geplante Geburtszeitpunkt t98 noch nicht erreicht. Die Lebendgeburt steht bis dahin aus."
  { birthEvidence 87 with laterLiveBirthAt := none, laterLiveBirthEstablished := .unknown } 90 94
private def notConceived := lifeCase "T2108-1923-conception-after-successive-fall-does-not-suffice"
  "Noemi wurde erst bei t91 und damit nach dem Nacherbfall t90 gezeugt."
  (birthEvidence 91)
private def wrongVitalDate := lifeCase "T2108-1923-vital-record-of-original-opening-cannot-be-reused"
  "Der Lebensbefund trägt die frühere Erbfallzeit t26. Für die spätere Stellung ist der tatsächliche Nacherbfall bei t90 maßgeblich."
  { atFall := .living } 26

private def transmission (p : Position) (deathAt : Tick) (pending : Option PendingRecord := none) : Transmission.Facts :=
  ⟨beforeDefault p pending, event p.matter "Tod des Nacherben" "Noemi" deathAt,
    .withoutSuspensive .yes, .no, some ⟨p.matter.link, "Noemi", "Nachlass Noemi", some deathAt, "Sven", .yes⟩⟩
private def transmitted (id description : String) (deathAt : Tick := 73) (fallAt : Option Tick := some 90)
    (complete : Bool := true) : Case :=
  let p := defaultPosition id description fallAt
  let docket := if complete && fallAt.isNone then some ⟨p.matter.link, p.nominee, deathAt, true, .yes⟩ else none
  let t := transmission p deathAt docket
  ⟨t.continuation, none, none, some t, none, none⟩
private def ordinaryTransmission := transmitted "T2108-right-transmits-at-nominees-death-before-successive-fall"
  "Noemi stirbt bei t73 nach Erbfall t26 und vor Nacherbfall t90. Ihr eigener Erbe Sven ist feststehend. Die Verfügung ordnet für diesen Fall keinen Ausschluss an."
private def deathAndLiving : Case :=
  let c := transmitted "T2108-transmission-death-and-later-life-assertion-are-incompatible"
    "Noemis erst später prüfbarer Erbfähigkeitsbefund behauptet, sie habe bei t90 gelebt. Die Nachfolgeakte verzeichnet ihren Tod bei t73."
  { c with capacity := some (ability c.limitation.fall.position { atFall := .living }) }
private def differentDeathDates : Case :=
  let c := transmitted "T2108-same-death-with-conflicting-dates-remains-open"
    "Die auf denselben Tod Noemis bezogenen Urkunden nennen t73 und t79. Ihr genauer eigener Erbfall bleibt offen."
  let p := c.limitation.fall.position
  { c with capacity := some { ability p { atFall := .predeceased } with
    death := some (event p.matter "Tod des Nacherben" p.nominee 79) } }
private def beforeOpening := transmitted "T2108-death-before-original-opening-does-not-transmit"
  "Noemi stirbt bereits bei t22 und damit vor dem ursprünglichen Erbfall t26." 22
private def simultaneous := transmitted "T2108-same-timestamp-does-not-prove-before-fall"
  "Tod Noemis und Nacherbfall tragen dieselbe Zeitmarke t90. Die tatsächliche Reihenfolge ist offen." 90
private def judgmentInPending := transmitted "T2108-right-transmits-while-successive-fall-is-still-pending"
  "Noemi stirbt bei t73. Für genau ihre Stellung ist bis einschließlich t73 festgestellt, dass der Nacherbfall noch aussteht." 73 none
private def unknownAtDeath := transmitted "T2108-missing-fall-dossier-keeps-passage-open"
  "Der Tod Noemis bei t73 ist belegt. Ob bis dahin der Nacherbfall eingetreten ist, ist ungeklärt." 73 none false
private def contraryWill : Case :=
  let c := transmitted "T2108-testators-contrary-intent-bars-transmission"
    "Die Nacherbenstellung soll nach der geprüften Verfügung mit Noemis Tod ohne Übergang auf ihre Erben enden."
  { c with transmission := c.transmission.map (fun v => { v with excludesTransmission := .yes }) }

private def conditional (id description : String) (entry : Tick) (lived : Evidence) (dispensed : Evidence := .no) : Case :=
  let p := defaultPosition id description
  let term : Transmission.Term := ⟨p.matter.link,
    ⟨⟨p.matter.gift, "Bedingung B", "Noemi", .yes, .at entry⟩, .yes, .actual, ⟨"Noemi", "Bedingung B", some entry, lived⟩⟩,
    dispensed⟩
  let t := { transmission p 73 with conditions := .suspensive term }
  ⟨t.continuation, none, none, some t, none, none⟩
private def conditionOutlived := conditional "T2108-2074-nominee-survives-suspensive-condition"
  "Noemi erlebt bei t67 die aufschiebende Bedingung, stirbt bei t73 und damit vor Nacherbfall t90." 67 .yes
private def conditionNotOutlived := conditional "T2108-2074-death-before-condition-bars-transfer"
  "Noemi stirbt bei t73. Die aufschiebende Bedingung tritt bei t82 und der Nacherbfall bei t90 ein." 82 .no
private def conditionWaived := conditional "T2108-2074-express-waiver-preserves-contingent-transfer"
  "Die Verfügung bringt den geprüften Willen zum Ausdruck, dass das Recht auch bei Tod vor Bedingungseintritt übergehen soll. Noemi stirbt bei t73, der Bedingungseintritt liegt bei t82."
  82 .no .yes
private def conditionLifeContradicts := conditional "T2108-2074-verified-earlier-death-disputes-later-survival"
  "Noemis Tod bei t73 und die Behauptung, sie habe den Bedingungseintritt bei t82 erlebt, sind als widersprechende Belege eingetragen."
  82 .yes

private def noException (id description : String) (when : Option Tick) (closed : Bool := true) : Case :=
  let p := specificPosition id description "Mara" "Beendigung der Lagerung" "Lagerhalle M" when
  let d := if closed && when.isNone then some ⟨p.matter.link, p.nominee, 120, false, .yes⟩ else none
  ⟨withoutExceptions p d, none, none, none, none, none⟩
private def expiresNone := noException "T2109-closed-file-without-entry-before-cutoff"
  "Die gesetzlich nach dem Erbfall t26 bestimmte Grenze ist t120. Die vollständige Akte belegt bis zum Ablauf keinen Nacherbfall. Beide Ausnahmegruppen sind geprüft und ausgeschlossen." none
private def expiresAt := noException "T2109-entry-on-first-excluded-marker-is-too-late"
  "Die Lagerung endet beim ersten ausgeschlossenen Zeitpunkt t120. Der Zeitpunkt ist gesetzlich vorgeprüft, die beiden Ausnahmegruppen sind ausgeschlossen." (some 120)
private def timely := noException "T2109-proven-entry-before-thirty-years-is-sufficient"
  "Der Nacherbfall liegt fest bei t119, die erste ausgeschlossene Zeitmarke ist t120." (some 119)
private def expiryOpen := noException "T2109-missing-closed-history-keeps-expiry-unsettled"
  "Die kalendarische Grenze ist geprüft. Ob der Nacherbfall vorher schon eintrat, bleibt mangels geschlossener Ereignisakte offen." none false
private def wrongDeadline : Case :=
  let c := noException "T2109-calendar-from-other-opening-does-not-preserve-or-expire"
    "Die vorgelegte Kalenderakte ging von einem anderen tatsächlichen Erbfall aus. Der Nacherbfall ist offen." none false
  { c with limitation := { c.limitation with deadline := { c.limitation.deadline with actualOpening := 20 } } }

private def personal (id description first subject : String) (role : Limitation.HolderRole)
    (nature : Limitation.EventNature) (asOfOpening : Tick := 26) : Case :=
  let p := specificPosition id description first "Personalereignis P" subject (some 132)
  let event : Limitation.PersonalEvent := ⟨p.matter.link, subject, role, .stated "Personalereignis P", some asOfOpening, nature, .yes⟩
  ⟨{ withoutExceptions p with personal := .documented event }, none, none, none, none, none⟩
private def exceptionLiving := personal "T2109-personal-event-bearer-alive-at-original-opening"
  "Der Nacherbfall ist für ein Ereignis in der Person Maras bei t132 angeordnet. Mara war beim ursprünglichen Erbfall t26 am Leben."
  "Mara" "Mara" .initial (.natural .yes)
private def exceptionWrongVitalDate := personal "T2109-living-status-at-different-date-does-not-suffice"
  "Der Lebensbefund Maras ist nur für einen anderen Zeitpunkt geprüft. Dieses Datum liegt erst nach dem tatsächlichen Erbfall t26." "Mara" "Mara" .initial (.natural .yes) 58
private def exceptionNotLiving := personal "T2109-confirmed-absence-of-life-at-original-opening-rules-out-personal-exception"
  "Der Lebensbefund für das in Noemis Person angeordnete Ereignis ist zum tatsächlichen Erbfall t26 geprüft. Ihr Leben im für § 2109 rechtlich maßgeblichen Sinne ist zu diesem Zeitpunkt ausdrücklich verneint."
  "Mara" "Noemi" .examinedNominee (.natural .no)
private def corporateBearer := personal "T2109-corporate-event-bearer-does-not-extend-limitation"
  "Das für die Nacherbfolge bezeichnete Ereignis betrifft die als Vorerbin eingesetzte Garten GmbH selbst. Die erste ausgeschlossene Zeitmarke liegt vor dem Ereignis."
  "Garten GmbH" "Garten GmbH" .initial .legalEntity
private def corporateBystander := personal "T2109-unrelated-corporate-initial-heir-does-not-bar-natural-person-exception"
  "Eine GmbH ist Vorerbin. Die Nacherbfolge knüpft an ein Ereignis in der beim tatsächlichen Erbfall lebenden Noemi an."
  "Garten GmbH" "Noemi" .examinedNominee (.natural .yes)
private def siblingBirth : Case :=
  let p := specificPosition "T2109-designated-sibling-birth-remains-exempt"
    "Noemi war beim ursprünglichen Erbfall noch ungezeugt. Die Verfügung beruft die künftige Schwester der Vorerbin für den klar bezeichneten Fall ihrer Geburt."
    "Mara" "Geburt der Schwester" "Noemi" (some 132) .no .no
  let s : Limitation.SiblingOrder := ⟨p.matter.link, "Mara", .initial, "Noemi", "Geburt der Schwester", .yes⟩
  ⟨{ withoutExceptions p with sibling := .documented s }, none, none, none, none, none⟩
private def wrongSibling : Case :=
  let p := specificPosition "T2109-birth-of-different-sibling-does-not-preserve-appointment"
    "Die testamentarische Anordnung knüpft an die Geburt Sinas an. Als Nacherbin ist ausdrücklich eine andere Person eingesetzt."
    "Mara" "Geburt einer Schwester" "Sina" (some 132) .no .no
  let s : Limitation.SiblingOrder := ⟨p.matter.link, "Mara", .initial, "Sina", "Geburt einer Schwester", .yes⟩
  ⟨{ withoutExceptions p with sibling := .documented s }, none, none, none, none, none⟩
private def misboundSibling : Case :=
  let p := specificPosition "T2109-document-for-another-birth-leaves-own-sibling-exception-open"
    "Das Testament knüpft an Noemis Geburt an. Die vorliegende ergänzende Akte wurde zu Sinas Geburt erstellt. Eine passende Verwandtschaftsfeststellung fehlt."
    "Mara" "Geburt als Auslöser" "Noemi" (some 132) .no .no
  let s : Limitation.SiblingOrder := ⟨p.matter.link, "Mara", .initial, "Sina", "Geburt als Auslöser", .yes⟩
  ⟨{ withoutExceptions p with sibling := .documented s }, none, none, none, none, none⟩

private def supportingAccretion (p : Position) : Accrual.Facts :=
  let m := p.matter
  { gift := m.gift
    source := .prechecked m.gift ⟨[⟨"Mara", "Gartenteil", none, mkRat 1 2⟩,
      ⟨"René", "Andere Klausel", none, mkRat 1 2⟩], 0⟩ .yes
    coverage := .exclusivelyTestamentary .yes
    vacancy := ⟨"René", "Andere Klausel", none, .renunciation, .at 45, .yes, .yes, .yes⟩
    testamentaryExclusion := some ⟨m.gift.will.id, "René", "Andere Klausel", none, .no⟩
    substituteHasPriority := some ⟨m.gift.will.id, "René", "Andere Klausel", none, .no⟩ }

private def scopes (id description : String) : Case :=
  let p := defaultPosition id description
  let bounds := beforeDefault p
  let m := p.matter
  let gain : Extent.Gain := ⟨⟨m.link, "zusätzlicher Halbanteil R", "Mara", "René", "Andere Klausel", some 26, .yes,
    event m "Ausschlagung des René" "René" 45⟩, .computed (supportingAccretion p) .allRemaining, .no⟩
  let legacy : Extent.AdvanceLegacy := ⟨m.link, "Vorausvermächtnis G", "Gemälde G", "Mara", .yes, .no⟩
  ⟨bounds, none, none, none, some ⟨bounds, some gain, some legacy⟩, none⟩
private def inheritedExtent := scopes "T2110-verified-accretion-and-separate-advance-legacy"
  "René schlägt bei t45 aus. Der dadurch rechtlich bei t26 angewachsene Halbanteil gehört im Zweifel zum Nacherbrecht an Maras Stellung. Das Gemälde G ist Mara durch ein gesondertes Vorausvermächtnis zugewendet."
private def laterPurchase : Case :=
  let c := scopes "T2110-private-purchase-is-no-coheir-vacancy-accretion"
    "Mara erwirbt außerhalb des Miterbenausfalls einen zusätzlichen Anteil. Die konkrete Kausalität des Verlusts von René ist verneint."
  { c with extent := c.extent.map fun f => {
      f with
      gain := f.gain.map fun g => {
        g with
        scope := { g.scope with increaseCausedByLoss := .no, legallyEffectiveAt := some 50 }
        evidence := .checkedOther (mkRat 1 2) .yes } } }
private def otherCoheir : Case :=
  let c := scopes "T2110-accretion-from-other-coheir-does-not-establish-this-gain"
    "Die Rechnung betrifft den Ausfall Renés, die vorgelegte Zuwachsakte legt jedoch den Ausfall von Tom zugrunde."
  { c with extent := c.extent.map fun f => { f with gain := f.gain.map fun g => { g with
      scope := { g.scope with departedCoheir := "Tom", actualVacancy := event c.limitation.fall.position.matter "Ausschlagung von Tom" "Tom" 45 } } } }
private def gainUnverified : Case :=
  let c := scopes "T2110-open-legal-attribution-of-gain"
    "Die ausgeschiedene Person und das Datum sind bekannt. Der rechnerische und rechtliche Nachweis des zusätzlichen Anteils steht noch aus."
  { c with extent := c.extent.map fun f => { f with gain := f.gain.map fun g => { g with evidence := .unclear } } }
private def legacyElsewhere : Case :=
  let c := scopes "T2110-advance-legacy-of-other-heir-is-outside-scope"
    "Das gesonderte Vorausvermächtnis ist Lena zugewendet, während Mara die geprüfte erste Erbenstellung innehat."
  { c with extent := c.extent.map fun f => { f with legacy := f.legacy.map fun g => { g with awardedTo := "Lena" } } }
private def extentContrary : Case :=
  let c := scopes "T2110-contrary-will-replaces-both-presumptions"
    "Für den Zusatzanteil ergibt die Auslegung einen Ausschluss. Für das besondere Vorausvermächtnis ergibt sie eine Einbeziehung in das Nacherbrecht."
  { c with extent := c.extent.map fun f => {
      f with
      gain := f.gain.map (fun g => { g with contraryIntent := .yes })
      legacy := f.legacy.map (fun g => { g with contraryIntent := .yes }) } }

private def bridge (c : Case) : Case :=
  let p := c.limitation.fall.position
  let cap := ability p { atFall := .living }
  let state := c.childless.map Dossier.documented |>.getD .openRecord
  { c with capacity := some cap, acquisition := some ⟨c.limitation, cap, state, .yes⟩ }

private def allCases : List Case := [bridge knewNone, bridge unknownToTestator, wantedAnyway, lineageUnknown, bridge dateMisbound,
  living, laterBirth, birthPending, notConceived, wrongVitalDate,
  ordinaryTransmission, deathAndLiving, differentDeathDates, beforeOpening, simultaneous, judgmentInPending, unknownAtDeath, contraryWill,
  conditionOutlived, conditionNotOutlived, conditionWaived, conditionLifeContradicts,
  expiresNone, expiresAt, timely, expiryOpen, wrongDeadline, exceptionLiving, exceptionWrongVitalDate, exceptionNotLiving,
  corporateBearer, corporateBystander, siblingBirth, wrongSibling, misboundSibling,
  inheritedExtent, laterPurchase, otherCoheir, gainUnverified, legacyElsewhere, extentContrary]

def cases : List PackageCase := allCases.map Case.toPackageCase

end Examples

private def status (g : Guard) : Evidence := if g.established then .yes else if g.established false then .no else .unknown

open Examples in
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem childless_restriction_requires_both_temporal_family_snapshots :
    status (knewNone.childless.elim .bottom ChildlessInitial.Facts.presumption) = .yes ∧
    status (knewNone.childless.elim .bottom ChildlessInitial.Facts.satisfied) = .yes ∧
    status (unknownToTestator.childless.elim .bottom ChildlessInitial.Facts.presumption) = .yes ∧
    status (unknownToTestator.childless.elim .bottom ChildlessInitial.Facts.barred) = .yes ∧
    status (wantedAnyway.childless.elim .bottom ChildlessInitial.Facts.presumption) = .no ∧
    status (lineageUnknown.childless.elim .bottom ChildlessInitial.Facts.satisfied) = .unknown ∧
    status ((bridge knewNone).acquisition.elim .bottom (·.finding.guard)) = .yes ∧
    status ((bridge unknownToTestator).acquisition.elim .bottom (·.finding.guard)) = .no ∧
    status ((bridge dateMisbound).acquisition.elim .bottom (·.finding.guard)) = .no := by decide

open Examples in
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem capacity_uses_successive_fall_for_life_and_conception :
    status (living.capacity.elim .bottom Capacity.Facts.capable) = .yes ∧
    status (laterBirth.capacity.elim .bottom (·.natural true)) = .yes ∧
    status (birthPending.capacity.elim .bottom Capacity.Facts.capable) = .unknown ∧
    status (notConceived.capacity.elim .bottom Capacity.Facts.capable) = .no ∧
    status (wrongVitalDate.capacity.elim .bottom Capacity.Facts.capable) = .no ∧
    status (deathAndLiving.capacity.elim .bottom (fun f => (deathAndLiving.checkedCapacity f).capable)) = .unknown := by decide

open Examples in
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem transmission_is_timed_to_nominees_different_death_and_respects_suspension :
    status (ordinaryTransmission.transmission.elim .bottom Transmission.Facts.passesToNamedHeir) = .yes ∧
    status (beforeOpening.transmission.elim .bottom Transmission.Facts.passes) = .no ∧
    status (simultaneous.transmission.elim .bottom Transmission.Facts.passes) = .unknown ∧
    status (judgmentInPending.transmission.elim .bottom Transmission.Facts.passes) = .yes ∧
    status (unknownAtDeath.transmission.elim .bottom Transmission.Facts.passes) = .unknown ∧
    status (contraryWill.transmission.elim .bottom Transmission.Facts.passes) = .no ∧
    status (conditionOutlived.transmission.elim .bottom Transmission.Facts.passes) = .yes ∧
    status (conditionNotOutlived.transmission.elim .bottom Transmission.Facts.passes) = .no ∧
    status (conditionWaived.transmission.elim .bottom Transmission.Facts.passes) = .yes ∧
    status (conditionLifeContradicts.transmission.elim .bottom Transmission.Facts.passes) = .unknown ∧
    status (differentDeathDates.transmission.elim .bottom (fun f => (differentDeathDates.checkedTransmission f).passes)) = .unknown := by decide

open Examples in
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem statutory_limit_tracks_prior_event_coverage_and_each_exception :
    status expiresNone.limitation.expired = .yes ∧ status expiresAt.limitation.expired = .yes ∧
    status timely.limitation.expired = .no ∧ status (timely.limitation.preservedAt 170) = .yes ∧
    status expiryOpen.limitation.expired = .unknown ∧ status (wrongDeadline.limitation.preservedAt 170) = .no ∧
    status exceptionLiving.limitation.personalException = .yes ∧ status exceptionLiving.limitation.expired = .no ∧
    status exceptionWrongVitalDate.limitation.personalException = .unknown ∧ status exceptionWrongVitalDate.limitation.expired = .unknown ∧
    status exceptionNotLiving.limitation.personalException = .no ∧ status exceptionNotLiving.limitation.expired = .yes ∧
    status corporateBearer.limitation.juridicalBearer = .yes ∧ status corporateBearer.limitation.expired = .yes ∧
    status corporateBystander.limitation.personalException = .yes ∧ status corporateBystander.limitation.juridicalBearer = .no ∧
    status siblingBirth.limitation.siblingException = .yes ∧ status siblingBirth.limitation.expired = .no ∧
    status wrongSibling.limitation.siblingException = .no ∧ status wrongSibling.limitation.expired = .yes ∧
    status misboundSibling.limitation.siblingException = .unknown ∧ status misboundSibling.limitation.expired = .unknown := by decide

open Examples in
set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem extent_treats_the_accruing_share_and_advance_legacy_as_distinct_objects :
    status (inheritedExtent.extent.elim .bottom Extent.Facts.accretionIncluded) = .yes ∧
    inheritedExtent.extent.bind (·.gain.bind Extent.Gain.amount) = some (mkRat 1 2) ∧
    status (inheritedExtent.extent.elim .bottom Extent.Facts.advanceExcluded) = .yes ∧
    status (laterPurchase.extent.elim .bottom Extent.Facts.accretionIncluded) = .no ∧
    status (otherCoheir.extent.elim .bottom Extent.Facts.accretionIncluded) = .no ∧
    status (gainUnverified.extent.elim .bottom Extent.Facts.accretionIncluded) = .unknown ∧
    status (legacyElsewhere.extent.elim .bottom Extent.Facts.advanceExcluded) = .no ∧
    status (extentContrary.extent.elim .bottom Extent.Facts.accretionIncluded) = .no ∧
    status (extentContrary.extent.elim .bottom Extent.Facts.advanceExcluded) = .no := by decide

def package : Package :=
  ⟨"successive-inheritance-continuation", "BGB §§ 2107–2110 – Überleben, Übergang, Zeitgrenze und Umfang der Nacherbschaft", Examples.cases⟩

end GermanLegalLean.BGB.SuccessiveInheritanceContinuation
