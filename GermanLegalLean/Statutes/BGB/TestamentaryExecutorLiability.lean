import GermanLegalLean.Statutes.BGB.TestamentaryExecutorInventoryAndManagement
import GermanLegalLean.Statutes.BGB.DamageCompensation
import GermanLegalLean.Statutes.BGB.MultipleObligors

namespace GermanLegalLean.BGB.TestamentaryExecutorLiability

open DamageCompensation (DamageRef)
open MultipleObligors (JointDebt)
open PerformanceBreach (Occurrence)
open PerformanceStandards (ResponsibilityFacts)
open TestamentaryExecutorAppointment (OfficeKey)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (LastDisposition OfficeState)
open TestamentaryExecutorInventoryAndManagement (ManagementReview)
open TestamentaryExecutorLitigation (HeirParty)

abbrev heirSource := "bgb.2219.1.1.compensation-for-culpable-breach-to-the-heir"
abbrev legateeSource := "bgb.2219.1.1.compensation-for-culpable-breach-to-the-legatee-in-scope"
abbrev jointSource := "bgb.2219.2.1.culpable-executors-are-jointly-and-severally-liable"

private def fact (refs : List String) (label : String) (e : Evidence) : Guard := .fact label e refs
private def gap (refs : List String) (label : String) : Guard := fact refs label .unknown

private def emit (id subject outcome : String) (refs : List String) (g : Guard) (time : Tick) :
    Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then some time else none⟩

inductive DutyBasis where
  | implement (disposition : LastDisposition)
  | manage (administration : ManagementReview)
  | assessed (identifiedLegalDuty : String) (bindingOnThisExecutorAtTheEvent : Evidence)
  deriving Repr

inductive DutyTime where
  | duringOffice (heldAtOccurrence : Evidence)
  | survivingOffice (endOfOffice : Occurrence) (legallyEffectiveEnd : Evidence)
  | unknown | disputed
  deriving Repr

structure DutyBreach where
  office : AppointmentRef
  id : String
  obligation : String
  conduct : Occurrence
  duration : DutyTime
  basis : DutyBasis
  violatedThisDuty : Evidence := .unknown
  deriving Repr

/-- Der zum Verstoß gehörende historische Amtsstand ist von der heutigen Sachlage getrennt. -/
def DutyBreach.atConduct (b : DutyBreach) (o : OfficeState) : OfficeState :=
  let status := match b.duration with
    | .duringOffice e => e
    | .survivingOffice _ .yes => .no
    | .disputed | .survivingOffice _ .disputed => .disputed
    | _ => .unknown
  {o with atTime := b.conduct.atTime, stillHoldsThisOfficeAtTime := status}

def DutyBreach.scope (b : DutyBreach) (o : OfficeState) (refs : List String) : Guard :=
  let old := b.atConduct o
  .all [o.context.bound refs,
    .check "Amtsstellung, Pflicht und Verletzungsvorgang sind aufeinander bezogen"
      (b.office == o.ref && !b.id.isEmpty && !b.obligation.isEmpty && !b.conduct.name.isEmpty &&
        o.atTime ≤ o.context.asOf),
    b.conduct.observed o.atTime "Der konkrete bewertete Handlungsvorgang ist bis zum Stichtag belegt" refs,
    if b.conduct.atTime == o.atTime &&
        ((old.stillHoldsThisOfficeAtTime == .yes && o.stillHoldsThisOfficeAtTime == .no) ||
          (old.stillHoldsThisOfficeAtTime == .no && o.stillHoldsThisOfficeAtTime == .yes) ||
          o.stillHoldsThisOfficeAtTime == .disputed) then
      fact refs "Die Amtsbefunde am selben Handlungszeitpunkt sind streitig" .disputed
    else .top,
    match b.duration with
    | .duringOffice _ => old.operative refs
    | .survivingOffice finished effective =>
      let ended := Guard.all [
        o.accepted.established o.context o.accepted.person refs,
        o.accepted.accepted.byTime "Die Amtsannahme lag beim behaupteten Amtsende bereits vor" finished.atTime refs,
        .check "Das bezeichnete Amtsende liegt vor der späteren Pflichtverletzung"
          (!finished.name.isEmpty && finished.atTime ≤ b.conduct.atTime),
        finished.observed o.atTime "Bezeichnetes Ende der Amtsführung" refs,
        fact refs "Dieses Ereignis hat das bezeichnete Amt rechtlich beendet" effective]
      if b.office == o.ref && ended.established &&
          (o.stillHoldsThisOfficeAtTime == .yes || o.stillHoldsThisOfficeAtTime == .disputed) then
        .all [ended,fact refs "Belegtes Amtsende und behaupteter Fortbestand derselben Ernennung sind streitig" .disputed]
      else ended
    | .unknown => gap refs "Amtsstand oder rechtlich fortwirkende Pflicht beim konkreten Verstoß ist festzustellen"
    | .disputed => fact refs "Amtsstand beim konkreten Verstoß ist streitig" .disputed]

def DutyBreach.owed (b : DutyBreach) (o : OfficeState) (refs : List String) : Guard := .all [
  b.scope o refs,
  match b.basis with
  | .implement d => .all [.check "Verletzte Pflicht bezeichnet genau die umzusetzende Verfügung" (b.obligation == d.clause),
      d.duty (b.atConduct o)]
  | .manage m => .all [.check "Verletzte Pflicht betrifft genau diese Amtshandlung und den bezeichneten Verwaltungsumfang"
        (m.actualAct == b.conduct.name && m.scope.subject == b.obligation),
      m.properAdministrationOwed (b.atConduct o)]
  | .assessed duty stillBinds => .all [
      .check "Die bereits fachlich zugeordnete Pflicht betrifft genau die behauptete Verletzung" (duty == b.obligation),
      fact refs "Diese Amtsverpflichtung oblag dem Testamentsvollstrecker zur Zeit des konkreten Verstoßes" stillBinds]]

def DutyBreach.violated (b : DutyBreach) (o : OfficeState) (refs : List String) : Guard :=
  let assessment : Evidence := match b.basis with
    | .manage m => match m.conductWasProperInThisScope with
      | .yes => .no
      | .no => .yes
      | .unknown => .unknown
      | .disputed => .disputed
    | _ => .unknown
  let connected := match b.violatedThisDuty,assessment with
    | .yes,.no | .no,.yes | .disputed,_ | _,.disputed => .disputed
    | .unknown,known => known
    | declared,_ => declared
  .all [b.owed o refs,
    fact refs "Diese festgestellte Handlung oder Unterlassung hat die bezeichnete Amtspflicht verletzt" connected]

structure LegacyScope where
  office : AppointmentRef
  will : String
  legacy : String
  recipient : String
  coveredComponent : String
  obligation : String
  preciselyThisLegacyAssignedForImplementation : Evidence := .unknown
  damagePositionWithinThatImplementation : Evidence := .unknown
  deriving Repr

inductive ProtectedParty where
  | heir (estateHeir : HeirParty)
  | legatee (scope : LegacyScope)
  | other (person : String)
  | unknown | disputed
  deriving Repr

def ProtectedParty.sources : ProtectedParty → List String
  | .heir _ => [heirSource]
  | .legatee _ => [legateeSource]
  | _ => [heirSource,legateeSource]

def ProtectedParty.covered (p : ProtectedParty) (b : DutyBreach) (o : OfficeState) (d : DamageRef) : Guard :=
  let refs := p.sources
  match p with
  | .heir h => .all [h.bound o heirSource,
      .check "Der bezeichnete Erbe hat den geltend gemachten Schaden erlitten" (h.person == d.injured)]
  | .legatee l => .all [
      .check "Amt, Vermächtnis, Vermächtnisnehmer, betroffene Pflicht und Schadensposition sind zugeordnet"
        (l.office == o.ref && !l.will.isEmpty && !l.legacy.isEmpty && !l.recipient.isEmpty &&
          l.recipient != o.context.will.testator && l.recipient == d.injured &&
          l.coveredComponent == d.component && l.obligation == b.obligation),
      fact refs "Das konkrete rechtlich wirksame Vermächtnis ist gerade durch dieses Amt zu vollziehen"
        l.preciselyThisLegacyAssignedForImplementation,
      fact refs "Die bezeichnete Schadensposition fällt in den geschützten Umfang dieses Vermächtnisvollzugs"
        l.damagePositionWithinThatImplementation]
  | .other _ => .bottom
  | .unknown => gap refs "Die geschützte Stellung des Anspruchstellers ist noch zuzuordnen"
  | .disputed => fact refs "Die geschützte Stellung des Anspruchstellers ist streitig" .disputed

structure FaultReview where
  office : AppointmentRef
  conduct : String
  findings : ResponsibilityFacts
  auxiliaryFileComplete : Evidence := .unknown
  deriving Repr

private def ruleGuard (id : String) (f : ResponsibilityFacts) (refs : List String) : Guard :=
  match (PerformanceStandards.responsibilityRules f).find? (·.id == id) with
  | some rule => rule.guard
  | none => gap refs "Einschlägige Verschuldensregel ist für den konkreten Befund zugeordnet"

def FaultReview.culpable (f : FaultReview) (b : DutyBreach) (o : OfficeState) (refs : List String) : Guard :=
  let assessed := {f.findings with obligationEstablished := .yes}
  .all [b.owed o refs,
    .check "Verschuldensbefund bezieht sich auf den konkreten Vorgang und diese Person"
      (f.office == o.ref && f.conduct == b.conduct.name && f.findings.debtor == o.accepted.person),
    .any [
      (match assessed.differentStandard with
      | .no => ruleGuard "responsible-under-default-standard" assessed refs
      | .disputed => fact refs "Rechtlich maßgeblicher Verschuldensmaßstab ist streitig" .disputed
      | _ => gap refs "Der gesetzliche Regelmaßstab oder ein wirksamer anderer Maßstab ist zuzuordnen"),
      (match assessed.otherConduct with
      | some conduct => .all [
          .check "Zurechnung betrifft Verhalten einer anderen Person als des Amtsinhabers und des Erblassers"
            (conduct.person != o.accepted.person && conduct.person != o.context.will.testator),
          ruleGuard "attribution-of-fault-of-others" assessed refs]
      | none => fact refs "Anderweitig zurechenbares Verschulden ist für denselben Pflichtverstoß geprüft"
          (match f.auxiliaryFileComplete with | .yes => .no | .disputed => .disputed | _ => .unknown))]]

structure DamagePosition where
  ref : DamageRef
  occurred : Occurrence
  actuallyHarmed : Evidence := .unknown
  deriving Repr

structure Causation where
  office : AppointmentRef
  breach : String
  damage : DamageRef
  thisDamageCausedByThisViolation : Evidence := .unknown
  deriving Repr

structure ClaimReview where
  breach : DutyBreach
  claimant : ProtectedParty
  fault : FaultReview
  loss : DamagePosition
  cause : Causation
  deriving Repr

def ClaimReview.damageInScope (r : ClaimReview) (o : OfficeState) : Guard :=
  let refs := r.claimant.sources
  let d := r.loss.ref
  let event := r.loss.occurred
  .all [
    .check "Schaden ist in einem bestimmten Ausschnitt derselben Person und diesem Amtsinhaber zugeordnet"
      (!d.claim.isEmpty && !d.component.isEmpty && !d.injured.isEmpty && d.injured != d.liable &&
        d.injured != o.context.will.testator && d.liable == o.accepted.person && !event.name.isEmpty &&
        d.occurrence == event.name),
    if event.name == r.breach.conduct.name && event.atTime != r.breach.conduct.atTime &&
        event.established == .yes && r.breach.conduct.established == .yes then
      fact refs "Derselbe konkrete Vorgang ist als Pflichtverletzung und Schadenseintritt zu verschiedenen Zeiten belegt" .disputed
    else .check "Der Schadenseintritt liegt beim oder nach dem Zeitpunkt der Pflichtverletzung"
      (r.breach.conduct.atTime ≤ event.atTime),
    event.observed o.atTime "Der konkrete Schadenseintritt bis zur Bewertung ist belegt" refs,
    fact refs "Der geltend gemachte Nachteil ist tatsächlich entstanden" r.loss.actuallyHarmed,
    r.claimant.covered r.breach o d,
    .check "Kausalitätsbefund gehört genau zu diesem Pflichtverstoß und Schadensausschnitt"
      (r.cause.office == o.ref && r.cause.breach == r.breach.id && r.cause.damage == d),
    fact refs "Der Pflichtverstoß hat diesen Schaden im geprüften Umfang verursacht"
      r.cause.thisDamageCausedByThisViolation]

def ClaimReview.liable (r : ClaimReview) (o : OfficeState) : Guard :=
  let refs := r.claimant.sources
  .all [r.breach.violated o refs,r.fault.culpable r.breach o refs,r.damageInScope o]

def ClaimReview.finding (r : ClaimReview) (o : OfficeState) : Branch String :=
  let d := r.loss.ref
  emit "2219-executor-owes-compensation-for-the-injured-partys-covered-loss"
    s!"{d.claim} · {d.component} · {d.injured} · {d.liable}"
    "Der Testamentsvollstrecker haftet der bezeichneten geschützten Person für diesen verursachten Schaden aus schuldhafter Amtspflichtverletzung."
    r.claimant.sources (r.liable o) r.loss.occurred.atTime

/-- Dieselbe Schadensposition muss für die Gesamtschuld beiden Amtsträgern zurechenbar sein. -/
structure JointReview where
  first : ClaimReview
  second : ClaimReview
  firstOffice : OfficeState
  secondOffice : OfficeState
  deriving Repr

private def sameEstate (a b : OfficeKey) : Bool :=
  a.caseId == b.caseId && a.estate == b.estate && a.testator == b.testator && a.fall == b.fall

def JointReview.coversBoth (j : JointReview) : Guard :=
  let a := j.first.loss
  let b := j.second.loss
  let refs := [jointSource,MultipleObligors.definitionSource]
  .all [
    .check "Zwei verschiedene Amtsinhaber derselben Erbschaft sind zum gleichen Stichtag geprüft"
      (a.ref.liable != b.ref.liable && sameEstate j.firstOffice.context.key j.secondOffice.context.key &&
        j.firstOffice.atTime == j.secondOffice.atTime),
    .check "Dieselbe Person hat denselben Schaden erlitten" (a.ref.injured == b.ref.injured &&
      a.ref.occurrence == b.ref.occurrence && a.ref.claim == b.ref.claim),
    if a.ref.occurrence == b.ref.occurrence && a.occurred.atTime != b.occurred.atTime then
      fact refs "Dasselbe Schadensereignis wird mit unterschiedlichen Zeitmarken angegeben" .disputed
    else .top,
    if a.ref.component == b.ref.component then .top
    else gap refs "Ein gemeinsam geschuldeter Ersatzumfang unterschiedlich bezeichneter Schadenspositionen ist nicht zugeordnet",
    j.first.liable j.firstOffice,j.second.liable j.secondOffice]

def JointReview.debt (j : JointReview) : Option JointDebt :=
  if j.coversBoth.established then
    let d := j.first.loss.ref
    some ⟨d.claim,d.injured,[d.liable,j.second.loss.ref.liable],d.component,j.first.loss.occurred,
      j.firstOffice.atTime,.yes,.unknown,.yes,.yes⟩
  else none

def JointReview.finding (j : JointReview) : Branch String :=
  let d := j.first.loss.ref
  emit "2219-independently-culpable-executors-owe-the-same-loss-as-joint-debtors"
    s!"{d.claim} · {d.component} · {d.liable} und {j.second.loss.ref.liable}"
    "Beide Testamentsvollstrecker haften als Gesamtschuldner für dieselbe Schadensposition. Der Ersatz für diese Position ist insgesamt nur einmal zu leisten."
    [jointSource,MultipleObligors.definitionSource] j.coversBoth j.first.loss.occurred.atTime

theorem JointReview.support_exposes_both_individual_liabilities (j : JointReview)
    (supported : j.finding.supported = true) :
    (j.first.liable j.firstOffice).Holds true ∧ (j.second.liable j.secondOffice).Holds true := by
  have proof := (Branch.supported_iff j.finding).mp supported
  change j.coversBoth.Holds true at proof
  simp only [coversBoth,Guard.all,Guard.Holds,if_true] at proof
  exact proof.2.2.2.2

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def otherOffice : OfficeState :=
  let c := {office.context with clause := "Zweite unabhängige Verwaltungsanordnung"}
  ⟨c,⟨c.key,"Hauke Trede","Ernennung R82",InheritanceAcceptance.Observed.at 465,.yes⟩,
    office.atTime,.yes⟩

private def heir := "Melina Wolke"
private def legatee := "Oda Schade"
private def item := "Druckmaschine M5"
private def component := "Belegte Reparaturkosten für Druckmaschine M5"

private def scenario (o : OfficeState) (claimant : String := heir) (damagePart : String := component) : ClaimReview :=
  let act : Occurrence := ⟨s!"Ungeeignete Lagerung durch {o.accepted.person}",730,.yes⟩
  let a : ManagementReview := ⟨o.ref,.entrusted ⟨o.ref,.asset item,.yes⟩ .yes,.asset item,act.name,.no⟩
  let b : DutyBreach := ⟨o.ref,"Amtspflichtverletzung L51",item,act,.duringOffice .yes,.manage a,.yes⟩
  let d : DamageRef := ⟨"Ersatzposition V19",claimant,o.accepted.person,"Wasserschaden S51",damagePart⟩
  let e : ProtectedParty := if claimant == heir then .heir ⟨o.context.key,claimant,.yes,.unknown⟩
    else .legatee ⟨o.ref,"Testament V31","Vermächtnis M23",claimant,damagePart,item,.yes,.yes⟩
  let f : ResponsibilityFacts := {
    debtor := o.accepted.person
    differentStandard := .no
    personalResponsibilityCapacity := .yes
    intent := .no
    lackedRequiredCare := .yes }
  ⟨b,e,⟨o.ref,act.name,f,.yes⟩,⟨d,⟨d.occurrence,775,.yes⟩,.yes⟩,⟨o.ref,b.id,d,.yes⟩⟩

private def regular := scenario office
private def legacy := scenario office legatee
private def lateOffice := {office with stillHoldsThisOfficeAtTime := .no}

private def contestedOfficeStatus : ClaimReview :=
  let owed := "Rechenschaft für einen abgeschlossenen Tätigkeitsabschnitt"
  let ended : Occurrence := ⟨"Rechtlich vollzogenes Amtsende E11",680,.yes⟩
  { regular with
    breach.obligation := owed
    breach.duration := .survivingOffice ended .yes
    breach.basis := .assessed owed .yes }

private def outsideLegacy : ClaimReview :=
  let scope : LegacyScope := ⟨office.ref,"Testament V31","Vermächtnis M23",legatee,component,item,.yes,.no⟩
  {legacy with claimant := .legatee scope}

private def withoutFault (r : ClaimReview) : ClaimReview := {r with fault.findings.lackedRequiredCare := .no}

private def assisting : ClaimReview :=
  let fault := (withoutFault regular).fault
  let helper : PerformanceStandards.OtherConduct := ⟨"Gehilfe Sibrand",.usedForPerformance,.yes,.yes⟩
  {regular with fault := {fault with findings.otherConduct := some helper}}

private def conflict : ClaimReview := {regular with breach.violatedThisDuty := .no}

private def oneOccurrence (t : Tick) : ClaimReview :=
  let event := regular.breach.conduct
  let damage := {regular.loss.ref with occurrence := event.name}
  {regular with loss := ⟨damage,{event with atTime := t},.yes⟩,cause.damage := damage}

private def joint : JointReview := ⟨regular,scenario otherOffice,office,otherOffice⟩
private def jointUncertainExtent : JointReview := {joint with second := scenario otherOffice heir "Nur Transportkosten"}
private def jointMissingFault : JointReview := {joint with second := withoutFault joint.second}
private def repeatedPerson : JointReview := ⟨regular,regular,office,office⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 18000
set_option maxHeartbeats 40000000

theorem injury_to_an_heir_requires_an_actual_consequential_loss_from_a_binding_breached_duty :
    (regular.liable office).established && (regular.liable lateOffice).established &&
    ({regular with loss.actuallyHarmed := .no}.liable office).established false &&
    ({regular with cause.thisDamageCausedByThisViolation := .no}.liable office).established false &&
    openGuard ({regular with cause.thisDamageCausedByThisViolation := .unknown}.liable office) &&
    ({regular with breach.duration := .duringOffice .no}.liable office).established false &&
    ({regular with loss.occurred.atTime := 700}.liable office).established false &&
    (conflict.liable office).gaps.any (·.evidence == .disputed) &&
    ((oneOccurrence regular.breach.conduct.atTime).liable office).established &&
    openGuard ((oneOccurrence 775).liable office) &&
    ((oneOccurrence 775).liable office).gaps.any (·.evidence == .disputed) := by decide

theorem the_legatees_own_loss_must_lie_within_the_assigned_implementation :
    (legacy.liable office).established && (outsideLegacy.liable office).established false &&
    ({legacy with claimant := .other legatee}.liable office).established false &&
    openGuard ({legacy with claimant := .unknown}.liable office) := by decide

theorem a_surviving_duty_depends_on_a_consistent_history_of_the_same_appointment :
    (contestedOfficeStatus.liable lateOffice).established &&
    (contestedOfficeStatus.liable office).gaps.any (·.evidence == .disputed) &&
    openGuard (contestedOfficeStatus.liable office) &&
    openGuard ({contestedOfficeStatus with breach.duration := .unknown}.liable lateOffice) := by decide

theorem fault_is_neither_inferred_from_damage_nor_blocked_by_an_unrelated_person :
    ((withoutFault regular).liable office).established false && (assisting.liable office).established &&
    openGuard ({regular with fault.findings.personalResponsibilityCapacity := .unknown}.liable office) &&
    ({regular with fault.conduct := "Fremdes Ereignis"}.liable office).established false := by decide

theorem joint_debt_depends_on_the_same_loss_and_separate_responsibility :
    joint.coversBoth.established &&
    (joint.debt.map (fun d => (d.creditor,d.debtors,d.creditorMayReceiveOnlyOnce))) ==
      some (heir,[office.accepted.person,otherOffice.accepted.person],Evidence.yes) &&
    jointMissingFault.coversBoth.established false &&
    repeatedPerson.coversBoth.established false &&
    openGuard jointUncertainExtent.coversBoth && jointUncertainExtent.debt.isNone := by decide

private def row (id description : String) (o : OfficeState) (r : ClaimReview) : PackageCase :=
  ⟨"TEL-" ++ id,description,[r.finding o],some o.atTime,[],
    ["Geprüft wird der Grund der Haftung für eine abgegrenzte Schadensposition. Die Höhe und mögliche weitere Ansprüche sind gesondert zu prüfen."]⟩

private def combined (id description : String) (j : JointReview) : PackageCase :=
  ⟨"TEL-" ++ id,description,[j.first.finding j.firstOffice,j.second.finding j.secondOffice,j.finding],
    some j.firstOffice.atTime,[],["Rechtswirkungen der Zahlung sind über die allgemeinen Gesamtschuldregeln zu prüfen."]⟩

def cases : List PackageCase := [
  row "HEIR" "Die Sorgfaltspflichtverletzung bei der konkret geschuldeten Verwaltung verursacht dem Erben belegte Reparaturkosten."
    lateOffice regular,
  row "NO-DAMAGE" "Die festgestellte Amtspflichtverletzung verursacht keinen tatsächlichen Nachteil in dieser Position."
    office {regular with loss.actuallyHarmed := .no},
  row "OPEN-CAUSE" "Schadensentstehung und Pflichtverstoß sind belegt. Die Kausalität ist ungeklärt."
    office {regular with cause.thisDamageCausedByThisViolation := .unknown},
  row "NO-FAULT" "Die beschriebene Amtspflichtverletzung ist dem Testamentsvollstrecker nicht als Verschulden zuzurechnen."
    office (withoutFault regular),
  row "HELPER" "Der Einsatz des Gehilfen und die gesetzliche Zurechenbarkeit seines Verschuldens sind für dieselbe Pflicht belegt."
    office assisting,
  row "LEGACY" "Der Vermächtnisnehmer hat den Schaden im belegten Umfang des durch dieses Amt zu vollziehenden Vermächtnisses erlitten."
    office legacy,
  row "OUTSIDE-LEGACY" "Die Schadensposition fällt außerhalb des geschützten Vermächtnisvollzugs."
    office outsideLegacy,
  row "DISPUTED-BREACH" "Für denselben Verwaltungsvorgang widersprechen sich die Befunde zum erforderlichen Verhalten."
    office conflict,
  row "IMMEDIATE-LOSS" "Pflichtverletzung und unmittelbarer Schaden treten im selben belegten Vorgang ein."
    office (oneOccurrence regular.breach.conduct.atTime),
  row "DISPUTED-EVENT-TIME" "Derselbe konkrete Vorgang wird als Pflichtverletzung und als Schadenseintritt mit zwei unterschiedlichen Zeitmarken belegt."
    office (oneOccurrence 775),
  row "SURVIVING-DUTY" "Eine belegte fortwirkende Amtspflicht wurde nach der rechtlich festgestellten Beendigung des Amts verletzt."
    lateOffice contestedOfficeStatus,
  row "DISPUTED-OFFICE-END" "Für dieselbe Ernennung ist vor der Pflichtverletzung ein wirksames Amtsende angegeben. Am Stichtag ist gleichzeitig fortdauernde Amtsführung bestätigt."
    office contestedOfficeStatus,
  combined "JOINT" "Zwei einzeln verantwortliche Testamentsvollstrecker haben denselben ersatzfähigen Schaden verursacht." joint,
  combined "ONE-FAULT" "Nur bei einem der beiden Testamentsvollstrecker ist das erforderliche Verschulden festgestellt."
    jointMissingFault,
  combined "OPEN-EXTENT" "Die Positionen bezeichnen unterschiedliche Schadensausschnitte. Ob ein gemeinsamer Ersatzumfang besteht, bleibt offen."
    jointUncertainExtent]

end Examples

def package : Package :=
  ⟨"testamentary-executor-liability","Haftung des Testamentsvollstreckers nach § 2219 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorLiability
