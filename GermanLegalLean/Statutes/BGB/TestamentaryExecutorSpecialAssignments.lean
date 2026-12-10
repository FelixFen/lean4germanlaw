import GermanLegalLean.Statutes.BGB.SuccessiveInheritanceAssets
import GermanLegalLean.Statutes.BGB.TestamentaryChargeExecution
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorLitigation

namespace GermanLegalLean.BGB.TestamentaryExecutorSpecialAssignments

open InheritanceAcceptance (Observed)
open SuccessiveInheritance (Link)
open SuccessiveInheritanceAssets (Estate)
open TestamentaryChargeExecution (Duty)
open TestamentaryExecutorAppointment (DirectAppointment)
open TestamentaryExecutorAssumption (AppointmentRef)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryLegacyAllocation (Scope ScopeKey)

abbrev successorSource := "bgb.2222.1.appointment-for-successive-heirs-rights-and-duties"
abbrev burdenSource := "bgb.2223.1.appointment-to-supervise-a-legatees-burden"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome source : String) (g : Guard) (when : Option Tick) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then when else none⟩

structure SpecialAppointment where
  designation : DirectAppointment
  office : AppointmentRef
  testatorAssignedThisPurpose : Evidence := .unknown
  deriving Repr

def SpecialAppointment.conferred (a : SpecialAppointment) (o : OfficeState) (source : String) : Guard :=
  let designation := a.designation.context.will.executed
  let recorded := o.context.will.executed
  .all [o.context.bound [source],a.designation.appoints,
    .check "Die Ernennung bezeichnet gerade diesen Vollstrecker und das konkret bezogene Amt"
      (a.designation.context.key == o.context.key && a.office == o.ref && !a.office.id.isEmpty &&
        a.designation.nominees.contains o.accepted.person && o.atTime ≤ o.context.asOf),
    designation.byTime "Das ernennende Testament ist am konkreten Bewertungsstichtag bereits errichtet" o.atTime [source],
    (match designation.time,recorded.time with
     | some issued,some recordedAt =>
       if designation.occurred == .yes && recorded.occurred == .yes && issued != recordedAt then
         fact source "Die Errichtung desselben Testaments ist mit verschiedenen Zeitpunkten belegt" .disputed
       else .top
     | _,_ => gap source "Die Zeitbelege zur Errichtung der bezeichneten Ernennungsurkunde sind miteinander abgeglichen"),
    fact source "Der Erblasser hat mit dieser Ernennung genau den besonderen Zweck im bezeichneten Umfang bestimmt"
      a.testatorAssignedThisPurpose]

structure SuccessiveMission where
  appointment : SpecialAppointment
  inheritance : Estate
  succeedingPerson : String
  deriving Repr

def SuccessiveMission.appointed (m : SuccessiveMission) (o : OfficeState) : Guard :=
  let s := m.inheritance
  let c := o.context
  .all [m.appointment.conferred o successorSource,
    .check "Nachlass, Erbfall und Nacherbenstellung sind genau der Ernennung zugeordnet"
      (s.matter.gift.estate == c.estate && s.matter.gift.will.review.caseId == c.will.review.caseId &&
        s.matter.gift.will.testator == c.will.testator && s.matter.gift.deathAt == c.fall &&
        m.succeedingPerson == s.position.nominee && !m.succeedingPerson.isEmpty && o.atTime ≤ s.position.asOf),
    s.position.identified [successorSource]]

/-- Eine bekannte Tatsachenmarke trägt den rechtlichen Eintritt nur bei einem wirksamen Nacherbfall. -/
def SuccessiveMission.beforeEffectiveEntry (m : SuccessiveMission) (t : Tick) : Guard :=
  let s := m.inheritance
  let record := s.continuation.fall
  let source := successorSource
  let operative := s.operativeFall [source]
  match s.fall with
  | some trigger =>
    if t < trigger || operative.established then record.beforeEntry t [source]
    else if operative.gaps.any (·.evidence == .disputed) then
      fact source "Ob der abgeklärte tatsächliche Auslöser rechtlich den Nacherbfall bewirkt, ist streitig" .disputed
    else if s.fallLegallyOperative == .no then
      record.pendingAt t true [source]
    else gap source "Der rechtliche Eintritt des Nacherbfalls nach dem belegten tatsächlichen Ereignis ist ungeklärt"
  | none => record.beforeEntry t [source]

inductive SuccessiveFunction where
  | exerciseRight | fulfillDuty | other | unknown | disputed
  deriving BEq, Repr

structure SuccessiveTask where
  office : AppointmentRef
  succession : Link
  beneficiary : String
  task : String
  direction : SuccessiveFunction
  assignedRightOrDuty : Evidence := .unknown
  deriving Repr

def SuccessiveTask.within (t : SuccessiveTask) (m : SuccessiveMission) (o : OfficeState)
    (function : SuccessiveFunction) : Guard :=
  let s := m.inheritance
  let source := successorSource
  .all [m.appointed o,o.operative [source],s.position.firstIs s.holder [source],
    s.continuation.preservedAt o.atTime,m.beforeEffectiveEntry o.atTime,
    .check "Aufgabe betrifft genau diese Ernennung, die bestimmte Nacherbenstellung und ihre Person"
      (t.office == o.ref && t.succession == s.matter.link && t.beneficiary == m.succeedingPerson && !t.task.isEmpty),
    (match t.direction with
     | .unknown => gap source "Recht oder Pflicht des Nacherben ist konkret eingeordnet"
     | .disputed => fact source "Rechtsnatur der geprüften Aufgabe ist streitig" .disputed
     | known => .check "Geprüfte Rechtsfolge entspricht dem bezeichneten Recht oder der Pflicht"
         (known == function && (function == .exerciseRight || function == .fulfillDuty))),
    fact source "Gerade dieses Recht oder diese Pflicht steht der Nacherbenstellung zu und fällt in die testamentarische Zuweisung"
      t.assignedRightOrDuty]

def SuccessiveMission.findings (m : SuccessiveMission) (o : OfficeState) (t : SuccessiveTask) :
    List (Branch String) := [
  emit "2222-testator-appointed-an-executor-for-the-identified-successive-heirs-position" m.succeedingPerson
    "Die testamentarische Ernennung erfasst die bezeichnete besondere Aufgabe für den Nacherben."
    successorSource (m.appointed o) m.appointment.designation.context.will.executed.time,
  emit "2222-executor-may-exercise-the-assigned-right-of-this-successive-heir-before-entry" t.task
    "Vor dem Nacherbfall kann der Testamentsvollstrecker dieses zugeordnete Recht des Nacherben ausüben."
    successorSource (t.within m o .exerciseRight) (some o.atTime),
  emit "2222-executor-is-to-perform-the-assigned-duty-of-this-successive-heir-before-entry" t.task
    "Vor dem Nacherbfall obliegt dem Testamentsvollstrecker die Erfüllung dieser zugeordneten Nacherbenpflicht."
    successorSource (t.within m o .fulfillDuty) (some o.atTime)]

inductive LegateesBurden where
  | testamentaryCharge (duty : Duty) (role : TestamentaryLegacyAllocation.Burden.RoleAt)
  | subLegacy (burden : TestamentaryLegacyAllocation.Burden.Facts)
  deriving Repr

def LegateesBurden.scope : LegateesBurden → Scope
  | .testamentaryCharge d _ => d.scope
  | .subLegacy b => b.legacy.scope

def LegateesBurden.bearer : LegateesBurden → String
  | .testamentaryCharge d _ => d.bearer
  | .subLegacy b => b.holder

def LegateesBurden.verified (b : LegateesBurden) (o : OfficeState) : Guard :=
  let s := b.scope
  let key := s.key
  let c := o.context
  let refs := [burdenSource]
  .all [
    .check "Beschwer betrifft denselben Erblasser, Erbfall und Nachlass und denselben Bewertungszeitpunkt"
      (key.caseId == c.will.review.caseId && key.estate == c.estate && key.testator == c.will.testator &&
        key.fall == c.fall && s.asOf == o.atTime && !b.bearer.isEmpty && b.bearer != c.will.testator),
    match b with
    | .testamentaryCharge d role => .all [d.guard refs,role.isRole s b.bearer o.atTime .legatee refs]
    | .subLegacy f => .all [f.express,f.role .legatee refs]]

structure LegateeMission where
  appointment : SpecialAppointment
  provision : LegateesBurden
  deriving Repr

def LegateeMission.appointed (m : LegateeMission) (o : OfficeState) : Guard :=
  .all [m.appointment.conferred o burdenSource,m.provision.verified o]

structure SupervisoryTask where
  office : AppointmentRef
  burdenedPerson : String
  burden : ScopeKey
  action : String
  implementsTheSpecificallyAssignedBurden : Evidence := .unknown
  deriving Repr

def SupervisoryTask.within (s : SupervisoryTask) (m : LegateeMission) (o : OfficeState) : Guard := .all [
  m.appointed o,o.operative [burdenSource],
  .check "Die Tätigkeit betrifft denselben beschwerten Vermächtnisnehmer und genau diese Auflage oder dieses Untervermächtnis"
    (s.office == o.ref && s.burden == m.provision.scope.key && s.burdenedPerson == m.provision.bearer &&
      !s.action.isEmpty),
  fact burdenSource "Die geprüfte Aufgabe dient gerade der Sicherstellung der in diesem Amtsumfang zugewiesenen Beschwer"
    s.implementsTheSpecificallyAssignedBurden]

def LegateeMission.findings (m : LegateeMission) (o : OfficeState) (t : SupervisoryTask) :
    List (Branch String) := [
  emit "2223-testator-appointed-an-executor-to-supervise-the-legatees-identified-burden" m.provision.scope.subject
    "Die Ernennung erfasst die Durchsetzung der genau bezeichneten Beschwer des Vermächtnisnehmers."
    burdenSource (m.appointed o) m.appointment.designation.context.will.executed.time,
  emit "2223-specific-action-is-within-the-legatees-burden-supervision" t.action
    "Die bezeichnete Aufgabe fällt in den besonderen Amtsauftrag zur Ausführung der Beschwer dieses Vermächtnisnehmers."
    burdenSource (t.within m o) (some o.atTime)]

namespace Examples

open TestamentaryExecutorLitigation.Examples (office)

private def appointment : SpecialAppointment := ⟨⟨office.context,[office.accepted.person],.yes⟩,office.ref,.yes⟩

private def inheritance (entered : Option Tick := some 840) (completePending : Bool := false) : Estate :=
  let c := office.context
  let w := {c.will with id := "Nacherbentestament V29"}
  let m : SuccessiveInheritance.Matter := ⟨⟨w,"Nacherbenanordnung L42",c.estate,c.fall,.yes,.yes,.unknown,.no⟩,
    "Erbteil E72",.yes⟩
  let successor : SuccessiveInheritance.Candidate := ⟨m.link,"Irene Wolke",some c.fall,.natural .yes,.yes,none,.unclear⟩
  let trigger := "Eintritt der testamentarischen Bedingung"
  let affected := "Bedingung für Irene Wolkes Nacherbfolge"
  let fromBeginning : String := "Juri Wolke"
  let arrangement : SuccessiveInheritance.Arrangement := ⟨m,.named fromBeginning m.position .yes,.named successor,
    .specified trigger affected .yes,.other,⟨.yes,.no,.no,.no⟩⟩
  let facts : SuccessiveInheritance.TimingFacts := {
    legal := { arrangement := arrangement, trigger := entered.map fun t => ⟨m.link,trigger,affected,Observed.at t,.yes⟩ }
    initial := some ⟨m.link,fromBeginning,Observed.at c.fall,.yes⟩ }
  let p : SuccessiveInheritanceContinuation.Position := ⟨facts,.specified,successor.name⟩
  let pending := if completePending then some ⟨m.link,p.nominee,p.asOf,true,.yes⟩ else none
  ⟨⟨⟨p,pending⟩,⟨m.link,c.fall,some 1500,.yes⟩,.openRecord,.ruledOut .yes⟩,fromBeginning,.yes⟩

private def mission : SuccessiveMission := ⟨appointment,inheritance,"Irene Wolke"⟩
private def inventory : SuccessiveTask := ⟨office.ref,mission.inheritance.matter.link,mission.succeedingPerson,
  "Verlangen des Nachlassverzeichnisses beim Vorerben",.exerciseRight,.yes⟩
private def duty : SuccessiveTask := {
  inventory with
  task := "Belegte Pflicht aus der konkret zugeordneten Nacherbenposition"
  direction := .fulfillDuty }

private def bearer := "Nelli Haude"
private def encumbrance : Scope :=
  let c := office.context
  let w := {c.will with id := "Vermächtnistestament V30", review.asOf := office.atTime}
  ⟨⟨w,"Last L11 aus dem Vermächtnis H62",c.estate,c.fall,.yes,.yes,.unknown,.no⟩,
    "Mit Beschwer belegte Vermächtnisposition H62","Umfang laut Auflage A39",.yes⟩

private def burdenedAs (role : TestamentaryLegacyAllocation.Burden.Role := .legatee) :
    TestamentaryLegacyAllocation.Burden.RoleAt := ⟨encumbrance.key,bearer,role,office.atTime,.yes⟩

private def charge : Duty := ⟨⟨encumbrance,.yes⟩,bearer,bearer,.yes⟩
private def legatee : LegateeMission := ⟨appointment,.testamentaryCharge charge (burdenedAs)⟩
private def subLegacy : LegateeMission := ⟨appointment,.subLegacy
  ⟨⟨encumbrance,.yes⟩,bearer,burdenedAs,.appoints ⟨encumbrance.key,"Anordnung L11",.yes⟩ bearer⟩⟩
private def surveillance : SupervisoryTask := ⟨office.ref,bearer,encumbrance.key,
  "Vollziehung der Pflegeauflage beim beschwerten Vermächtnisnehmer sichern",.yes⟩

set_option maxRecDepth 19000
set_option maxHeartbeats 48000000

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem the_specific_appointment_remains_historical_when_the_successive_heir_enters :
    let conflicting := {mission with appointment.designation.context.will.executed := Observed.at 91}
    let noDate := {office 800 with context.will.executed.time := none}
    (mission.appointed (office 800)).established && (inventory.within mission (office 800) .exerciseRight).established &&
    (mission.appointed (office 850)).established && (inventory.within mission (office 850) .exerciseRight).established false &&
    openGuard (inventory.within mission (office 840) .exerciseRight) &&
    (mission.appointed (office 85)).established false &&
    (conflicting.appointed (office 800)).gaps.any (·.evidence == .disputed) &&
    openGuard (mission.appointed noDate) && !(mission.appointed noDate).gaps.any (·.evidence == .disputed) &&
    (inventory.within mission {office 800 with stillHoldsThisOfficeAtTime := .no} .exerciseRight).established false := by decide

theorem the_scope_of_successors_rights_and_duties_stays_specific_and_pending_need_not_be_guessed :
    (duty.within mission (office 800) .fulfillDuty).established &&
    (inventory.within mission (office 800) .fulfillDuty).established false &&
    ({inventory with beneficiary := "Vorerbe Juri Wolke"}.within mission (office 800) .exerciseRight).established false &&
    ({inventory with assignedRightOrDuty := .no}.within mission (office 800) .exerciseRight).established false &&
    openGuard (inventory.within {mission with inheritance := inheritance none} (office 800) .exerciseRight) &&
    (inventory.within {mission with inheritance := inheritance none true} (office 800) .exerciseRight).established := by decide

theorem a_raw_trigger_needs_legal_effect_before_ending_the_specific_successive_inheritance_task :
    let invalid := {mission with inheritance.fallLegallyOperative := .no}
    let complete := {mission with inheritance := {inheritance (some 840) true with fallLegallyOperative := .no}}
    (inventory.within invalid (office 800) .exerciseRight).established &&
    openGuard (inventory.within invalid (office 850) .exerciseRight) &&
    (inventory.within complete (office 850) .exerciseRight).established := by decide

theorem the_legatees_charge_or_sublegacy_and_the_assigned_task_are_needed :
    (surveillance.within legatee office).established && (surveillance.within subLegacy office).established &&
    (surveillance.within {legatee with provision := .testamentaryCharge charge (burdenedAs .heir)} office).established false &&
    ({surveillance with burdenedPerson := "Beliebiger anderer Vermächtnisnehmer"}.within legatee office).established false &&
    openGuard ({surveillance with implementsTheSpecificallyAssignedBurden := .unknown}.within legatee office) := by decide

private def row (id description : String) (o : OfficeState) (findings : List (Branch String)) : PackageCase :=
  ⟨"TES-" ++ id,description,findings,some o.atTime,[],
    ["Die konkrete Zuweisung und die Rechtsposition des Nacherben oder Vermächtnisnehmers werden im Einzelfall belegt."]⟩

def cases : List PackageCase := [
  row "RIGHT-BEFORE" "Vor dem festgestellten Nacherbfall verlangt der für die Nacherbenstellung ernannte Testamentsvollstrecker das bezeichnete Verzeichnis."
    (office 800) (mission.findings (office 800) inventory),
  row "DUTY-BEFORE" "Die gesondert belegte Pflicht gehört zu dieser Nacherbenstellung und dieser Ernennung."
    (office 800) (mission.findings (office 800) duty),
  row "BEFORE-APPOINTMENT" "Der Stichtag liegt vor der Errichtung des ernennenden Testaments."
    (office 85) (mission.findings (office 85) inventory),
  row "CONTESTED-APPOINTMENT-DATE" "Zwei unterschiedliche Errichtungszeitpunkte derselben testamentarischen Urkunde sind belegt."
    (office 800) ({mission with appointment.designation.context.will.executed := Observed.at 91}.findings (office 800) inventory),
  row "AFTER" "Der Nacherbfall ist vor dem geprüften Verlangen eingetreten."
    (office 850) (mission.findings (office 850) inventory),
  row "SAME-TIME" "Verlangen und Nacherbfall fallen auf dieselbe Zeitmarke. Ihre Reihenfolge ist ungeklärt."
    (office 840) (mission.findings (office 840) inventory),
  row "PENDING-UNKNOWN" "Die Ereignisakte gibt keine Auskunft, ob die bezeichnete Nacherbfolge bereits eingetreten ist."
    (office 800) ({mission with inheritance := inheritance none}.findings (office 800) inventory),
  row "RAW-TRIGGER" "Ein belegtes Ereignis hat den Nacherbfall ausdrücklich nicht herbeigeführt. Ob die Ereignisakte für den aktuellen Stand vollständig ist, bleibt offen."
    (office 850) ({mission with inheritance.fallLegallyOperative := .no}.findings (office 850) inventory),
  row "CHARGE" "Die testamentarisch auferlegte Beschwer dieses Vermächtnisnehmers ist dem besonderen Amt zur Vollziehung zugewiesen."
    office (legatee.findings office surveillance),
  row "SUB-LEGACY" "Der Vermächtnisnehmer ist ausdrücklich mit dem Untervermächtnis beschwert."
    office (subLegacy.findings office {surveillance with action := "Ausführung des konkreten Untervermächtnisses sichern"}),
  row "HEIR-BURDEN" "Der Beschwerte ist im Prüfzeitpunkt nur als Erbe belegt."
    office ({legatee with provision := .testamentaryCharge charge (burdenedAs .heir)}.findings office surveillance),
  row "UNLINKED-TASK" "Die Tätigkeit ist zugewiesen, betrifft aber die Beschwer einer anderen Person."
    office (legatee.findings office {surveillance with burdenedPerson := "Andere Person"})]

end Examples

def package : Package :=
  ⟨"testamentary-executor-special-assignments","Besondere Amtsaufgaben nach §§ 2222–2223 BGB",Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryExecutorSpecialAssignments
