import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ResidentialLeaseSuccession

open AvoidanceGrounds (Moment Observation)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseNoticeEvidence (Access)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow)
open Deadlines (Date)

abbrev partnerSource := "bgb.563.1.1.spouse-or-registered-partner-in-shared-household-enters"
abbrev childSource := "bgb.563.2.1.child-in-household-enters-if-no-partner-enters"
abbrev relativeSource := "bgb.563.2.2.other-family-member-enters-if-no-partner-enters"
abbrev householdSource := "bgb.563.2.3.permanent-household-member-enters-if-no-partner-enters"
abbrev refusalSource := "bgb.563.3.1.timely-declination-annuls-entry"
abbrev protectionPeriodSource := "bgb.563.3.2.capacity-protection-under-section-210"
abbrev individualSource := "bgb.563.3.3.each-entrant-may-decline-for-themself"
abbrev evictionSource := "bgb.563.4.1.landlord-termination-for-serious-cause-after-final-entry"
abbrev clauseSource := "bgb.563.5.1.adverse-departure-ineffective"
abbrev jointSource := "bgb.563a.1.1.lease-continues-with-surviving-joint-tenants"
abbrev jointExitSource := "bgb.563a.2.1.surviving-tenants-may-terminate-within-one-month"
abbrev jointClauseSource := "bgb.563a.3.1.adverse-departure-ineffective"
abbrev heirSource := "bgb.564.1.lease-continues-with-heir-when-no-other-continuation"
abbrev heirExitSource := "bgb.564.2.heir-and-landlord-may-terminate-after-dual-knowledge"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
def gap (source label : String) : Guard := fact source label .unknown

def issue (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,guard,if guard.established then time else none⟩

def order (earlier later : Observation) (source label : String) : Guard :=
  match earlier,later with
  | .occurred before,.occurred after => .check label (before.noLaterThan after)
  | .disputed,_ | _,.disputed => fact source label .disputed
  | _,_ => gap source label

def absentWhenComplete (source label : String) (e : Evidence) : Guard :=
  fact source label (absentEvidence e)

structure DeathReview where
  lease : LeaseContext
  evaluated : Moment
  id : String
  death : Observation
  legallyDeathOfThisTenant : Evidence := .unknown
  leaseStillExistedBeforeDeath : Evidence := .unknown
  successionRulesApplyInThisCase : Evidence := .unknown
  deriving Repr

def DeathReview.residentialScope (r : DeathReview) (source : String) : Guard := .all [
  r.lease.residential source,
  (match r.evaluated.tick? with
   | some time => r.lease.contract time source
   | none => gap source "Bewertungszeit ist dem Wohnraummietvertrag zugeordnet"),
  fact source "Für das bezeichnete Wohnraummietverhältnis gelten die gesetzlichen Eintritts- und Fortsetzungsregeln"
    r.successionRulesApplyInThisCase]

def DeathReview.scope (r : DeathReview) (source : String) : Guard := .all [
  .check "Der Tod und das konkrete Mietverhältnis sind bezeichnet" !r.id.isEmpty,
  r.residentialScope source,
  r.death.seen r.evaluated "Der Tod des Mieters ist eingetreten" [source],
  (match r.death.when?.bind Moment.tick? with
   | some deathTime => .all [r.lease.contract deathTime source,
      match r.lease.period.endsBefore with
      | some ended =>
        if ended == deathTime then gap source "Rechtliche Reihenfolge von Todesfall und Vertragsende bei gleicher Zeitmarke"
        else .check "Der Vertrag war beim Tod noch nicht beendet" (deathTime < ended)
      | none => .top]
   | none => gap source "Todeszeit ist dem Mietvertrag zugeordnet"),
  fact source "Der festgestellte Tod betrifft genau den bezeichneten Mieter" r.legallyDeathOfThisTenant,
  fact source "Das Mietverhältnis bestand unmittelbar vor diesem Tod" r.leaseStillExistedBeforeDeath]

structure PersonalKnowledge where
  lease : LeaseRef
  deathId : String
  informedPerson : String
  firstLearned : Observation
  legallyRelevantForThisPurpose : Evidence := .unknown
  deriving Repr

def PersonalKnowledge.bound (k : PersonalKnowledge) (r : DeathReview) (person source : String)
    (underlyingEvent : Observation) : Guard :=
  if k.lease != r.lease.key || k.deathId != r.id || k.informedPerson != person || person.isEmpty then
    gap source "Kenntnisbeleg der bezeichneten Partei aus genau diesem Todesfall und Mietvertrag"
  else .all [k.firstLearned.seen r.evaluated "Persönlich zugeordnete erste Kenntnis ist belegt" [source],
    order underlyingEvent k.firstLearned source "Kenntnis liegt seit dem Eintritt des maßgeblichen Ereignisses vor",
    fact source "Das belegte Wissen ist für diese Person und Rechtsfolge rechtlich maßgeblich" k.legallyRelevantForThisPurpose]

def monthAfter (start : Moment) (calendar : CalendarPolicy) : Option DeadlineWindow := do
  let endDay ← (Deadlines.periodEnd start.day .event (.months 1)).toOption
  return ⟨endDay,calendar⟩

def checkMonth (source : String) (start : Observation) (calendar : CalendarPolicy) (check : DeadlineWindow → Guard) : Guard :=
  match start.when?.bind (fun day => monthAfter day calendar) with
  | some window => check window
  | none => gap source "Kalendarischer Beginn ist für die Monatsfrist belegt"

structure DeliveredDeclaration where
  lease : LeaseRef
  deathId : String
  id : String
  sender : String
  recipient : String
  given : Observation
  received : Observation
  proof : Option Access := none
  deriving Repr

def DeliveredDeclaration.access (a : DeliveredDeclaration) (r : DeathReview) (sender recipient source : String) : Guard :=
  if a.lease != r.lease.key || a.deathId != r.id || a.id.isEmpty || sender.isEmpty || recipient.isEmpty ||
      sender == recipient || a.sender != sender || a.recipient != recipient then
    gap source "Erklärung und Empfänger sind genau diesem Mietverhältnis und Todesfall zugeordnet"
  else .all [a.given.seen r.evaluated "Abgabe der konkret bezeichneten Erklärung" [source],
    a.received.seen r.evaluated "Rechtlich maßgeblicher Zugang der bezeichneten Erklärung" [source],
    order r.death a.given source "Die beurteilte Erklärung erfolgt nach dem Eintritt des Todes",
    order a.given a.received source "Der Zugang liegt seit Abgabe der Erklärung vor",
    match r.evaluated.tick?,a.received.when? with
    | some horizon,some claimed =>
      let (proof,confirmed) := Access.recorded a.proof a.id recipient horizon source
      .all [proof,
        if confirmed.isSome && confirmed == claimed.tick? then .top
        else if confirmed.isSome then fact source "Für denselben Zugang liegen widersprechende Zeitmarken vor" .disputed
        else gap source "Dem Empfänger rechtlich zugeordneter Zugang ist gesondert belegt"]
    | _,_ => gap source "Zugang und Bewertungszeit sind zeitlich zugeordnet"]

inductive HouseholdKind where
  | spouse | registeredPartner | child | otherRelative | permanentlySharedHousehold
  | other | unknown | disputed
  deriving BEq, Repr

def HouseholdKind.source : HouseholdKind → String
  | .spouse | .registeredPartner => partnerSource
  | .child => childSource
  | .otherRelative => relativeSource
  | .permanentlySharedHousehold => householdSource
  | _ => partnerSource

def HouseholdKind.partner (kind : HouseholdKind) : Bool := kind == .spouse || kind == .registeredPartner

inductive RepresentationProtection where
  | notApplicable (protectiveConditionsExcluded : Evidence)
  | stillProtected (incapableOrRestrictedWithoutRepresentative : Evidence)
  | remedied (byRestoredCapacityOrRepresentation : Observation) (section210ProtectionApplied : Evidence)
  | unknown | disputed
  deriving Repr

def RepresentationProtection.extension (p : RepresentationProtection) (r : DeathReview)
    (calendar : CalendarPolicy) (evaluate : DeadlineWindow → Guard) : Guard :=
  match p with
  | .remedied lifted verified => .all [
    fact protectionPeriodSource "§ 210 ist auf diese Person und Frist entsprechend anwendbar" verified,
    lifted.seen r.evaluated "Unbeschränkte Geschäftsfähigkeit ist eingetreten oder der Vertretungsmangel wurde behoben"
      [protectionPeriodSource],
    checkMonth protectionPeriodSource lifted calendar evaluate]
  | .stillProtected _ | .notApplicable _ => .bottom
  | .unknown => gap protectionPeriodSource "Ablaufhemmung und ein mögliches Ende des Vertretungsmangels"
  | .disputed => fact protectionPeriodSource "Anwendbarkeit der Ablaufhemmung ist streitig" .disputed

def RepresentationProtection.expired (p : RepresentationProtection) (r : DeathReview) (calendar : CalendarPolicy) : Guard :=
  match p with
  | .notApplicable excluded => fact protectionPeriodSource "Der Ablauf wird nicht durch entsprechendes § 210-Recht gehemmt" excluded
  | .stillProtected .yes => fact protectionPeriodSource "Die geschützte Person ist noch ohne die erforderliche gesetzliche Vertretung" .no
  | .remedied .. => p.extension r calendar (fun w => w.elapsed r.evaluated protectionPeriodSource)
  | .disputed | .stillProtected .disputed => fact protectionPeriodSource "Fortdauer der Ablaufhemmung ist streitig" .disputed
  | _ => gap protectionPeriodSource "Ablaufhemmung auf Grund fehlender Vertretung ist geklärt"

structure Refusal where
  person : String
  declaration : DeliveredDeclaration
  makerEntitledToActForPerson : Evidence := .unknown
  legallyDeclinesForThisPersonAlone : Evidence := .unknown
  deriving Repr

structure RefusalReview where
  knowledge : PersonalKnowledge
  calendar : CalendarPolicy := .unknown
  protectiveStatus : RepresentationProtection := .unknown
  assertion : Option Refusal := none
  allRefusalsForPersonReviewed : Evidence := .unknown
  deriving Repr

def RefusalReview.inTime (f : RefusalReview) (a : Refusal) (r : DeathReview) : Guard := .all [
  f.knowledge.bound r a.person refusalSource r.death,
  order f.knowledge.firstLearned a.declaration.received refusalSource "Erklärung geht seit rechtlich maßgeblicher Kenntnis vom Tod zu",
  match a.declaration.received.when? with
  | some receipt =>
    let within := fun (w : DeadlineWindow) => w.timely receipt refusalSource
    .any [checkMonth refusalSource f.knowledge.firstLearned f.calendar within,
      f.protectiveStatus.extension r f.calendar within]
  | none => gap refusalSource "Kalendarischer Zugang der konkreten Eintrittsablehnung"]

def RefusalReview.operates (f : RefusalReview) (person : String) (r : DeathReview) : Guard :=
  let confirmed := match f.assertion with
    | some a =>
      if a.person != person then gap individualSource "Jede Ablehnung wird allein für die konkret bezeichnete Person geprüft"
      else .all [a.declaration.access r a.declaration.sender r.lease.key.landlord refusalSource,
        fact refusalSource "Erklärender handelt wirksam als betroffene Person oder in ihrem Namen" a.makerEntitledToActForPerson,
        fact individualSource "Die Erklärung lehnt die Fortsetzung wirksam für genau diese Person ab" a.legallyDeclinesForThisPersonAlone,
        f.inTime a r]
    | none => .bottom
  .any [confirmed,absentWhenComplete refusalSource "Eine weitere wirksame Ablehnung dieser Person bleibt möglich"
    f.allRefusalsForPersonReviewed]

def RefusalReview.closed (f : RefusalReview) (person : String) (r : DeathReview) : Guard := .all [
  f.knowledge.bound r person refusalSource r.death,
  checkMonth refusalSource f.knowledge.firstLearned f.calendar (fun w => w.elapsed r.evaluated refusalSource),
  f.protectiveStatus.expired r f.calendar,.deny (f.operates person r)]

structure Candidate where
  lease : LeaseRef
  deathId : String
  person : String
  kind : HouseholdKind
  relationshipAtDeathLegallyEstablished : Evidence := .unknown
  belongsToDeceasedsHouseholdAtDeath : Evidence := .unknown
  householdEstablishedOnPermanentBasis : Evidence := .unknown
  refusal : RefusalReview
  finallyBoundByOtherLegalGround : Evidence := .unknown
  deriving Repr

def Candidate.qualified (c : Candidate) (r : DeathReview) : Guard :=
  let source := c.kind.source
  if c.lease != r.lease.key || c.deathId != r.id || c.person.isEmpty || c.person == r.lease.key.tenant then
    gap source "Person, Todesfall und gemeinsamer Haushalt sind demselben Mietverhältnis zugeordnet"
  else .all [r.scope source,
    (match c.kind with
     | .spouse | .registeredPartner | .child | .otherRelative =>
       fact source "Die gesetzlich erfasste Beziehung zur verstorbenen Person besteht beim Tod" c.relationshipAtDeathLegallyEstablished
     | .permanentlySharedHousehold => fact source "Der gemeinsame Haushalt war beim Tod auf Dauer angelegt"
         c.householdEstablishedOnPermanentBasis
     | .other => .bottom
     | .unknown => gap source "Einordnung in den gesetzlichen Kreis eintrittsberechtigter Personen"
     | .disputed => fact source "Gesetzliche Einordnung der konkret bezeichneten Person ist streitig" .disputed),
    fact source "Die konkret bezeichnete Person führt beim Tod einen gemeinsamen Haushalt mit dem Mieter"
      c.belongsToDeceasedsHouseholdAtDeath]

def Candidate.retains (c : Candidate) (r : DeathReview) : Guard :=
  .all [c.qualified r,.deny (c.refusal.operates c.person r)]

structure JointTenant where
  lease : LeaseRef
  deathId : String
  person : String
  jointlyRentedWithDeceasedAtDeath : Evidence := .unknown
  belongsToClassInSection563 : Evidence := .unknown
  survivedThisDeath : Evidence := .unknown
  deriving Repr

def JointTenant.continues (j : JointTenant) (r : DeathReview) : Guard :=
  if j.lease != r.lease.key || j.deathId != r.id || j.person.isEmpty || j.person == r.lease.key.tenant then
    gap jointSource "Überlebender Mitmieter gehört zu demselben Mietvertrag und Todesfall"
  else .all [r.scope jointSource,
    fact jointSource "Diese Person war beim Tod gemeinsam mit dem Verstorbenen Mieter" j.jointlyRentedWithDeceasedAtDeath,
    fact jointSource "Mitmieter ist eine Person im Sinne des § 563" j.belongsToClassInSection563,
    fact jointSource "Der konkret bezeichnete Mitmieter hat den Verstorbenen überlebt" j.survivedThisDeath]

structure SuccessorFile where
  death : DeathReview
  candidates : List Candidate := []
  jointlyRented : List JointTenant := []
  allCandidatesReviewed : Evidence := .unknown
  allJointTenantsReviewed : Evidence := .unknown
  deriving Repr

def SuccessorFile.atMoment (r : SuccessorFile) (m : Moment) : SuccessorFile :=
  {r with death := {r.death with evaluated := m}}

def SuccessorFile.jointContinuation (r : SuccessorFile) : Guard := .all [r.death.scope jointSource,
  if (r.jointlyRented.map (·.person)).eraseDups.length == r.jointlyRented.length then .top
  else fact jointSource "Mehrere Angaben betreffen denselben Mitmieter" .disputed,
  .any ((r.jointlyRented.map (·.continues r.death)) ++ [
    absentWhenComplete jointSource "Eine weitere Person führt das Mietverhältnis möglicherweise als überlebender Mitmieter fort"
      r.allJointTenantsReviewed])]

def SuccessorFile.withCandidate (r : SuccessorFile) (person source : String) (review : Candidate → Guard) : Guard :=
  match r.candidates.filter (·.person == person) with
  | [record] => review record
  | [] => absentWhenComplete source "Eine weitere rechtlich relevante Haushaltszuordnung ist möglich" r.allCandidatesReviewed
  | _ => fact source "Verschiedene Personenakten beanspruchen dieselbe Haushaltszuordnung" .disputed

def SuccessorFile.retainingPartner (r : SuccessorFile) : Guard :=
  let partners := (r.candidates.filter (fun c => c.kind.partner || c.kind == .unknown || c.kind == .disputed)).map (·.person)
  .any (partners.eraseDups.map (fun person => r.withCandidate person partnerSource (·.retains r.death)) ++ [
    absentWhenComplete partnerSource "Ehegatten oder Lebenspartner mit Eintritt kommen zusätzlich in Betracht" r.allCandidatesReviewed])

def SuccessorFile.admits (r : SuccessorFile) (person : String) : Guard :=
  r.withCandidate person partnerSource fun c => .all [c.qualified r.death,.deny r.jointContinuation,
    if c.kind.partner then .top else .deny r.retainingPartner]

def SuccessorFile.enters (r : SuccessorFile) (person : String) : Guard :=
  r.withCandidate person partnerSource fun c => .all [r.admits person,.deny (c.refusal.operates person r.death)]

def SuccessorFile.finalEntry (r : SuccessorFile) (person : String) : Guard :=
  r.withCandidate person evictionSource fun c => .all [r.enters person,
    .any [c.refusal.closed person r.death,
      fact evictionSource "Der Eintritt ist für diese Person aus einem anderen rechtlich belegten Grund endgültig" c.finallyBoundByOtherLegalGround]]

def SuccessorFile.someEntry (r : SuccessorFile) : Guard := .all [r.death.scope heirSource,
  .any (((r.candidates.map (·.person)).eraseDups.map r.enters) ++ [
    absentWhenComplete heirSource "Weitere eintretende Personen sind möglich" r.allCandidatesReviewed])]

def SuccessorFile.entryParties (r : SuccessorFile) : List String :=
  (r.candidates.map (·.person)).eraseDups.filter (fun person => (r.enters person).established)

def SuccessorFile.entryPartiesKnown (r : SuccessorFile) : Guard := .all [r.someEntry,
  fact evictionSource "Alle eingetretenen Mietparteien sind vollständig ermittelt" r.allCandidatesReviewed,
  Guard.all ((r.candidates.map (·.person)).eraseDups.map fun person => .any [r.enters person,.deny (r.enters person)])]

def SuccessorFile.continuesForJointTenant (r : SuccessorFile) (person : String) : Guard :=
  match r.jointlyRented.filter (·.person == person) with
  | [tenant] => .all [r.jointContinuation,tenant.continues r.death]
  | [] => absentWhenComplete jointSource "Ein weiterer überlebender Mitmieter kommt in Betracht" r.allJointTenantsReviewed
  | _ => fact jointSource "Mehrere Angaben beanspruchen dieselbe Stellung als Mitmieter" .disputed

structure HeirReview where
  lease : LeaseRef
  deathId : String
  persons : List String
  legallyConfirmedHeirs : Evidence := .unknown
  allRelevantHeirsIdentified : Evidence := .unknown
  deriving Repr

def HeirReview.bound (h : HeirReview) (r : DeathReview) : Guard :=
  if h.lease != r.lease.key || h.deathId != r.id then gap heirSource "Erbfolge des konkreten verstorbenen Mieters"
  else .all [.check "Die Erben sind einzeln bezeichnet" (!h.persons.isEmpty && h.persons.all (!·.isEmpty) &&
      !h.persons.contains r.lease.key.tenant && h.persons.eraseDups.length == h.persons.length),
    fact heirSource "Die Personen sind rechtlich als Erben dieses Mieters festgestellt" h.legallyConfirmedHeirs,
    fact heirSource "Alle für die Fortsetzung maßgeblichen Erben sind bestimmt" h.allRelevantHeirsIdentified]

def SuccessorFile.continuesWithHeirs (r : SuccessorFile) (h : HeirReview) : Guard := .all [r.death.scope heirSource,
  h.bound r.death,.deny r.jointContinuation,.deny r.someEntry]

def samePersons (a b : List String) : Bool :=
  !a.isEmpty && a.all (!·.isEmpty) && a.eraseDups.length == a.length && b.eraseDups.length == b.length &&
    a.length == b.length && a.all b.contains

structure Termination where
  delivery : DeliveredDeclaration
  givesFor : List String
  receivesFor : List String
  partiesAndRepresentativesLegallyAssigned : Evidence := .unknown
  form : Form.Facts := {}
  effectiveDay : Date
  statutoryNoticePeriodForThisAccessEstablished : Evidence := .unknown
  otherApplicableTerminationRequirements : Evidence := .unknown
  deriving Repr

def Termination.bound (t : Termination) (r : DeathReview) (give receive : List String) (source : String) : Guard := .all [
  .check "Kündigung betrifft genau die erforderlichen erklärenden und empfangenden Personen"
    (samePersons t.givesFor give && samePersons t.receivesFor receive),
  fact source "Erklärung und Zugang sind allen betroffenen Parteien unmittelbar oder wirksam vertreten zugeordnet"
    t.partiesAndRepresentativesLegallyAssigned,
  t.delivery.access r t.delivery.sender t.delivery.recipient source,
  (match t.delivery.received.when?.bind Moment.tick? with
   | some access => .all [r.lease.contract access source,
     if access ≤ r.lease.period.observedThrough then .top
     else gap source "Mietvertrag ist bei Zugang auf seinen Fortbestand geprüft",
     (match r.lease.period.legallyCoversThisExtent with
      | .yes => .check "Bei Zugang der Kündigung hatte das Mietverhältnis noch nicht geendet"
          (r.lease.period.endsBefore.all (access < ·))
      | .disputed => fact source "Der Fortbestand des Mietverhältnisses bei Zugang ist streitig" .disputed
      | _ => gap source "Das rechtlich maßgebliche Vertragsende ist für den Zugangszeitpunkt geklärt")]
   | none => gap source "Festgestellte Zugangszeit für den Fortbestand des Mietvertrags"),
  (if t.form.declarations.isContract then gap source "Einseitige Kündigungserklärung in der vorgeschriebenen Form"
   else Form.writtenForm t.form),
  fact source "Die gesetzliche Kündigungsfrist und der Beendigungszeitpunkt sind für diesen Zugang geklärt"
    t.statutoryNoticePeriodForThisAccessEstablished,
  (match t.delivery.received.when? with
   | some access => .check "Bezeichneter Beendigungstag liegt nach dem Zugang der Kündigung"
       (compare access.day t.effectiveDay).isLT
   | none => gap source "Beendigungszeitpunkt ist auf den festgestellten Zugang bezogen"),
  fact source "Die übrigen zeitlich einschlägigen Kündigungsvoraussetzungen sind rechtlich geprüft"
    t.otherApplicableTerminationRequirements]

structure FinalEntryTermination where
  entrant : String
  finallyEnteredAt : Observation
  finalityEstablishedForThisEntry : Evidence := .unknown
  landlordKnowledge : PersonalKnowledge
  calendar : CalendarPolicy := .unknown
  importantReasonConcernsPerson : String
  importantReasonInPersonOfEntrant : Evidence := .unknown
  notice : Termination
  deriving Repr

def FinalEntryTermination.permitted (t : FinalEntryTermination) (r : SuccessorFile) : Guard :=
  let knownParties := r.entryPartiesKnown
  .all [r.finalEntry t.entrant,knownParties,
    t.finallyEnteredAt.seen r.death.evaluated "Der konkrete Eintritt ist endgültig geworden" [evictionSource],
    order r.death.death t.finallyEnteredAt evictionSource "Eintritt ist beim oder seit dem Tod endgültig geworden",
    (match t.finallyEnteredAt.when? with
     | some finalTime => (r.atMoment finalTime).finalEntry t.entrant
     | none => gap evictionSource "Zeitpunkt, zu dem der konkrete Eintritt endgültig wurde"),
    fact evictionSource "Der belegte Zeitpunkt betrifft das Endgültigwerden gerade dieses Eintritts" t.finalityEstablishedForThisEntry,
    t.landlordKnowledge.bound r.death r.death.lease.key.landlord evictionSource t.finallyEnteredAt,
    .check "Ein wichtiger Grund wird in der Person des betroffenen Eingetretenen geltend gemacht"
      (t.importantReasonConcernsPerson == t.entrant),
    fact evictionSource "Der in der Person des Eingetretenen liegende Grund ist rechtlich als wichtig festgestellt"
      t.importantReasonInPersonOfEntrant,
    (if knownParties.established then t.notice.bound r.death [r.death.lease.key.landlord] r.entryParties evictionSource else .top),
    order t.landlordKnowledge.firstLearned t.notice.delivery.received evictionSource "Kündigung geht seit Kenntnis vom endgültigen Eintritt zu",
    match t.notice.delivery.received.when? with
    | some time => checkMonth evictionSource t.landlordKnowledge.firstLearned t.calendar (fun w => w.timely time evictionSource)
    | none => gap evictionSource "Zugangstag zur Monatsfrist für diesen endgültigen Eintritt"]

def SuccessorFile.survivors (r : SuccessorFile) : List String :=
  (r.jointlyRented.filter (fun j => (j.continues r.death).established)).map (·.person)

def SuccessorFile.survivorsKnown (r : SuccessorFile) : Guard := .all [r.jointContinuation,
  fact jointExitSource "Die fortsetzenden Mitmieter sind vollständig ermittelt" r.allJointTenantsReviewed,
  Guard.all (r.jointlyRented.map fun j => .any [j.continues r.death,.deny (j.continues r.death)])]

structure JointTermination where
  notice : Termination
  knowledge : List PersonalKnowledge
  collectiveKnowledgeLegallyDeterminesPeriod : Evidence := .unknown
  calendar : CalendarPolicy := .unknown
  deriving Repr

def latest (a b : Moment) : Moment := if a.noLaterThan b then b else a

def JointTermination.permitted (t : JointTermination) (r : SuccessorFile) : Guard :=
  let source := jointExitSource
  let knownParties := r.survivorsKnown
  let current := r.survivors
  let dates := t.knowledge.filterMap (·.firstLearned.when?)
  .all [knownParties,
    (if knownParties.established then .all [
      t.notice.bound r.death current [r.death.lease.key.landlord] source,
      .check "Kenntnisbelege liegen für genau alle fortsetzenden Parteien vor"
        (samePersons (t.knowledge.map (·.informedPerson)) current)]
      else .top),
    Guard.all (t.knowledge.map fun k => k.bound r.death k.informedPerson source r.death.death),
    fact source "Die gemeinsame Kündigung ist rechtlich auf die Kenntnis aller erforderlichen Mitmieter gestützt"
      t.collectiveKnowledgeLegallyDeterminesPeriod,
    match dates.head?,t.notice.delivery.received.when? with
    | some first,some receipt =>
      let newest := dates.foldl latest first
      .all [.check "Zugang liegt seit der maßgeblichen Kenntnis aller Kündigenden vor" (newest.noLaterThan receipt),
        checkMonth source (.occurred newest) t.calendar (fun w => w.timely receipt source)]
    | _,_ => gap source "Kenntnistage der fortsetzenden Parteien und Zugang der Kündigung"]

inductive HeirTerminationActor where
  | heirs | landlord
  deriving Repr

structure AbsenceKnowledge where
  deathKnowledge : PersonalKnowledge
  absenceKnowledge : PersonalKnowledge
  absenceFinallyDeterminedAt : Observation
  legallyKnowsNoEntryOrContinuation : Evidence := .unknown
  deriving Repr

def AbsenceKnowledge.bound (k : AbsenceKnowledge) (r : DeathReview) (person : String) : Guard := .all [
  k.deathKnowledge.bound r person heirExitSource r.death,
  k.absenceFinallyDeterminedAt.seen r.evaluated "Ausbleiben von Eintritt und Fortsetzung ist rechtlich geklärt" [heirExitSource],
  order r.death k.absenceFinallyDeterminedAt heirExitSource "Das Ausbleiben ist seit dem Todesfall festgestellt",
  k.absenceKnowledge.bound r person heirExitSource k.absenceFinallyDeterminedAt,
  fact heirExitSource "Diese Partei weiß, dass ein Eintritt oder eine Fortsetzung mit anderen nach §§ 563, 563a ausbleibt"
    k.legallyKnowsNoEntryOrContinuation]

structure HeirTermination where
  actor : HeirTerminationActor
  notice : Termination
  knowledge : List AbsenceKnowledge
  requiredPartiesKnowledgeLegallyDeterminesPeriod : Evidence := .unknown
  calendar : CalendarPolicy := .unknown
  deriving Repr

def HeirTermination.permitted (t : HeirTermination) (r : SuccessorFile) (h : HeirReview) : Guard :=
  let source := heirExitSource
  let (give,receive) := match t.actor with
    | .heirs => (h.persons,[r.death.lease.key.landlord])
    | .landlord => ([r.death.lease.key.landlord],h.persons)
  let dates := t.knowledge.filterMap fun k => do
    let death ← k.deathKnowledge.firstLearned.when?
    let absence ← k.absenceKnowledge.firstLearned.when?
    return latest death absence
  .all [r.continuesWithHeirs h,t.notice.bound r.death give receive source,
    .check "Kenntnis von Tod und ausgebliebenem Vorrang liegt für genau die betroffene kündigende Partei vor"
      (samePersons (t.knowledge.map (·.deathKnowledge.informedPerson)) give),
    Guard.all (t.knowledge.map fun k => .all [k.bound r.death k.deathKnowledge.informedPerson,
      match k.absenceFinallyDeterminedAt.when? with
      | some establishedAt => (r.atMoment establishedAt).continuesWithHeirs h
      | none => gap source "Zeitpunkt, zu dem der Eintritt oder die Fortsetzung mit anderen ausschied"]),
    fact source "Bei mehreren Kündigenden ist die rechtlich für diese Partei maßgebliche Kenntnis vollständig zugeordnet"
      t.requiredPartiesKnowledgeLegallyDeterminesPeriod,
    match dates.head?,t.notice.delivery.received.when? with
    | some first,some receipt =>
      let newest := dates.foldl latest first
      .all [.check "Kündigung geht seit Kenntnis vom Tod und vom Ausbleiben eines vorrangigen Eintritts oder einer solchen Fortsetzung zu"
        (newest.noLaterThan receipt),checkMonth source (.occurred newest) t.calendar (fun w => w.timely receipt source)]
    | _,_ => gap source "Ablauf der Monatsfrist ist an beidem seit der maßgeblichen Kenntnis geprüft"]

inductive ProtectedGroup where
  | tenantOrEntrant | survivingTenants
  deriving Repr

structure AdverseAgreement where
  lease : LeaseRef
  id : String
  protectedPerson : String
  agreementReached : Observation
  protectedGroup : ProtectedGroup
  legallyProtectedUnderThisProvision : Evidence := .unknown
  tenantOrEntrantAdverselyAffected : Evidence := .unknown
  deriving Repr

def AdverseAgreement.source (a : AdverseAgreement) : String :=
  match a.protectedGroup with | .tenantOrEntrant => clauseSource | .survivingTenants => jointClauseSource

def AdverseAgreement.ineffective (a : AdverseAgreement) (r : DeathReview) : Guard :=
  let source := a.source
  if a.lease != r.lease.key || a.id.isEmpty || a.protectedPerson.isEmpty then
    gap source "Bezeichnete Abrede und geschützte Person in genau diesem Mietvertrag"
  else .all [r.residentialScope source,a.agreementReached.seen r.evaluated "Die bezeichnete abweichende Abrede ist getroffen" [source],
    fact source "Die Person fällt unter den in dieser Vorschrift geschützten Kreis" a.legallyProtectedUnderThisProvision,
    fact source "Die Abrede weicht zum festgestellten Nachteil der geschützten Person von dieser Regel ab"
      a.tenantOrEntrantAdverselyAffected]

def AdverseAgreement.finding (a : AdverseAgreement) (r : DeathReview) : Branch String :=
  issue (if a.source == clauseSource then "563-adverse-agreement" else "563a-adverse-agreement") [a.source]
    (r.lease.key.subject ++ " · " ++ a.id) "Die nachteilig abweichende Vereinbarung ist für die geprüfte Vorschrift unwirksam."
    (a.ineffective r) (a.agreementReached.when?.bind Moment.tick?)


def SuccessorFile.personFindings (r : SuccessorFile) (person : String) : List (Branch String) :=
  let subject := r.death.lease.key.subject ++ " · " ++ person
  let happened := r.death.death.when?.bind Moment.tick?
  let (entrySources,refusalAccess) :=
    match r.candidates.filter (·.person == person) with
    | [row] => ([row.kind.source],row.refusal.assertion.bind (·.declaration.received.when?) |>.bind Moment.tick?)
    | _ => ([partnerSource,childSource,relativeSource,householdSource],none)
  [issue "563-enters" entrySources subject "Die konkret bezeichnete Person tritt kraft Gesetzes in das Mietverhältnis ein."
     (r.enters person) happened,
   issue "563-refusal" [refusalSource,individualSource] subject "Der Eintritt der bezeichneten Person gilt wegen ihrer wirksamen Ablehnung als nicht erfolgt."
     (.all [r.admits person,r.withCandidate person refusalSource fun row =>
       row.refusal.operates row.person r.death]) refusalAccess,
   issue "563-section-210" [protectionPeriodSource] subject "Für die konkret erklärte Ablehnung ist die entsprechende Ablaufhemmung nach § 210 berücksichtigt."
     (.all [r.admits person,r.withCandidate person protectionPeriodSource fun row =>
       match row.refusal.assertion with
       | some a => .all [row.refusal.operates row.person r.death,
         match a.declaration.received.when? with
         | some time => row.refusal.protectiveStatus.extension r.death row.refusal.calendar (fun w => w.timely time protectionPeriodSource)
         | none => gap protectionPeriodSource "Zugangstag der konkret erklärten Ablehnung"]
       | none => gap protectionPeriodSource "Tatsächlich erklärte Ablehnung zur Prüfung der Ablaufhemmung"]) refusalAccess]

def SuccessorFile.jointFinding (r : SuccessorFile) (person : String) : Branch String :=
  issue "563a-continued-with-joint-tenant" [jointSource] (r.death.lease.key.subject ++ " · " ++ person)
    "Der Mietvertrag wird nach dem Tod mit dieser überlebenden Mitmietpartei fortgesetzt."
    (r.continuesForJointTenant person) (r.death.death.when?.bind Moment.tick?)

def SuccessorFile.heirFinding (r : SuccessorFile) (h : HeirReview) : Branch String :=
  issue "564-continued-with-heirs" [heirSource] r.death.lease.key.subject
    "Das Mietverhältnis wird mit den bezeichneten Erben kraft Gesetzes fortgesetzt."
    (r.continuesWithHeirs h) (r.death.death.when?.bind Moment.tick?)

def FinalEntryTermination.finding (t : FinalEntryTermination) (r : SuccessorFile) : Branch String :=
  issue "563-special-landlord-termination" [evictionSource] (r.death.lease.key.subject ++ " · " ++ t.entrant)
    "Der Vermieter hat wegen des festgestellten wichtigen Grundes in der Person des Eingetretenen innerhalb der maßgeblichen Monatsfrist gekündigt."
    (t.permitted r) (t.notice.delivery.received.when?.bind Moment.tick?)

def JointTermination.finding (t : JointTermination) (r : SuccessorFile) : Branch String :=
  issue "563a-special-survivor-termination" [jointExitSource] r.death.lease.key.subject
    "Die überlebenden Mietparteien haben die Kündigung in der besonderen Monatsfrist mit der gesetzlichen Frist erklärt."
    (t.permitted r) (t.notice.delivery.received.when?.bind Moment.tick?)

def HeirTermination.finding (t : HeirTermination) (r : SuccessorFile) (h : HeirReview) : Branch String :=
  issue "564-special-termination-after-dual-knowledge" [heirExitSource] r.death.lease.key.subject
    "Die Kündigung ist innerhalb der Monatsfrist ab Kenntnis des Todes und des ausgebliebenen vorrangigen Eintritts oder der Fortsetzung zugegangen."
    (t.permitted r h) (t.notice.delivery.received.when?.bind Moment.tick?)

namespace Examples

open Std.Time

def date (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Date :=
  PlainDate.ofYearMonthDayClip year month day

def time (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) : Moment := ⟨date year month day,0⟩
def tick (m : Moment) : Tick := m.tick?.getD 0

def key : LeaseRef := ⟨"Wohnraummiete D311","Wohnung D4","Emanuel","Doris"⟩
def leaseReviewEnd := time 2030 9 1

def lease : LeaseContext := ⟨key,⟨"Ursprünglicher Vertrag",tick (time 2023 12 15),.yes⟩,
  ⟨tick (time 2024 1 1),none,tick leaseReviewEnd,.yes⟩,tick leaseReviewEnd,.residential,.yes,.yes,.yes⟩

def deathDate := time 2027 3 1

def review : DeathReview := ⟨lease,time 2027 6 15,"Todesfall E24",.occurred deathDate,.yes,.yes,.yes⟩

def becameAware (person : String) (when : Moment) : PersonalKnowledge :=
  ⟨key,review.id,person,.occurred when,.yes⟩

def calendar : CalendarPolicy := .unadjusted .yes

def delivered (id sender recipient : String) (given received : Moment) : DeliveredDeclaration :=
  ⟨key,review.id,id,sender,recipient,.occurred given,.occurred received,
    some (.assessed ⟨id,recipient,⟨tick given,tick received,.yes,.yes⟩,.yes⟩)⟩

def person (name : String) (kind : HouseholdKind) : Candidate :=
  ⟨key,review.id,name,kind,.yes,.yes,.yes,
    ⟨becameAware name (time 2027 3 2),calendar,.notApplicable .yes,none,.yes⟩,.no⟩

def spouse := person "Petra" .spouse
def child := person "Leon" .child
def relative := person "Uwe" .otherRelative
def housemate := person "Lea" .permanentlySharedHousehold

def declined (p : Candidate) (announced received : Moment) : Candidate := {p with refusal := {p.refusal with
  assertion := some ⟨p.person,delivered ("ABLEHNUNG-"++p.person) p.person key.landlord announced received,.yes,.yes⟩}}

private def spouseDeclines := declined spouse (time 2027 3 14) (time 2027 3 15)
private def childDeclines := declined child (time 2027 3 23) (time 2027 3 24)

def family : SuccessorFile := ⟨review,[spouse,child,relative,housemate],[],.yes,.yes⟩
def withoutSpouse : SuccessorFile := {family with candidates := [spouseDeclines,child,relative,housemate]}
private def onlyOthers : SuccessorFile := {family with candidates := [spouseDeclines,childDeclines,relative,housemate]}
def vacant : SuccessorFile := ⟨review,[],[],.yes,.yes⟩

def coTenant (name : String) : JointTenant := ⟨key,review.id,name,.yes,.yes,.yes⟩

def survivors : SuccessorFile := {family with jointlyRented := [coTenant spouse.person,coTenant child.person]}

def heirs : HeirReview := ⟨key,review.id,["Birgit"],.yes,.yes⟩

private def representedDecline (signedAt received : Moment) : Refusal :=
  ⟨child.person,delivered "ABLEHNUNG-LEON" "Ria" key.landlord signedAt received,.yes,.yes⟩

private def assisted : Candidate := {child with refusal := {child.refusal with
  assertion := some (representedDecline (time 2027 5 14) (time 2027 5 15))}}
private def formerlyUnrepresented : Candidate := {assisted with refusal := {assisted.refusal with
  protectiveStatus := .remedied (.occurred (time 2027 4 20)) .yes}}
private def afterProtection : Candidate := {formerlyUnrepresented with refusal := {formerlyUnrepresented.refusal with
  assertion := some (representedDecline (time 2027 5 25) (time 2027 5 26))}}

private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def termination (id actor recipient : String) (give receive : List String) (arrived : Moment) : Termination :=
  ⟨delivered id actor recipient arrived arrived,give,receive,.yes,signed,date 2027 8 31,.yes,.yes⟩
private def landlordTermination : FinalEntryTermination :=
  ⟨spouse.person,.occurred (time 2027 4 3),.yes,becameAware key.landlord (time 2027 4 4),calendar,spouse.person,.yes,
    termination "Kündigung N42" key.landlord spouse.person [key.landlord] [spouse.person] (time 2027 4 20)⟩
private def assumedEarlyFinality : FinalEntryTermination := {landlordTermination with
  finallyEnteredAt := .occurred (time 2027 3 18)
  landlordKnowledge := becameAware key.landlord (time 2027 3 19)
  notice := termination "Vorzeitige Kündigung N41" key.landlord spouse.person [key.landlord] [spouse.person] (time 2027 3 23)}
private def jointTermination : JointTermination :=
  ⟨termination "Kündigung N47" spouse.person key.landlord [spouse.person,child.person] [key.landlord] (time 2027 4 11),
    [becameAware spouse.person (time 2027 3 2),becameAware child.person (time 2027 3 20)],.yes,calendar⟩
private def bothKnowledge (name : String) (learnedBoth : Moment) : AbsenceKnowledge :=
  ⟨becameAware name (time 2027 3 2),becameAware name learnedBoth,.occurred (time 2027 4 5),.yes⟩
private def heirNotice : HeirTermination := ⟨.heirs,
  termination "Erbenkündigung N48" "Birgit" key.landlord ["Birgit"] [key.landlord] (time 2027 5 8),
  [bothKnowledge "Birgit" (time 2027 4 10)],.yes,calendar⟩
private def landlordHeirNotice : HeirTermination := ⟨.landlord,
  termination "Kündigung gegenüber Erbin N49" key.landlord "Birgit" [key.landlord] ["Birgit"] (time 2027 5 8),
  [bothKnowledge key.landlord (time 2027 4 9)],.yes,calendar⟩
private def lateLandlordHeirNotice : HeirTermination := {landlordHeirNotice with
  notice := termination "Späte Kündigung gegenüber Erbin N50" key.landlord "Birgit" [key.landlord] ["Birgit"] (time 2027 5 15)}
private def spouseOnlyDeclines : SuccessorFile := {vacant with candidates := [spouseDeclines]}
private def prematurelyAssumedNoEntry : HeirTermination := {heirNotice with
  knowledge := [⟨becameAware "Birgit" (time 2027 3 2),becameAware "Birgit" (time 2027 3 8),.occurred (time 2027 3 8),.yes⟩]
  notice := termination "Verfrühte Erbenkündigung" "Birgit" key.landlord ["Birgit"] [key.landlord] (time 2027 3 19)}
private def waivedRight : AdverseAgreement := ⟨key,"Verzicht auf Eintritt",spouse.person,.occurred (time 2024 1 3),.tenantOrEntrant,.yes,.yes⟩
private def waivedJoint := {waivedRight with id := "Verzicht auf Sonderfrist",protectedGroup := .survivingTenants}
private def alive : DeathReview := {review with
  evaluated := time 2027 2 1
  death := .absent
  legallyDeathOfThisTenant := .no
  leaseStillExistedBeforeDeath := .unknown}

private def leaseAlreadyEnded (r : SuccessorFile) : SuccessorFile :=
  {r with death := {r.death with lease := {r.death.lease with
    period := {r.death.lease.period with endsBefore := some (tick (time 2027 4 5))}}}}

private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 22000000
set_option maxRecDepth 8192

theorem a_partner_precedes_children_relatives_and_durable_household_members :
    (family.enters spouse.person).established = true ∧
    (family.enters child.person).established false = true ∧
    (family.enters relative.person).established false = true ∧
    (withoutSpouse.enters child.person).established = true ∧
    (withoutSpouse.enters relative.person).established = true ∧
    (withoutSpouse.enters housemate.person).established = true ∧
    (onlyOthers.enters child.person).established false = true ∧
    (onlyOthers.enters relative.person).established = true ∧
    openBy ({vacant with allCandidatesReviewed := .unknown}.enters spouse.person) = true := by decide

theorem each_refusal_is_bound_to_own_entry_and_section_210_delays_the_month :
    let withProtection := {withoutSpouse with candidates := [spouseDeclines,formerlyUnrepresented]}
    let expired := {withoutSpouse with candidates := [spouseDeclines,afterProtection]}
    (formerlyUnrepresented.refusal.operates child.person review).established = true ∧
    (withProtection.enters child.person).established false = true ∧
    (expired.enters child.person).established = true ∧
    (afterProtection.refusal.operates child.person review).established false = true ∧
    (childDeclines.refusal.operates child.person review).established = true ∧
    openBy ({childDeclines.refusal with assertion := some ⟨"Fremde Person",
      delivered "Fremde Ablehnung" "Fremde Person" key.landlord (time 2027 3 3) (time 2027 3 4),.yes,.yes⟩}.operates child.person review) =
      true := by decide

theorem joint_lease_continuation_takes_precedence_and_all_joint_tenants_are_covered :
    (survivors.jointContinuation).established = true ∧
    (survivors.continuesForJointTenant spouse.person).established = true ∧
    (survivors.enters housemate.person).established false = true ∧
    (jointTermination.permitted survivors).established = true ∧
    ({jointTermination with notice := {jointTermination.notice with givesFor := [spouse.person]}}.permitted survivors).established false =
      true ∧
    openBy (jointTermination.permitted {survivors with allJointTenantsReviewed := .unknown}) = true := by decide

theorem landlord_notice_requires_final_entry_the_relevant_person_and_the_entire_tenant_side :
    let several := {withoutSpouse with candidates := [spouseDeclines,child,relative]}
    let claimForChild := {landlordTermination with
      entrant := child.person
      importantReasonConcernsPerson := child.person
      notice := termination "Kündigung an nur einen Mieter" key.landlord child.person [key.landlord] [child.person] (time 2027 4 20)}
    (family.finalEntry spouse.person).established = true ∧
    (landlordTermination.permitted family).established = true ∧
    ({landlordTermination with importantReasonConcernsPerson := child.person}.permitted family).established false = true ∧
    (claimForChild.permitted several).established false = true ∧
    (assumedEarlyFinality.permitted family).established false = true ∧
    openBy (landlordTermination.permitted {family with allCandidatesReviewed := .unknown}) = true := by decide

theorem heirs_continue_only_in_absence_of_other_routes_and_the_two_knowledge_dates_both_matter :
    (vacant.continuesWithHeirs heirs).established = true ∧
    (family.continuesWithHeirs heirs).established false = true ∧
    (survivors.continuesWithHeirs heirs).established false = true ∧
    openBy ({vacant with allJointTenantsReviewed := .unknown}.continuesWithHeirs heirs) = true ∧
    (heirNotice.permitted vacant heirs).established = true ∧
    (landlordHeirNotice.permitted vacant heirs).established = true ∧
    (lateLandlordHeirNotice.permitted vacant heirs).established false = true ∧
    (spouseOnlyDeclines.continuesWithHeirs heirs).established = true ∧
    (prematurelyAssumedNoEntry.permitted spouseOnlyDeclines heirs).established false = true ∧
    (waivedRight.ineffective review).established = true ∧ (waivedJoint.ineffective review).established = true := by decide

theorem clauses_are_ineffective_before_death_and_notices_require_a_lease_that_is_still_in_force :
    (waivedRight.ineffective alive).established = true ∧ (waivedJoint.ineffective alive).established = true ∧
    ({waivedRight with tenantOrEntrantAdverselyAffected := .no}.ineffective alive).established false = true ∧
    ((leaseAlreadyEnded family).enters spouse.person).established = true ∧
    ((leaseAlreadyEnded survivors).continuesForJointTenant spouse.person).established = true ∧
    ((leaseAlreadyEnded vacant).continuesWithHeirs heirs).established = true ∧
    (landlordTermination.permitted (leaseAlreadyEnded family)).established false = true ∧
    (jointTermination.permitted (leaseAlreadyEnded survivors)).established false = true ∧
    (heirNotice.permitted (leaseAlreadyEnded vacant) heirs).established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"RLS-" ++ id,description,findings,review.evaluated.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "EHEGATTE-MIT-VORRANG" "Die Ehefrau führt mit dem Verstorbenen einen gemeinsamen Haushalt und bleibt Mieterin. Die anderen Angehörigen treten während ihres wirksamen Eintritts nicht ein."
    (family.personFindings spouse.person ++ family.personFindings child.person),
  demo "PARTNER-LEHNT-AB" "Die Ehefrau lehnt rechtzeitig ab. Kind, Familienangehöriger und auf Dauer im gemeinsamen Haushalt lebende weitere Person waren ebenfalls Teil des Haushalts."
    (withoutSpouse.personFindings spouse.person ++ withoutSpouse.personFindings child.person ++
      withoutSpouse.personFindings relative.person ++ withoutSpouse.personFindings housemate.person),
  demo "EINZELNE-ABLEHNUNG" "Nach der Ablehnung der Ehefrau lehnt das Kind für sich ab. Ein anderer bisheriger Familienangehöriger behält seinen Eintritt."
    (onlyOthers.personFindings child.person ++ onlyOthers.personFindings relative.person),
  demo "ABLAUFHEMMUNG-BEI-FEHLENDER-VERTRETUNG" "Die Verhinderung durch fehlende Vertretung fällt am 20. April weg. Die von der nun wirksamen Vertretung abgegebene Ablehnung geht im Mai innerhalb der verlängerten Frist zu."
    ({withoutSpouse with candidates := [spouseDeclines,formerlyUnrepresented]}.personFindings child.person),
  demo "NACH-ENDE-DER-ABLAUFHEMMUNG" "Nach dem Wegfall des Schutzgrundes ist bis zur Erklärung mehr als ein Monat abgelaufen. Der bestätigte Eintritt bleibt bestehen."
    ({withoutSpouse with candidates := [spouseDeclines,afterProtection]}.personFindings child.person),
  demo "VERMIETERKUENDIGUNG-BEI-ENDGUELTIGEM-EINTRITT" "Der endgültige Eintritt und die Kenntnis davon sind im April belegt. Die Kündigung geht im selben Monat zu und stützt sich auf den rechtlich gewichtigen Grund bei der eingetretenen Person."
    [landlordTermination.finding family],
  demo "EINTRITT-ZU-FRUEH-ALS-ENDGUELTIG-ANGESEHEN" "Der Vermieter setzt den endgültigen Eintritt vor Ablauf der Ablehnungsfrist an und stellt seine Kündigung noch im März zu."
    [assumedEarlyFinality.finding family],
  demo "MITMIETVERTRAG-WIRD-FORTGESETZT" "Ehegatte und Kind sind bereits beide mit dem Verstorbenen Mieter. Die dritte im Haushalt lebende Person tritt daneben nicht in den Vertrag ein."
    ([survivors.jointFinding spouse.person] ++ survivors.personFindings housemate.person),
  demo "GEMEINSAME-KUENDIGUNG-DER-MITMIETER" "Beide fortsetzenden Mieter kündigen gemeinsam innerhalb eines Monats seit der rechtlich maßgeblichen Kenntnis aller Beteiligten."
    [jointTermination.finding survivors],
  demo "ERBIN-SETZT-MIETVERTRAG-FORT" "Es gibt weder eintretende Haushaltsmitglieder noch fortsetzende Mitmieter. Die Erbin ist belegt."
    [vacant.heirFinding heirs],
  demo "KEINE-FORTSETZUNG-MIT-ERBIN-BEI-VORRANG" "Die Ehefrau tritt ein. Die feststehende Erbin prüft eine zusätzliche eigene Fortsetzung nach § 564."
    [family.heirFinding heirs],
  demo "SONDERKUENDIGUNG-ERBIN" "Die Erbin erlangt zuerst Kenntnis vom Tod und erst im April davon, dass keine vorrangige Person eintritt. Ihre Kündigung geht im Mai zu."
    [heirNotice.finding vacant heirs],
  demo "ZU-FRUEHE-ANNAHME-FEHLENDEN-EINTRITTS" "Die Ehefrau lehnt am 15. März ab. Die Erbin kündigt mit der Angabe, die fehlende vorrangige Fortsetzung bereits am 8. März erkannt zu haben."
    [prematurelyAssumedNoEntry.finding spouseOnlyDeclines heirs],
  demo "SONDERKUENDIGUNG-VERMIETER-GEGENUEBER-ERBIN" "Der Vermieter weiß seit April, dass keine vorrangige Person eintritt oder fortsetzt. Die Kündigung geht der Erbin innerhalb des Monats zu."
    [landlordHeirNotice.finding vacant heirs],
  demo "VERSPAETETE-VERMIETERKUENDIGUNG-GEGENUEBER-ERBIN" "Die Kündigung geht erst nach Ablauf des Monats ab beiden maßgeblichen Kenntnissen zu."
    [lateLandlordHeirNotice.finding vacant heirs],
  demo "SONDERKUENDIGUNGEN-NACH-ENDE-DER-MIETZEIT" "Der jeweilige Mietvertrag endete bereits am 5. April. Zu prüfen sind drei Kündigungen, die erst nach diesem Tag zugingen."
    [landlordTermination.finding (leaseAlreadyEnded family), jointTermination.finding (leaseAlreadyEnded survivors),
      heirNotice.finding (leaseAlreadyEnded vacant) heirs],
  demo "BENACHTEILIGENDE-ABREDE" "Eine Mietabrede schließt den gesetzlichen Eintritt zum Nachteil des geschützten Haushaltsmitglieds aus. Eine zweite schränkt die geschützte Kündigungsfrist der fortsetzenden Mietpartei ein."
    [waivedRight.finding review,waivedJoint.finding review],
  ⟨"RLS-BENACHTEILIGENDE-ABREDE-ZU-LEBZEITEN","Schon zu Lebzeiten des Mieters werden die benachteiligenden Abreden geprüft.",
    [waivedRight.finding alive,waivedJoint.finding alive],alive.evaluated.tick?,[],[]⟩
]

end Examples

def package : Package := ⟨"residential-lease-succession", "Eintritt, Fortsetzung und Kündigung nach Tod des Mieters §§ 563, 563a und 564 BGB", Examples.cases⟩

end GermanLegalLean.BGB.ResidentialLeaseSuccession
