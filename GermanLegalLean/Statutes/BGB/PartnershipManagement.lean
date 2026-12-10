import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipManagement

open PartnershipFormationAndSeat PartnershipMemberContributions
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev unanimousSource := "bgb.714.0.1.resolutions-require-all-entitled-members-consent"
abbrev managementPowerSource := "bgb.715.1.1.all-partners-baseline-management-authority"
abbrev managementDutySource := "bgb.715.1.1.all-partners-baseline-management-duty"
abbrev ordinarySource := "bgb.715.2.1.ordinary-business-covered-by-management"
abbrev exceptionalSource := "bgb.715.2.2.extraordinary-business-requires-all-member-resolution"
abbrev jointSource := "bgb.715.3.1.members-ordinarily-manage-only-together"
abbrev managerDangerSource := "bgb.715.3.1.authorized-manager-may-act-when-delay-is-dangerous"
abbrev assignedJointSource := "bgb.715.3.2.several-contractually-designated-managers-usually-act-jointly"
abbrev objectionSource := "bgb.715.4.1.other-individually-authorized-manager-may-object"
abbrev stopSource := "bgb.715.4.2.effect-of-manager-objection-business-must-not-be-done"
abbrev emergencySource := "bgb.715a.0.1.every-member-may-act-when-all-managers-are-prevented-and-delay-is-dangerous"
abbrev mandatoryEmergencySource := "bgb.715a.0.2.contractual-exclusion-of-statutory-emergency-authority-invalid"

inductive BallotChoice where | yes | no | abstained | noVote | unknown | disputed
  deriving BEq, Repr

structure Ballot where
  member : String
  eligibleInThisDecision : Evidence := .unknown
  choice : BallotChoice := .unknown
  expressed : Datum Occurrence := .unknown
  legallyEffectiveForThisMotion : Evidence := .unknown
  countedAtDecisionSharedMarker : Evidence := .unknown
  deriving Repr

structure Resolution where
  ref : Ref
  motion : String
  adopted : Occurrence
  membership : Members
  ballots : List Ballot
  legalRequirementsBesidesVoting : Evidence := .unknown
  deriving Repr

def Resolution.bound (r : Resolution) (c : Company) (source : String) : Guard := .all [
  r.membership.matches c.formation r.adopted.atTime source,
  .check "Beschluss, dessen Gegenstand und die Gesellschaft sind konkret bezeichnet"
    (r.ref == c.formation.ref && !r.motion.isEmpty && !r.adopted.name.isEmpty),
  r.adopted.observed c.formation.asOf "Konkreter Beschlussvorgang ist festgestellt" [source],
  chronology source (c.formation.founded :: r.adopted :: r.ballots.filterMap (fun ballot =>
    if !r.membership.people.contains ballot.member || ballot.legallyEffectiveForThisMotion != .yes then none
    else match ballot.expressed with | .found event => some event | _ => none)),
  fact source "Die von den Stimmen zu unterscheidenden gesetzlichen und vertraglichen Anforderungen an diesen konkreten Beschluss sind geprüft"
    r.legalRequirementsBesidesVoting]

def Ballot.affirmative (b : Ballot) (r : Resolution) (c : Company) (source : String) : Guard :=
  match b.choice with
  | .unknown => gap source "Wirksame Stimme der konkret stimmberechtigten Person fehlt in der Akte"
  | .disputed => fact source "Stimme dieser Person für den konkreten Beschluss ist streitig" .disputed
  | .noVote => .check "Die Person stimmte für diesen Beschluss zu" false
  | vote => .all [
    b.expressed.checked "Tatsächliche und rechtlich maßgebliche Stimmabgabe zu diesem Beschluss" [source] fun declared => .all [
      .check "Die tatsächliche Stimmabgabe ist eindeutig bezeichnet" !declared.name.isEmpty,
      declared.observed c.formation.asOf "Stimmabgabe für den tatsächlich geprüften Beschluss ist festgestellt" [source],
      chronology source [c.formation.founded,r.adopted,declared],
      followsOrSameEvent source "Stimmabgabe liegt vor oder im Rahmen der konkreten Beschlussfassung"
        declared r.adopted b.countedAtDecisionSharedMarker],
    fact source "Stimmabgabe war rechtlich wirksam auf genau diesen Beschlussgegenstand bezogen" b.legallyEffectiveForThisMotion,
    .check "Der konkret zustimmungsbedürftige Gesellschafter hat seine Zustimmung erteilt" (vote == .yes)]

inductive Electorate where
  | entitled | allMembers | otherMembers (excludedMember : String)
  deriving Repr

def Resolution.expected (r : Resolution) : Electorate → List String
  | .entitled | .allMembers => r.membership.people
  | .otherMembers member => r.membership.people.filter (· != member)

def Resolution.assents (r : Resolution) (c : Company) (who : String) (e : Electorate) (source : String) : Guard :=
  match r.ballots.filter (·.member == who) with
  | [] => gap source "Stimmrecht und Stimme des betroffenen Gesellschafters sind noch nicht vollständig erfasst"
  | [ballot] =>
    if ballot.eligibleInThisDecision == .yes then ballot.affirmative r c source
    else match e,ballot.eligibleInThisDecision with
      | .entitled,.no => .top
      | _,.disputed => fact source "Stimmrecht des konkret betroffenen Gesellschafters ist streitig" .disputed
      | _,_ => gap source "Stimmberechtigung und Auswirkung eines etwaigen Stimmrechtsausschlusses auf diese konkrete Beschlussart"
  | _ => fact source "Mehrere nicht eindeutig zugeordnete Stimmen derselben Person zu diesem Beschluss" .disputed

def Resolution.allRequiredMembersAgreed (r : Resolution) (c : Company) (e : Electorate) (source : String) : Guard :=
  let required := r.expected e
  .all [r.bound c source,
    (match e with
    | .otherMembers excluded => .check "Das für diese besondere Beschlussart ausgeschlossene Mitglied ist rechtlich als betroffen bestimmt"
        (r.membership.people.contains excluded && !required.isEmpty)
    | .entitled => .any (r.ballots.filter (fun b => required.contains b.member) |>.map (fun b =>
        fact source "Dieser konkret beteiligte Gesellschafter ist in dieser Sache stimmberechtigt" b.eligibleInThisDecision))
    | .allMembers => .top),
    .all (required.map (fun who => r.assents c who e source))]

def Resolution.unanimouslyAdopted (r : Resolution) (c : Company) (base : DefaultReview) : Guard := .all [
  base.statutory c (.chapter .section714) r.adopted.atTime,
  r.allRequiredMembersAgreed c .entitled unanimousSource]

structure Appointment where
  ref : Ref
  appointed : Occurrence
  managers : List String
  operativeForThisBusinessAtEvaluation : Evidence := .unknown
  termsMatchThisManagementMode : Evidence := .unknown
  afterFormationAtSharedMarker : Evidence := .unknown
  alreadyEffectiveAtEvaluationSharedMarker : Evidence := .unknown
  earlierAgreementAdoptedInThisContract : Evidence := .unknown
  deriving Repr

def Appointment.withManagers (a : Appointment) (c : Company) (members : Members) (atTime : Tick) (source : String)
    (next : List String → Guard) : Guard := .all [members.matches c.formation atTime source,
  .check "Geschäftsführungsabrede betrifft diese Gesellschaft und eindeutig bezeichnete Mitglieder"
    (a.ref == c.formation.ref && !a.appointed.name.isEmpty && !a.managers.isEmpty && distinctPeople a.managers &&
      a.managers.all (fun who => members.people.contains who)),
  a.appointed.observed atTime "Konkret maßgebliche Bestellung zur Geschäftsführung ist tatsächlich erfolgt" [source],
  chronology source [c.formation.founded,a.appointed],
  (if a.appointed.atTime < c.formation.founded.atTime then
    fact source "Vor Gründung bestimmte Geschäftsführungsabrede ist verbindlich in diesen Vertrag übernommen" a.earlierAgreementAdoptedInThisContract
  else followsOrSameEvent source "Geschäftsführung wurde bei oder nach Abschluss dieses Gesellschaftsvertrags vereinbart"
    c.formation.founded a.appointed a.afterFormationAtSharedMarker),
  (if a.appointed.atTime == atTime && a.appointed.name != c.formation.founded.name then
    fact source "Bestellung war im konkret geprüften Moment schon wirksam" a.alreadyEffectiveAtEvaluationSharedMarker else .top),
  fact source "Die tatsächlich vereinbarte Geschäftsführungsform ist in dieser Vertragsakte richtig zugeordnet" a.termsMatchThisManagementMode,
  fact source "Die Geschäftsführungsabrede gilt für das bezeichnete Geschäft und den Prüfzeitpunkt" a.operativeForThisBusinessAtEvaluation,
  next a.managers]

inductive ManagementMode where | jointly | individually
  deriving BEq, Repr

inductive ManagementRule where
  | statutoryAll (review : DefaultReview)
  | assignedTogether (appointment : Appointment)
  | assignedSeveralInResidualDoubt (appointment : Appointment) (mannerRemainsInLegalDoubt : Evidence)
  | assignedIndividually (appointment : Appointment)
  | unknown | disputed
  deriving Repr

structure ManagementAt where
  members : Members
  asAt : Tick
  rule : ManagementRule
  deriving Repr

def ManagementAt.statutoryMemberPower (m : ManagementAt) (c : Company) (who : String) : Guard := .all [
  m.members.matches c.formation m.asAt managementPowerSource,
  .check "Person ist ein Gesellschafter dieser Gesellschaft zum Bewertungszeitpunkt" (m.members.people.contains who),
  match m.rule with
  | .statutoryAll review => review.statutory c (.chapter .section715) m.asAt
  | .unknown => gap managementPowerSource "Gesetzliche Geschäftsführungsbefugnis oder stattdessen konkrete Vertragsgestaltung"
  | .disputed => fact managementPowerSource "Geschäftsführungsbefugnis ist streitig" .disputed
  | _ => .bottom]

def ManagementAt.statutoryMemberDuty (m : ManagementAt) (c : Company) (who : String) : Guard := .all [
  m.statutoryMemberPower c who,
  fact managementDutySource "Dieser nach gesetzlicher Ausgangsregel zuständige Gesellschafter ist auch zur Geschäftsführung verpflichtet" .yes]

def ManagementAt.withManagers (m : ManagementAt) (c : Company) (kind : ManagementMode) (source : String)
    (next : List String → Guard) : Guard := .all [m.members.matches c.formation m.asAt source,
  match m.rule,kind with
  | .statutoryAll review,.jointly => .all [review.statutory c (.chapter .section715) m.asAt,next m.members.people]
  | .assignedTogether a,.jointly => a.withManagers c m.members m.asAt source next
  | .assignedSeveralInResidualDoubt a known,.jointly => a.withManagers c m.members m.asAt assignedJointSource fun selected => .all [
    .check "Geschäftsführung wurde mehreren konkreten Gesellschaftern zugewiesen" (2 ≤ selected.length),
    fact assignedJointSource "Nach Auslegung bleibt offen, ob die mehreren bestellten Mitglieder allein handeln dürfen" known,
    next selected]
  | .assignedIndividually a,.individually => a.withManagers c m.members m.asAt source next
  | .unknown,_ => gap source "Maßgebliche konkrete Geschäftsführungsordnung ist noch nicht festgestellt"
  | .disputed,_ => fact source "Geschäftsführungsordnung oder Zuordnung eines Verantwortlichen ist streitig" .disputed
  | _,_ => .bottom]

def ManagementAt.manager (m : ManagementAt) (c : Company) (who source : String) : Guard :=
  let includes := fun roster => Guard.check "Person ist im konkret geschäftsführungsbefugten Kreis erfasst" (roster.contains who)
  .any [m.withManagers c .jointly source includes,m.withManagers c .individually source includes]

inductive BusinessType where | ordinary | extraordinary | constitution | unknown | disputed
  deriving Repr

structure Transaction where
  ref : Ref
  matter : String
  atTime : Tick
  kind : BusinessType
  concernsActualBusinessOfThisCompany : Evidence := .unknown
  deriving Repr

def Transaction.bound (t : Transaction) (m : ManagementAt) (c : Company) (source : String) : Guard := .all [
  m.members.matches c.formation t.atTime source,
  .check "Geschäft, Zeitpunkt und betroffene Gesellschaft sind eindeutig zugeordnet"
    (t.ref == c.formation.ref && t.atTime == m.asAt && !t.matter.isEmpty),
  fact source "Das konkret bezeichnete Geschäft betrifft die rechtliche Geschäftsführung gerade dieser Gesellschaft"
    t.concernsActualBusinessOfThisCompany]

def Transaction.ordinaryManagementScope (t : Transaction) (m : ManagementAt) (c : Company) : Guard := .all [
  t.bound m c ordinarySource,
  (match t.kind with
  | .ordinary => fact ordinarySource "Das konkrete Geschäft gehört zu dem, was der gewöhnliche Geschäftsbetrieb dieser Gesellschaft mit sich bringt" .yes
  | .extraordinary | .constitution => .bottom
  | .unknown => gap ordinarySource "Rechtliche Einordnung als gewöhnliches Geschäft, außergewöhnliches Geschäft oder Grundlagengeschäft"
  | .disputed => fact ordinarySource "Rechtliche Einordnung des konkreten Geschäfts ist streitig" .disputed)]

def Transaction.needsMembersResolution (t : Transaction) (m : ManagementAt) (c : Company) : Guard := .all [t.bound m c exceptionalSource,
  match t.kind with
  | .extraordinary => fact exceptionalSource "Das konkrete Geschäftsführungsgeschäft überschreitet den gewöhnlichen Geschäftsbereich" .yes
  | .ordinary | .constitution => .bottom
  | .unknown => gap exceptionalSource "Überschreitet das konkrete Geschäft den gewöhnlichen Geschäftsbereich"
  | .disputed => fact exceptionalSource "Ob das konkrete Geschäft außergewöhnlich ist, ist streitig" .disputed]

def Transaction.extraordinaryResolution (t : Transaction) (m : ManagementAt) (c : Company) (r : Resolution)
    (atEffectiveMarkerBeforeAct : Evidence) : Guard := .all [t.needsMembersResolution m c,
  .check "Zustimmender Beschluss gilt für das konkrete außergewöhnliche Geschäft dieser Gesellschaft"
    (r.ref == t.ref && r.motion == t.matter),
  r.allRequiredMembersAgreed c .allMembers exceptionalSource,
  .check "Der tatsächlich erforderliche Beschluss bestand bereits zum Geschäftsführungszeitpunkt" (r.adopted.atTime ≤ t.atTime),
  (if r.adopted.atTime == t.atTime then fact exceptionalSource "Der Beschluss wirkte für genau dieses Geschäft bei gleicher Zeitmarke schon vorher"
    atEffectiveMarkerBeforeAct else .top)]

structure Participation where
  member : String
  agreedOrCooperatedForSameBusiness : Evidence := .unknown
  affirmedRefusalForSameBusiness : Evidence := .unknown
  preventedFromLegalParticipationBeforeDanger : Evidence := .unknown
  deriving Repr

structure ParticipationFile where
  ref : Ref
  matter : String
  atTime : Tick
  rows : List Participation
  deriving Repr

def ParticipationFile.matches (f : ParticipationFile) (t : Transaction) (source : String) : Guard :=
  if f.ref == t.ref && f.matter == t.matter && f.atTime == t.atTime then .top
  else gap source "Mitwirkungsakte bezieht sich nicht auf genau dieses Geschäft und diesen Prüfzeitpunkt"

def ParticipationFile.forPerson (f : ParticipationFile) (who source : String) (answer : Participation → Guard) : Guard :=
  match f.rows.filter (·.member == who) with
  | [] => gap source "Mitwirkung oder Verhinderung dieses konkret geschäftsführungsbefugten Gesellschafters"
  | [p] =>
    if p.agreedOrCooperatedForSameBusiness == .yes && (p.affirmedRefusalForSameBusiness == .yes || p.preventedFromLegalParticipationBeforeDanger == .yes) then
      fact source "Rechtlich rechtzeitige Mitwirkung widerspricht den Gegenbelegen für denselben Gesellschafter und Vorgang" .disputed
    else answer p
  | _ => fact source "Mitwirkungsakte enthält mehrere nicht zusammengeführte Befunde für denselben Gesellschafter" .disputed

structure DangerReview where
  ref : Ref
  matter : String
  atTime : Tick
  dangerToCompanyOrEstateIfThisBusinessWaits : Evidence := .unknown
  immediateActionForThisBusinessWithinNecessity : Evidence := .unknown
  deriving Repr

def DangerReview.applies (r : DangerReview) (t : Transaction) (source : String) : Guard :=
  if r.ref != t.ref || r.matter != t.matter || r.atTime != t.atTime then gap source "Gefahrenfeststellung betrifft das konkrete Geschäft und seinen tatsächlichen Prüfzeitpunkt"
  else .all [
    fact source "Aufschub gerade dieses Geschäfts gefährdet die Gesellschaft oder ihr Vermögen" r.dangerToCompanyOrEstateIfThisBusinessWaits,
    fact source "Das konkret geprüfte sofortige Geschäft geht nicht über die rechtlich erforderliche Maßnahme hinaus"
      r.immediateActionForThisBusinessWithinNecessity]

def Transaction.jointlyAgreed (t : Transaction) (m : ManagementAt) (c : Company) (acts : ParticipationFile) (who : String) : Guard := .all [
  t.bound m c jointSource,acts.matches t jointSource,
  m.withManagers c .jointly jointSource (fun roster => .all [
    .check "Geschäft wird durch einen für dieses gemeinsame Handeln zuständigen Gesellschafter betrieben" (roster.contains who),
    .all (roster.map (fun admitted => acts.forPerson admitted jointSource fun row =>
      fact jointSource "Geschäftsführungsbefugter Gesellschafter hat rechtzeitig wirksam mitgewirkt" row.agreedOrCooperatedForSameBusiness))])]

def Transaction.managementSubject (t : Transaction) (m : ManagementAt) (c : Company) (authorization : Datum (Option Resolution))
    (sameMarkerAuthorization : Evidence) : Guard :=
  match t.kind with
  | .ordinary => t.ordinaryManagementScope m c
  | .extraordinary => authorization.checked "Beschluss aller Gesellschafter über das außergewöhnliche Geschäft" [exceptionalSource] fun
    | none => .bottom
    | some resolution => t.extraordinaryResolution m c resolution sameMarkerAuthorization
  | .constitution => .check "Eine Änderung der Gesellschaftsgrundlagen gehört nicht zur Geschäftsführung" false
  | .unknown => gap ordinarySource "Sachliche Einordnung des konkreten Geschäfts in den Geschäftsführungsbereich"
  | .disputed => fact ordinarySource "Einordnung als Geschäftsführung oder Grundlagengeschäft ist streitig" .disputed

def Transaction.urgentManagerAction (t : Transaction) (m : ManagementAt) (c : Company) (acts : ParticipationFile) (risk : DangerReview)
    (who : String) (authorization : Datum (Option Resolution) := .unknown) (sameMarkerAuthorization : Evidence := .unknown) : Guard := .all [
  t.managementSubject m c authorization sameMarkerAuthorization,acts.matches t managerDangerSource,risk.applies t managerDangerSource,
  m.withManagers c .jointly managerDangerSource (fun roster =>
    let others := roster.filter (· != who)
    .all [.check "Allein handelnde Person gehört gerade dem grundsätzlich gemeinsam zuständigen Geschäftsführungskreis an" (roster.contains who),
      .any (others.map (fun other => acts.forPerson other managerDangerSource fun p =>
        fact managerDangerSource "Ein konkret mitgeschäftsführender Gesellschafter konnte nicht rechtzeitig mitwirken" p.preventedFromLegalParticipationBeforeDanger)),
      .all (others.map (fun other => acts.forPerson other managerDangerSource fun p => .all [
        .deny (fact managerDangerSource "Ein mitgeschäftsführender Gesellschafter hat die Zustimmung tatsächlich verweigert" p.affirmedRefusalForSameBusiness),
        .any [fact managerDangerSource "Der andere Geschäftsführende hat zugestimmt" p.agreedOrCooperatedForSameBusiness,
          fact managerDangerSource "Die notwendige rechtzeitige Mitwirkung war rechtlich nicht möglich" p.preventedFromLegalParticipationBeforeDanger]]))])]

structure Objection where
  ref : Ref
  matter : String
  madeBy : String
  otherwiseActingManager : String
  reached : Occurrence
  legallyEffectiveAgainstThatBusiness : Evidence := .unknown
  beforeTheActAtSharedMarker : Evidence := .unknown
  deriving Repr

def Transaction.otherManagerMayObject (t : Transaction) (m : ManagementAt) (c : Company) (actor objector : String) : Guard := .all [
  t.bound m c objectionSource,
  m.withManagers c .individually objectionSource fun roster => .check "Zwei verschiedene in diesem Geschäft einzeln geschäftsführungsbefugte Mitglieder"
    (actor != objector && roster.contains actor && roster.contains objector)]

def Objection.mustLeaveBusinessUndone (o : Objection) (t : Transaction) (m : ManagementAt) (c : Company) : Guard := .all [
  t.otherManagerMayObject m c o.otherwiseActingManager o.madeBy,
  .check "Der Widerspruch richtet sich gerade gegen dieses Geschäft des konkret handelnden Gesellschafters"
    (o.ref == t.ref && o.matter == t.matter && !o.reached.name.isEmpty),
  o.reached.observed c.formation.asOf "Widerspruch ist rechtlich wirksam erklärt worden" [stopSource],
  chronology stopSource [c.formation.founded,o.reached],
  .check "Der wirksame Widerspruch liegt zeitlich vor oder beim für die Vornahme vorgesehenen Zeitpunkt" (o.reached.atTime ≤ t.atTime),
  (if o.reached.atTime == t.atTime then fact stopSource "Der Widerspruch war vor der Vornahme bei gleicher Zeitmarke bereits wirksam"
    o.beforeTheActAtSharedMarker else .top),
  fact stopSource "Wirksamer Widerspruch erfasst genau das konkrete Geschäft" o.legallyEffectiveAgainstThatBusiness]

def Transaction.allManagersPrevented (t : Transaction) (m : ManagementAt) (c : Company) (acts : ParticipationFile) : Guard :=
  let prevented := fun managers => Guard.all (managers.map (fun who => acts.forPerson who emergencySource fun p =>
    fact emergencySource "Dieser konkret geschäftsführungsbefugte Gesellschafter war bei der rechtzeitigen Mitwirkung rechtlich verhindert"
      p.preventedFromLegalParticipationBeforeDanger))
  .all [acts.matches t emergencySource,
    .any [m.withManagers c .jointly emergencySource prevented,m.withManagers c .individually emergencySource prevented]]

def Transaction.memberEmergencyPower (t : Transaction) (m : ManagementAt) (c : Company) (acts : ParticipationFile) (risk : DangerReview)
    (who : String) : Guard := .all [t.bound m c emergencySource,
  .check "Person ist tatsächlich Mitglied dieser Gesellschaft" (m.members.people.contains who),
  risk.applies t emergencySource,t.allManagersPrevented m c acts,
  match t.kind with
  | .ordinary | .extraordinary => .top
  | .constitution => .bottom
  | .unknown => gap emergencySource "Geschäft muss als echte Geschäftsführung und nicht als Änderung der Grundlagen feststehen"
  | .disputed => fact emergencySource "Geschäftsführungsgegenstand ist streitig" .disputed]

structure EmergencyExclusion where
  ref : Ref
  clause : String
  adopted : Occurrence
  wouldExcludeExactlyThatMemberPower : Evidence := .unknown
  deriving Repr

def EmergencyExclusion.invalid (r : EmergencyExclusion) (c : Company) (atTime : Tick) : Guard := .all [
  c.memberRulesApply atTime,
  .check "Verbotsklausel, Gesellschaft und verbindlicher Vereinbarungsvorgang sind bezeichnet"
    (r.ref == c.formation.ref && !r.clause.isEmpty && !r.adopted.name.isEmpty),
  r.adopted.observed atTime "Klausel zur Notgeschäftsführung wurde tatsächlich in diesem Gesellschaftsvertrag vereinbart" [mandatoryEmergencySource],
  chronology mandatoryEmergencySource [c.formation.founded,r.adopted],
  fact mandatoryEmergencySource "Klausel schließt gerade die gesetzlich eingeräumte Notgeschäftsführungsbefugnis aus"
    r.wouldExcludeExactlyThatMemberPower]

end GermanLegalLean.BGB.PartnershipManagement
