import GermanLegalLean.Statutes.BGB.PartnershipManagement
import GermanLegalLean.Statutes.BGB.MandateEnding

namespace GermanLegalLean.BGB.PartnershipManagementExit

open PartnershipFormationAndSeat PartnershipManagement
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev deprivationSource := "bgb.715.5.1.other-members-may-deprive-manager-for-important-ground"
abbrev grossViolationSource := "bgb.715.5.2.serious-breach-as-important-ground"
abbrev inabilitySource := "bgb.715.5.2.inability-as-important-ground"
abbrev resignationSource := "bgb.715.6.1.manager-may-resign-for-important-ground"
abbrev resignationTimingSource := "bgb.715.6.2.resignation-timing-under-section-671-2"
abbrev resignationDamageSource := "bgb.715.6.2.damages-for-untimely-resignation-under-section-671-2"
abbrev resignationWaiverSource := "bgb.715.6.2.important-ground-survives-waiver-under-section-671-3"

inductive AuthorityRole where | management | externalRepresentation
  deriving BEq, Repr

inductive AuthoritySlice where
  | whole | limited (scope : String)
  deriving BEq, Repr

def AuthoritySlice.identified : AuthoritySlice → Bool
  | .whole => true
  | .limited scope => !scope.isEmpty

inductive GroundKind where | grossBreach | inability | other
  deriving BEq, Repr

def GroundKind.source (k : GroundKind) (base : String) : String := match k with
  | .grossBreach => grossViolationSource
  | .inability => inabilitySource
  | .other => base

structure ImportantGround where
  ref : Ref
  addressedRole : AuthorityRole
  affected : String
  forMeasure : String
  subject : String
  assessedAt : Tick
  kind : GroundKind
  materiallyQualifiesForSpecificMeasure : Evidence := .unknown
  deriving Repr

def ImportantGround.supports (p : ImportantGround) (c : Company) (affected measure : String) (scope : AuthorityRole)
    (atTime : Tick) (source : String) : Guard :=
  if p.ref != c.formation.ref || p.addressedRole != scope || p.affected != affected || p.forMeasure != measure || p.assessedAt != atTime then
    gap source "Wichtiger Grund ist rechtlich für diese Person, die konkrete Befugnis und genau diese Maßnahme zu beurteilen"
  else .all [
    .check "Tatsächlicher rechtlich beurteilter Grund ist konkret bezeichnet" !p.subject.isEmpty,
    fact (p.kind.source source) (match p.kind with
      | .grossBreach => "Für die konkrete Maßnahme rechtlich erhebliche grobe Pflichtverletzung liegt vor"
      | .inability => "Rechtlich erhebliche Unfähigkeit zur ordnungsgemäßen Ausübung der konkret geprüften Tätigkeit liegt vor"
      | .other => "Der bezeichnete andere wichtige Grund trägt rechtlich gerade die konkret geprüfte Maßnahme")
      p.materiallyQualifiesForSpecificMeasure]

structure Deprivation where
  ref : Ref
  subject : String
  id : String
  role : AuthorityRole
  slice : AuthoritySlice
  resolution : Resolution
  ground : ImportantGround
  operative : Occurrence
  previouslyHoldsAuthorityInThisScope : Evidence := .unknown
  relatesProportionatelyToThisAuthority : Evidence := .unknown
  resolutionBecomesEffectiveInThisEvent : Evidence := .unknown
  afterResolutionAtSharedMarker : Evidence := .unknown
  deriving Repr

def Deprivation.effect (d : Deprivation) (c : Company) (role : AuthorityRole) (source : String) : Guard := .all [
  (if role == .externalRepresentation then c.canHoldRightsAndDebts d.operative.atTime else c.memberRulesApply d.operative.atTime),
  .check "Wirksamer Entzug ist genau der Gesellschaft, Gesellschaftsfunktion und dem bezeichneten ganzen oder teilweisen Bereich zugeordnet"
    (d.ref == c.formation.ref && d.role == role && !d.subject.isEmpty && !d.id.isEmpty && !d.operative.name.isEmpty && d.slice.identified &&
      d.resolution.ref == d.ref && d.resolution.motion == d.id),
  d.resolution.allRequiredMembersAgreed c (.otherMembers d.subject) source,
  d.ground.supports c d.subject d.id role d.operative.atTime source,
  d.operative.observed c.formation.asOf "Zeitpunkt des tatsächlichen rechtlich wirksamen Entzugs ist festgestellt" [source],
  chronology source [c.formation.founded,d.operative,d.resolution.adopted],
  followsOrSameEvent source "Wirksamer Entzug folgt dem konkret zugeordneten Beschluss der anderen Gesellschafter"
    d.resolution.adopted d.operative d.afterResolutionAtSharedMarker,
  fact source "Die entzogene Befugnis hat dem Gesellschafter für genau diesen Umfang vor der Maßnahme tatsächlich zugestanden"
    d.previouslyHoldsAuthorityInThisScope,
  fact source "Maßnahme ist für die betroffene Befugnis vollständig oder gegenständlich passend und rechtlich verhältnismäßig beschränkt"
    d.relatesProportionatelyToThisAuthority,
  fact source "Der konkret gefasste Beschluss wurde gerade durch dieses Ereignis rechtlich wirksam"
    d.resolutionBecomesEffectiveInThisEvent]

def Deprivation.managementRemoved (d : Deprivation) (c : Company) : Guard :=
  d.effect c .management deprivationSource

structure Resignation where
  ref : Ref
  member : String
  noticeId : String
  slice : AuthoritySlice
  declared : Occurrence
  received : Occurrence
  ground : ImportantGround
  previouslyManagingInThisScope : Evidence := .unknown
  legallyEffectiveReceiptForSociety : Evidence := .unknown
  makesNecessaryTimeToArrangeSubstitute : Evidence := .unknown
  preciselyThisTimingHasImportantGround : Evidence := .unknown
  earlierWaiverOfResignation : Evidence := .unknown
  declarationBeforeReceiptAtSharedMarker : Evidence := .unknown
  deriving Repr

def Resignation.canEndManagement (r : Resignation) (c : Company) (members : Members) : Guard := .all [
  members.matches c.formation r.received.atTime resignationSource,
  .check "Kündigung, Mitglied, Gesellschaft und gekündigter Umfang der Geschäftsführung sind konkret bezeichnet"
    (r.ref == c.formation.ref && members.people.contains r.member && !r.noticeId.isEmpty &&
      !r.declared.name.isEmpty && !r.received.name.isEmpty && r.slice.identified),
  r.declared.observed c.formation.asOf "Eigene Kündigung der Geschäftsführung ist tatsächlich erklärt" [resignationSource],
  r.received.observed c.formation.asOf "Kündigungserklärung ist der Gesellschaft rechtlich wirksam zugegangen" [resignationSource],
  chronology resignationSource [c.formation.founded,r.declared,r.received],
  followsOrSameEvent resignationSource "Der wirksame Zugang gehört zu dieser tatsächlich abgegebenen Kündigung"
    r.declared r.received r.declarationBeforeReceiptAtSharedMarker,
  fact resignationSource "Kündigender war in genau diesem Umfang bis dahin geschäftsführungsbefugt"
    r.previouslyManagingInThisScope,
  fact resignationSource "Erklärung ist der Gesellschaft als Kündigung gerade dieser Geschäftsführungsbefugnis rechtlich zugegangen"
    r.legallyEffectiveReceiptForSociety,
  r.ground.supports c r.member r.noticeId .management r.received.atTime resignationSource]

def Resignation.permittedTiming (r : Resignation) (c : Company) (members : Members) : Guard := .all [
  r.canEndManagement c members,
  .any [.fact "Der Gesellschaft bleibt bei dieser Kündigung Gelegenheit zur anderweitigen Fürsorge"
          r.makesNecessaryTimeToArrangeSubstitute [resignationTimingSource,MandateEnding.timingSource],
        .fact "Ein wichtiger Grund trägt gerade die Kündigung zu diesem sonst unzeitigen Zeitpunkt"
          r.preciselyThisTimingHasImportantGround [resignationTimingSource,MandateEnding.timingExceptionSource]]]

def Resignation.operativeDespiteWaiver (r : Resignation) (c : Company) (members : Members) : Guard := .all [
  r.canEndManagement c members,
  .fact "Ein früher erklärter Kündigungsverzicht betrifft gerade das nun ausgeübte Kündigungsrecht"
    r.earlierWaiverOfResignation [resignationWaiverSource,MandateEnding.waiverSource]]

structure UntimelyDamage where
  ref : Ref
  resignation : String
  loss : String
  harmObserved : Occurrence
  causedByTheConcreteTimingOfThisResignation : Evidence := .unknown
  afterReceiptAtSharedMarker : Evidence := .unknown
  deriving Repr

def UntimelyDamage.owed (d : UntimelyDamage) (r : Resignation) (c : Company) (members : Members) : Guard := .all [
  r.canEndManagement c members,
  .check "Erfasster Schaden betrifft die Gesellschaft und die tatsächlich ausgeübte Kündigung genau dieser Geschäftsführungsbefugnis"
    (d.ref == r.ref && d.resignation == r.noticeId && !d.loss.isEmpty && !d.harmObserved.name.isEmpty),
  d.harmObserved.observed c.formation.asOf "Die Gesellschaft hat den genau bezeichneten Schaden tatsächlich erlitten" [resignationDamageSource],
  chronology resignationDamageSource [c.formation.founded,r.declared,r.received,d.harmObserved],
  ordered resignationDamageSource "Der konkrete Schaden tritt infolge der nachgewiesenen Kündigung ein"
    r.received d.harmObserved d.afterReceiptAtSharedMarker,
  .deny (.fact "Die Gesellschaft konnte bei dieser Kündigung rechtzeitig anderweitig Vorsorge treffen"
    r.makesNecessaryTimeToArrangeSubstitute [resignationDamageSource,MandateEnding.timingSource]),
  .deny (.fact "Für diesen unzeitigen Zeitpunkt bestand ein wichtiger Grund"
    r.preciselyThisTimingHasImportantGround [resignationDamageSource,MandateEnding.timingExceptionSource]),
  .fact "Der eingetretene konkrete Schaden beruht gerade auf der Kündigung zur Unzeit"
    d.causedByTheConcreteTimingOfThisResignation [resignationDamageSource,MandateEnding.untimelyDamageSource]]

end GermanLegalLean.BGB.PartnershipManagementExit
