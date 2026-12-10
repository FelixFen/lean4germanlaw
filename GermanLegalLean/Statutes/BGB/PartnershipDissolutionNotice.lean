import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds
import GermanLegalLean.Statutes.BGB.Receipt

namespace GermanLegalLean.BGB.PartnershipDissolutionNotice

open PartnershipFormationAndSeat (Company Ref followsOrSameEvent)
open PartnershipDissolutionGrounds (CompanyEvent EstablishedGround Termination)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev permissionSource := "bgb.731.1.1.terminate-the-company-at-any-time-for-important-cause"
abbrev misconductSource := "bgb.731.1.2.intentional-or-grossly-negligent-breach-of-an-essential-duty"
abbrev impossibilitySource := "bgb.731.1.2.impossibility-of-performing-an-essential-partners-duty"
abbrev mandatorySource := "bgb.731.2.1.invalidity-of-agreements-excluding-or-unlawfully-restricting-termination"

structure CauseKey where
  company : Ref
  memberSeekingTermination : String
  occurrence : String
  assessmentAt : Tick
  deriving BEq, Repr

structure ContractDuty where
  company : Ref
  otherPartner : String
  clause : String
  essentialDuty : String
  wasEssentialContractualDutyOfThisOtherPartner : Evidence := .unknown
  actualMembershipAtIncident : Evidence := .unknown
  deriving Repr

structure DutyIncident where
  event : CompanyEvent
  duty : ContractDuty
  concernsThePreciselyIdentifiedDuty : Evidence := .unknown
  deriving Repr

def DutyIncident.matches (r : DutyIncident) (c : Company) (key : CauseKey) (source : String) : Guard := .all [
  r.event.appliesAt c source "Konkreter Vorgang der Vertragsverpflichtung",
  .check "Wesentliche Vertragsbestimmung, konkret geschuldete Pflicht und anderer Gesellschafter sind bestimmt"
    (r.event.occurrence.name == key.occurrence && r.duty.company == key.company &&
      !r.duty.otherPartner.isEmpty && r.duty.otherPartner != key.memberSeekingTermination &&
      !r.duty.essentialDuty.isEmpty && !r.duty.clause.isEmpty),
  .check "Ereignis liegt bis zum maßgeblichen Zeitpunkt der Kündigungsbeurteilung vor" (r.event.occurrence.atTime ≤ key.assessmentAt),
  fact source "Die wesentliche Pflicht oblag dem anderen Gesellschafter aus diesem Vertrag" r.duty.wasEssentialContractualDutyOfThisOtherPartner,
  fact source "Die konkrete andere Person war am Ereignis Gesellschafter" r.duty.actualMembershipAtIncident,
  fact source "Der ermittelte Vorgang betrifft genau die im Vertrag bezeichnete wesentliche Verpflichtung" r.concernsThePreciselyIdentifiedDuty]

inductive Fault where
  | intentional | grossNegligence | lesser | absent | unknown | disputed
  deriving BEq, Repr

def Fault.qualifies (f : Fault) : Guard := fact misconductSource
  "Die konkrete Verletzung ist rechtlich als vorsätzlich oder grob fahrlässig beurteilt" (match f with
    | .intentional | .grossNegligence => .yes
    | .lesser | .absent => .no
    | .unknown => .unknown
    | .disputed => .disputed)

inductive Reason where
  | wrongfulBreach (incident : DutyIncident) (actualBreach : Evidence) (fault : Fault)
  | dutyImpossible (incident : DutyIncident) (performanceHasBecomeImpossible : Evidence)
  | anotherImportantGround (event : CompanyEvent) (description : String) (legalSignificance : Evidence)
  deriving Repr

def Reason.event : Reason → CompanyEvent
  | .wrongfulBreach incident _ _ | .dutyImpossible incident _ => incident.event
  | .anotherImportantGround event _ _ => event

def Reason.support (r : Reason) (c : Company) (key : CauseKey) : Guard :=
  match r with
  | .wrongfulBreach incident breach culpability => .all [incident.matches c key misconductSource,
      fact misconductSource "Der andere Gesellschafter hat genau diese wesentliche Pflicht tatsächlich verletzt" breach,
      culpability.qualifies]
  | .dutyImpossible incident impossible => .all [incident.matches c key impossibilitySource,
      fact impossibilitySource "Die Erfüllung genau dieser wesentlichen Verpflichtung ist unmöglich geworden" impossible]
  | .anotherImportantGround event description significance => .all [
      event.appliesAt c permissionSource "Konkret dargelegter anderer wichtiger Grund",
      .check "Der andere Grund ist für die konkrete Prüfung bestimmt und eingetreten"
        (event.occurrence.name == key.occurrence && !description.isEmpty && event.occurrence.atTime ≤ key.assessmentAt),
      fact permissionSource "Der individuelle andere Grund ist für diese Gesellschaft als wichtiger Grund rechtlich beurteilt" significance]

structure Permission where
  key : CauseKey
  reason : Reason
  membershipAtAssessment : Evidence := .unknown
  inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable : Evidence := .unknown
  deriving Repr

def Permission.qualifiedGround (p : Permission) (c : Company) : Guard := .all [
  c.canHoldRightsAndDebts p.key.assessmentAt,
  .check "Gesellschaft, konkret kündigender Gesellschafter und Anlass sind bestimmt"
    (p.key.company == c.formation.ref && !p.key.memberSeekingTermination.isEmpty && !p.key.occurrence.isEmpty),
  p.reason.support c p.key]

def Permission.mayTerminate (p : Permission) (c : Company) : Guard := .all [
  p.qualifiedGround c,
  fact permissionSource "Die kündigende Person ist bei der konkret beurteilten Kündigung noch Gesellschafter" p.membershipAtAssessment,
  fact permissionSource "Die Abwägung der konkret betroffenen Interessen und milderen Mittel ergibt, dass die Fortsetzung der ganzen Gesellschaft unzumutbar ist"
    p.inAllTheCircumstancesContinuationOfTheCompanyIsUnreasonable]

inductive Access where
  | assessed (legallyReceivedByTheCompanyInThisCase : Evidence)
  | withinCheckedAbsence (file : Receipt.Case) (recipientLegallyReceivesForThisCompany : Evidence)
  deriving Repr

structure AccessTimeReview where
  company : Ref
  declaration : String
  reason : String
  receipt : Occurrence
  legalImportanceStillAllowsThisSpecificTerminationAtReceipt : Evidence := .unknown
  relevantMembershipAtAccessOrUnchangedLegalEffectDespiteAChange : Evidence := .unknown
  deriving Repr

structure Invocation where
  ref : Ref
  fromPartner : String
  declaration : String
  issued : Occurrence
  received : Occurrence
  recipient : String
  access : Access
  issuedAfterGroundAtSharedTime : Evidence := .unknown
  receivedAfterIssueAtSharedTime : Evidence := .unknown
  actuallyAimedToDissolveEntireCompany : Evidence := .unknown
  independentlyValidDeclarationAsideFromTheImportantCause : Evidence := .unknown
  importantCauseAtReceivedDeclaration : Datum AccessTimeReview := .unknown
  deriving Repr

def Invocation.accessed (r : Invocation) (c : Company) : Guard := .all [
  c.canHoldRightsAndDebts r.received.atTime,
  .check "Die Erklärung, ihr tatsächliches Empfangsereignis und Empfänger sind genau dieser Gesellschaft zugeordnet"
    (r.ref == c.formation.ref && !r.declaration.isEmpty && !r.recipient.isEmpty && !r.received.name.isEmpty),
  r.received.observed c.formation.asOf "Konkretes Empfangsereignis der Auflösungskündigung" [permissionSource],
  match r.access with
  | .assessed operative => fact permissionSource "Der rechtliche Zugang dieser Erklärung bei der Gesellschaft ist konkret beurteilt" operative
  | .withinCheckedAbsence file competent => .all [
    .check "Die §§ 130–131-Akte betrifft diese Erklärung, diesen Empfänger sowie den tatsächlichen Abgabe- und Prüfzeitpunkt"
      (file.declaration == r.declaration && file.addressee == r.recipient && file.madeAt == r.issued.atTime && file.asOf == c.formation.asOf),
    fact permissionSource "Die Empfangsrolle des bezeichneten Adressaten ist für diese Gesellschaft konkret rechtlich zugeordnet"
      competent,
    file.firstAccessGuard r.received.atTime]]

def Invocation.importantCauseRemainsRelevant (r : Invocation) (p : Permission) : Guard :=
  let sameOccurrence := r.issued.name == r.received.name && r.issued.atTime == r.received.atTime
  match r.importantCauseAtReceivedDeclaration with
  | .unknown => if sameOccurrence then .top else gap permissionSource
      "Rechtliche Fortwirkung des wichtigen Grunds und Kündigerstellung bis zum tatsächlichen rechtlichen Zugang"
  | .disputed => fact permissionSource "Die rechtliche Bedeutung des wichtigen Grundes bei Zugang ist streitig" .disputed
  | .found review =>
    if review.company != r.ref || review.declaration != r.declaration || review.reason != p.key.occurrence ||
       review.receipt.name != r.received.name || review.receipt.atTime != r.received.atTime then
      gap permissionSource "Späterer Rechtsbefund ist nicht exakt dem maßgeblichen wichtigen Grund und Empfangsvorgang zugeordnet"
    else if sameOccurrence && (review.legalImportanceStillAllowsThisSpecificTerminationAtReceipt == .no ||
        review.relevantMembershipAtAccessOrUnchangedLegalEffectDespiteAChange == .no) then
      fact permissionSource "Zur Bedeutung des Kündigungsgrunds oder zur Stellung des Kündigenden beim identischen Abgabe- und Zugangsvorgang bestehen gegensätzliche Belege" .disputed
    else .all [
      fact permissionSource "Der genau bezeichnete wichtige Grund trägt rechtlich auch im tatsächlichen Zugangszeitpunkt die Wirkung dieser Kündigung"
        review.legalImportanceStillAllowsThisSpecificTerminationAtReceipt,
      fact permissionSource "Für diese Erklärung trägt die Gesellschafterstellung im Zugangszeitpunkt oder die rechtliche Unschädlichkeit einer dazwischenliegenden Änderung"
        review.relevantMembershipAtAccessOrUnchangedLegalEffectDespiteAChange]

def Invocation.dissolves (r : Invocation) (c : Company) (p : Permission) : Guard := .all [
  p.mayTerminate c,r.accessed c,r.importantCauseRemainsRelevant p,
  .check "Beurteilung von Anlass und Kündiger ist dieser konkreten Gesellschaftserklärung ab dem Abgabezeitpunkt zugeordnet"
    (r.ref == p.key.company && r.fromPartner == p.key.memberSeekingTermination && p.key.assessmentAt == r.issued.atTime),
  r.issued.observed c.formation.asOf "Abgabe der Auflösungskündigung" [permissionSource],
  chronology permissionSource [c.formation.founded,p.reason.event.occurrence,r.issued,r.received],
  ordered permissionSource "Anlass bestand bei Abgabe der Kündigung" p.reason.event.occurrence r.issued r.issuedAfterGroundAtSharedTime,
  followsOrSameEvent permissionSource "Zugang ist bei der Abgabe oder danach eingetreten" r.issued r.received r.receivedAfterIssueAtSharedTime,
  fact permissionSource "Die abgegebene Erklärung betrifft die Auflösung der ganzen Gesellschaft" r.actuallyAimedToDissolveEntireCompany,
  fact permissionSource "Die tatsächlich abgegebene, zugegangene Erklärung erfüllt die übrigen Voraussetzungen zu Wirksamkeit, Form und Zuordnung"
    r.independentlyValidDeclarationAsideFromTheImportantCause]

def Invocation.ground (r : Invocation) (c : Company) (p : Permission) : EstablishedGround :=
  let result : CompanyEvent := ⟨r.ref,r.received,.unknown⟩
  let term : Termination := ⟨result,r.declaration,r.fromPartner,.entireCompany,.yes⟩
  ⟨result.key .termination,.all [r.dissolves c p, term.effective c]⟩

inductive RestrictionKind where
  | exclusion | noticePeriod | furtherRestriction
  deriving Repr

structure Restriction where
  ref : Ref
  clause : String
  agreed : Occurrence
  kind : RestrictionKind
  actualContractualAgreement : Evidence := .unknown
  specificallyLimitsTheRightUnderSection731 : Evidence := .unknown
  violatesSection731InThisForm : Evidence := .unknown
  agreedAtFoundationOrInThisCaseLater : Evidence := .unknown
  deriving Repr

def Restriction.invalid (r : Restriction) (c : Company) : Guard := .all [
  c.canHoldRightsAndDebts r.agreed.atTime,
  .check "Die Klausel und ihr Vereinbarungsvorgang sind gerade dieser Gesellschaft zugeordnet"
    (r.ref == c.formation.ref && !r.clause.isEmpty && !r.agreed.name.isEmpty),
  r.agreed.observed c.formation.asOf "Die behauptete Klausel ist in dieser Gesellschaftsvereinbarung festgestellt" [mandatorySource],
  followsOrSameEvent mandatorySource "Die Klausel gehört zum Gesellschaftsvertrag" c.formation.founded r.agreed r.agreedAtFoundationOrInThisCaseLater,
  fact mandatorySource "Gerade diese einschränkende Vereinbarung ist im Gesellschaftsvertrag getroffen" r.actualContractualAgreement,
  fact mandatorySource "Die Klausel betrifft gerade das Recht auf sofortige Kündigung der ganzen Gesellschaft unter § 731 BGB"
    r.specificallyLimitsTheRightUnderSection731,
  match r.kind with
  | .exclusion | .noticePeriod => .top
  | .furtherRestriction => fact mandatorySource "Die konkrete weitere Beschränkung widerspricht dem gesetzlichen Kündigungsrecht"
      r.violatesSection731InThisForm]

end GermanLegalLean.BGB.PartnershipDissolutionNotice
