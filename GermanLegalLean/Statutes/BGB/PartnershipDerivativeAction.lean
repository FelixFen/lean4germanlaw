import GermanLegalLean.Statutes.BGB.PartnershipManagement

namespace GermanLegalLean.BGB.PartnershipDerivativeAction

open PartnershipFormationAndSeat PartnershipManagement
open PaidBusinessManagement (fact gap chronology ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev memberClaimSource := "bgb.715b.1.1.member-claim-prosecution-in-own-name-for-society"
abbrev thirdClaimSource := "bgb.715b.1.2.claim-against-third-party-aware-of-or-involved-in-omission"
abbrev mandatoryActionSource := "bgb.715b.2.1.contractual-exclusion-or-restriction-invalid"
abbrev notifyFilingSource := "bgb.715b.3.1.plaintiff-must-promptly-inform-society-of-filing"
abbrev notifyProgressSource := "bgb.715b.3.1.plaintiff-must-promptly-inform-society-of-status"
abbrev notifyCourtSource := "bgb.715b.3.2.plaintiff-must-inform-court-that-society-was-notified"
abbrev courtEncouragesSource := "bgb.715b.3.3.court-must-encourage-prompt-notification"
abbrev finalJudgmentSource := "bgb.715b.4.1.final-judgment-on-claim-binding-for-and-against-society"

inductive Defendant where
  | member (person : String) (claimArisesFromThisPartnership : Evidence)
  | thirdParty (person : String) (participantOrKnewOfOmission : Datum (Evidence × Evidence))
  deriving Repr

def Defendant.identity : Defendant → String
  | .member who _ | .thirdParty who _ => who

def Defendant.source : Defendant → String
  | .member .. => memberClaimSource
  | .thirdParty .. => thirdClaimSource

structure UnderlyingClaim where
  ref : Ref
  claimId : String
  defendant : Defendant
  preciselyExistsAndBelongsToSociety : Evidence := .unknown
  deriving Repr

structure Omission where
  ref : Ref
  claim : String
  managingMember : String
  remainsRecognizableIn : Occurrence
  responsibleAtOmission : ManagementAt
  personWasLegallyChargedToPursueThisClaim : Evidence := .unknown
  failedToPursueInBreachOfDuty : Evidence := .unknown
  attributableOmissionAffectsKnownDefendantPosition : Evidence := .unknown
  deriving Repr

structure ActionPower where
  evaluated : Tick
  wouldActAsPlaintiff : String
  claim : UnderlyingClaim
  members : Members
  failure : Omission
  privateEnforcementOnBehalfOfSociety : Evidence := .unknown
  omissionPrecedesSuitAtSharedMarker : Evidence := .unknown
  deriving Repr

def ActionPower.assigned (r : ActionPower) (c : Company) : Guard :=
  let source := r.claim.defendant.source
  .all [c.canHoldRightsAndDebts r.evaluated,r.members.matches c.formation r.evaluated source,
    .check "Mitglied, konkrete Gesellschaftsforderung und anderer Gegner sind genau dem bezeichneten Verfahren zugeordnet"
      (r.claim.ref == c.formation.ref && !r.claim.claimId.isEmpty && r.members.people.contains r.wouldActAsPlaintiff &&
      !r.claim.defendant.identity.isEmpty && r.claim.defendant.identity != r.wouldActAsPlaintiff && r.claim.defendant.identity != r.claim.ref.company),
    fact source "Die zu klagende Person ist nicht Rechtsinhaberin der Gesellschaftsforderung, sondern verfolgt sie im eigenen Namen für die Gesellschaft"
      r.privateEnforcementOnBehalfOfSociety,
    fact source "Der konkret eingeklagte Anspruch der Gesellschaft gegen den bezeichneten Gegner ist rechtlich festgestellt"
      r.claim.preciselyExistsAndBelongsToSociety]

def ActionPower.hasOmission (r : ActionPower) (c : Company) : Guard :=
  let source := r.claim.defendant.source
  if r.failure.ref == c.formation.ref && r.failure.claim == r.claim.claimId && r.failure.remainsRecognizableIn.established == .yes &&
      r.failure.remainsRecognizableIn.atTime < c.formation.founded.atTime then
    fact source "Die behauptete tatsächliche Nichtverfolgung einer Gesellschaftsforderung liegt vor Gründung genau dieser Gesellschaft" .disputed
  else .all [.check "Pflichtwidriges Unterlassen und zur Rechtsverfolgung berufener Geschäftsführer beziehen sich auf genau diesen Anspruch"
      (r.failure.ref == r.claim.ref && r.failure.claim == r.claim.claimId && !r.failure.managingMember.isEmpty &&
        !r.failure.remainsRecognizableIn.name.isEmpty && r.failure.responsibleAtOmission.asAt == r.failure.remainsRecognizableIn.atTime),
    r.failure.responsibleAtOmission.manager c r.failure.managingMember source,
    r.failure.remainsRecognizableIn.observed r.evaluated "Konkret rechtlich erhebliche Nichtverfolgung ist festgestellt" [source],
    chronology source [c.formation.founded,r.failure.remainsRecognizableIn],
    (if r.failure.remainsRecognizableIn.atTime == r.evaluated then
      fact source "Das rechtlich erhebliche Unterlassen war im beurteilten Moment bei gleicher Zeitmarke schon eingetreten"
        r.omissionPrecedesSuitAtSharedMarker else .top),
    fact source "Bezeichneter geschäftsführungsbefugter Gesellschafter war zur Verfolgung genau dieses Anspruchs rechtlich berufen"
      r.failure.personWasLegallyChargedToPursueThisClaim,
    fact source "Genau dieser Geschäftsführende hat die Verfolgung des konkret fälligen Anspruchs pflichtwidrig unterlassen"
      r.failure.failedToPursueInBreachOfDuty]

def ActionPower.mayPursue (r : ActionPower) (c : Company) : Guard := .all [r.assigned c,r.hasOmission c,
  match r.claim.defendant with
  | .member who fromSociety => .all [
    .check "Der konkret beklagte Anspruch richtet sich gegen einen anderen Gesellschafter" (r.members.people.contains who),
    fact memberClaimSource "Der bestimmte Anspruch gegen diesen anderen Gesellschafter beruht auf dem konkreten Gesellschaftsverhältnis" fromSociety]
  | .thirdParty who touched => .all [
    .check "Die konkret beklagte Person ist Dritte gegenüber dieser Gesellschaft" (!r.members.people.contains who),
    fact thirdClaimSource "Mitwirkung oder Kenntnis betrifft das pflichtwidrige Unterlassen gerade zur Durchsetzung dieser Gesellschaftsforderung"
      r.failure.attributableOmissionAffectsKnownDefendantPosition,
    touched.checked "Mitwirkung bei oder Kenntnis von der konkret pflichtwidrig unterbliebenen Verfolgung" [thirdClaimSource] fun (joined,knew) =>
      .any [fact thirdClaimSource "Der konkret beklagte Dritte wirkte an dem pflichtwidrigen Unterlassen mit" joined,
        fact thirdClaimSource "Der konkret beklagte Dritte kannte das pflichtwidrige Unterlassen" knew]]]

structure ContractRestriction where
  ref : Ref
  agreement : Occurrence
  clauseId : String
  cutsOffOrImpermissiblyRestrictsStatutoryAction : Evidence := .unknown
  survivedAsLegallyContestedAtEvaluation : Evidence := .unknown
  deriving Repr

def ContractRestriction.invalid (w : ContractRestriction) (c : Company) (atTime : Tick) : Guard := .all [
  c.canHoldRightsAndDebts atTime,
  .check "Klausel zum gesetzlichen Klagerecht betrifft denselben Gesellschaftsvertrag" (w.ref == c.formation.ref &&
    !w.clauseId.isEmpty && !w.agreement.name.isEmpty),
  w.agreement.observed atTime "Konkret angegriffene gesellschaftsvertragliche Abrede wurde tatsächlich getroffen" [mandatoryActionSource],
  chronology mandatoryActionSource [c.formation.founded,w.agreement],
  fact mandatoryActionSource "Die konkrete Klausel schließt das gesetzliche Klagerecht aus oder beschränkt es rechtswidrig"
    w.cutsOffOrImpermissiblyRestrictsStatutoryAction,
  fact mandatoryActionSource "Gerade diese Klausel wird für das betrachtete Gesellschaftsverhältnis als rechtlich einschlägig behauptet"
    w.survivedAsLegallyContestedAtEvaluation]

structure FiledSuit where
  power : ActionPower
  court : String
  file : String
  filed : Occurrence
  broughtThisClaimInOwnNameForSociety : Evidence := .unknown
  deriving Repr

def FiledSuit.filingEstablished (w : FiledSuit) (c : Company) (source : String) : Guard :=
  let omission := w.power.failure
  let related := if omission.ref == w.power.claim.ref && omission.claim == w.power.claim.claimId &&
      omission.failedToPursueInBreachOfDuty == .yes then [omission.remainsRecognizableIn] else []
  .all [c.canHoldRightsAndDebts w.filed.atTime,w.power.members.matches c.formation w.filed.atTime source,
  .check "Tatsächlich erhobene Klage ist Gericht, Akte, Mitglied und bezeichnetem Anspruch zugeordnet"
    (w.power.claim.ref == c.formation.ref && w.power.evaluated == w.filed.atTime && !w.court.isEmpty && !w.file.isEmpty &&
      !w.filed.name.isEmpty && !w.power.claim.claimId.isEmpty && w.power.members.people.contains w.power.wouldActAsPlaintiff),
  w.filed.observed c.formation.asOf "Klage über genau diesen bezeichneten Anspruch wurde tatsächlich erhoben" [source],
  chronology source (c.formation.founded :: w.filed :: related),
  fact source "Klage ist tatsächlich im eigenen Namen des Gesellschafters über genau diesen Anspruch der Gesellschaft erhoben worden"
    w.broughtThisClaimInOwnNameForSociety]

def FiledSuit.mayBePursued (w : FiledSuit) (c : Company) : Guard := .all [
  w.filingEstablished c w.power.claim.defendant.source,w.power.mayPursue c]

def FiledSuit.owesFilingNotice (w : FiledSuit) (c : Company) : Guard :=
  w.filingEstablished c notifyFilingSource

structure ProceduralStatus where
  file : String
  claim : String
  identifiedUpdate : Occurrence
  legallyRelevantStatusOfLawsuit : Evidence := .unknown
  afterFilingAtSharedMarker : Evidence := .unknown
  deriving Repr

def FiledSuit.owesStatusNotice (w : FiledSuit) (c : Company) (p : ProceduralStatus) : Guard := .all [
  w.filingEstablished c notifyProgressSource,
  .check "Tatsächliche Lage des Rechtsstreits ist genau dem bezeichneten Verfahren und Anspruch zugeordnet"
    (p.file == w.file && p.claim == w.power.claim.claimId && !p.identifiedUpdate.name.isEmpty),
  p.identifiedUpdate.observed c.formation.asOf "Konkrete rechtlich erhebliche Prozesslage ist festgestellt" [notifyProgressSource],
  chronology notifyProgressSource [c.formation.founded,w.filed,p.identifiedUpdate],
  followsOrSameEvent notifyProgressSource "Die mitteilungspflichtige Prozesslage ist nach oder bei Klageerhebung eingetreten"
    w.filed p.identifiedUpdate p.afterFilingAtSharedMarker,
  fact notifyProgressSource "Mitteilungspflicht betrifft die konkret ermittelte rechtlich maßgebliche Lage dieses Prozesses"
    p.legallyRelevantStatusOfLawsuit]

inductive NoticeTopic where | filed | status (s : ProceduralStatus)
  deriving Repr

structure SocietyNotice where
  file : String
  claim : String
  deliveredBy : String
  reachedSociety : String
  received : Occurrence
  topic : NoticeTopic
  legallyInformsAboutThisTopic : Evidence := .unknown
  legallyPromptForThisTopic : Evidence := .unknown
  afterTriggerAtSharedMarker : Evidence := .unknown
  deriving Repr

def SocietyNotice.delivered (n : SocietyNotice) (w : FiledSuit) (c : Company) : Guard :=
  let (trigger,source,scope) := match n.topic with
    | .filed => (w.filed,notifyFilingSource,w.owesFilingNotice c)
    | .status status => (status.identifiedUpdate,notifyProgressSource,w.owesStatusNotice c status)
  .all [scope,
    .check "Mitteilung betrifft denselben Anspruch, die konkrete Klage, den klagenden Gesellschafter und die benachrichtigte Gesellschaft"
      (n.file == w.file && n.claim == w.power.claim.claimId && n.deliveredBy == w.power.wouldActAsPlaintiff &&
        n.reachedSociety == c.formation.ref.company && !n.received.name.isEmpty),
    n.received.observed c.formation.asOf "Gesellschaft erhielt die konkrete Mitteilung" [source],
    chronology source [c.formation.founded,w.filed,trigger,n.received],
    followsOrSameEvent source "Mitteilung ist nach dem für ihren konkreten Inhalt tatsächlich maßgeblichen Ereignis zugegangen"
      trigger n.received n.afterTriggerAtSharedMarker,
    fact source "Nachgewiesene Mitteilung informiert die Gesellschaft rechtlich über genau diesen Inhalt" n.legallyInformsAboutThisTopic]

def SocietyNotice.fulfilledPromptly (n : SocietyNotice) (w : FiledSuit) (c : Company) : Guard :=
  let source := match n.topic with | .filed => notifyFilingSource | .status _ => notifyProgressSource
  .all [n.delivered w c,fact source "Die konkret geschuldete Unterrichtung erfolgte unverzüglich" n.legallyPromptForThisTopic]

def FiledSuit.mustNotifyCourt (w : FiledSuit) (n : SocietyNotice) (c : Company) : Guard := .all [
  n.delivered w c,
  fact notifyCourtSource "Dem zuständigen Gericht muss die tatsächlich bereits erfolgte konkrete Unterrichtung der Gesellschaft mitgeteilt werden" .yes]

structure CourtNotice where
  file : String
  claimant : String
  court : String
  received : Occurrence
  statementIdentifiesActualSocietyNotice : Evidence := .unknown
  afterSocietyNotificationAtSharedMarker : Evidence := .unknown
  deriving Repr

def CourtNotice.fulfilled (n : CourtNotice) (w : FiledSuit) (s : SocietyNotice) (c : Company) : Guard :=
  let triggeringStatus := match s.topic with | .filed => [] | .status status => [status.identifiedUpdate]
  let dates := chronology notifyCourtSource ([c.formation.founded,w.filed,s.received,n.received] ++ triggeringStatus)
  if !dates.established then dates else .all [w.mustNotifyCourt s c,
  .check "Verständigung des Gerichts betrifft tatsächlich dieselbe Klage und denselben klagenden Gesellschafter"
    (n.file == w.file && n.court == w.court && n.claimant == w.power.wouldActAsPlaintiff && !n.received.name.isEmpty),
  n.received.observed c.formation.asOf "Gericht ist über die erfolgte Unterrichtung der Gesellschaft tatsächlich in Kenntnis gesetzt" [notifyCourtSource],
  followsOrSameEvent notifyCourtSource "Das Gericht ist nach der tatsächlichen Unterrichtung über deren Erfüllung informiert worden"
    s.received n.received n.afterSocietyNotificationAtSharedMarker,
  fact notifyCourtSource "Die Mitteilung bezeichnet genau die tatsächlich schon erfolgte Unterrichtung" n.statementIdentifiesActualSocietyNotice]

def FiledSuit.courtMustEncourageNotice (w : FiledSuit) (c : Company) : Guard := .all [
  w.filingEstablished c courtEncouragesSource,
  fact courtEncouragesSource "Zuständiges Gericht muss auf unverzügliche Unterrichtung in genau diesem Verfahren hinwirken" .yes]

structure Judgment where
  file : String
  court : String
  claim : String
  finalAt : Occurrence
  exactPartResolved : String
  actualJudgmentDecidedTheMeritsOfThisPart : Evidence := .unknown
  finalOnlyAfterTheSuitAtSharedMarker : Evidence := .unknown
  deriving Repr

def Judgment.bindsSociety (j : Judgment) (w : FiledSuit) (c : Company) (part : String) : Guard := .all [
  w.filingEstablished c finalJudgmentSource,
  .check "Rechtskräftige Entscheidung betrifft genau den eingeklagten Anspruch und den erfassten Teil in demselben Gerichtsverfahren"
    (j.file == w.file && j.court == w.court && j.claim == w.power.claim.claimId && j.exactPartResolved == part &&
      !part.isEmpty && !j.finalAt.name.isEmpty),
  j.finalAt.observed c.formation.asOf "Entscheidung ist für den bezeichneten Teil tatsächlich rechtskräftig" [finalJudgmentSource],
  chronology finalJudgmentSource [c.formation.founded,w.filed,j.finalAt],
  ordered finalJudgmentSource "Rechtskräftige Entscheidung folgt dem wirksamen Klagevorgang" w.filed j.finalAt j.finalOnlyAfterTheSuitAtSharedMarker,
  fact finalJudgmentSource "Über den rechtlich genau bezeichneten Teil des Anspruchs wurde im rechtskräftigen Urteil in der Sache entschieden"
    j.actualJudgmentDecidedTheMeritsOfThisPart]

end GermanLegalLean.BGB.PartnershipDerivativeAction
