import GermanLegalLean.Statutes.HGB.FormerHolderAfterLiability

namespace GermanLegalLean.HGB.PartnershipAdmissionLiability

open BGB.AvoidanceGrounds (Moment Observation)
open AcquirerLiabilityOnFirmContinuation (BusinessTakeover BusinessObligation RegisteredAgreement PartyNotification)
open FormerHolderAfterLiability (ClaimReview DeadlineHistory Protection RetentionWindow)

abbrev debtsSource := "hgb.28.1.1.partnership-liable-for-sole-merchant-debts"
abbrev claimsSource := "hgb.28.1.2.receivables-deemed-transferred-to-partnership"
abbrev exclusionSource := "hgb.28.2.1.opposability-by-publication-or-partner-notice"
abbrev periodSource := "hgb.28.3.1.limited-partner-former-owner-registration-starts-section-26"
abbrev managementSource := "hgb.28.3.2.management-does-not-exclude-limitation"
abbrev preservedSource := "hgb.28.3.3.limited-partner-liability-preserved"

inductive PartnershipKind where
  | general | limited | other | unresolved
  deriving BEq, Repr

inductive PartnerRole where
  | generalPartner | limitedPartner | nonpartner | unresolved
  deriving BEq, Repr

def PartnerRole.inPartnership (role : PartnerRole) (kind : PartnershipKind) (source : String) : Guard :=
  match role, kind with
  | .generalPartner, .general | .generalPartner, .limited | .limitedPartner, .limited => .top
  | .unresolved, _ | _, .unresolved =>
    .fact "Rolle des Beteiligten in der Handelsgesellschaft ist festgestellt" .unknown [source]
  | _, _ => .bottom

structure Admission where
  business : BusinessTakeover
  entrant : String
  legalForm : PartnershipKind
  entrantRole : PartnerRole
  formerHolderRole : PartnerRole
  formerHolderSoleMerchant : Evidence := .unknown
  admissionEffective : Evidence := .unknown
  deriving Repr

def Admission.formedPartnership (a : Admission) (source : String) : Guard :=
  let t := a.business
  .all [
    t.assessment.scope source,
    .check "Das Geschäft, sein bisheriger Inhaber und die Gesellschaft sind bestimmt"
      (!t.business.isEmpty && !t.oldHolder.isEmpty && !t.newHolder.isEmpty && t.newHolder != t.oldHolder),
    .check "Es tritt eine andere Person in das bisherige Einzelunternehmen ein"
      (!a.entrant.isEmpty && a.entrant != t.oldHolder && a.entrant != t.newHolder),
    .fact "Der bisherige Inhaber war Einzelkaufmann und führte das bezeichnete Handelsgeschäft"
      a.formerHolderSoleMerchant [source],
    .fact "Das Handelsgeschäft wird in seinem wesentlichen Bestand in der Gesellschaft fortgeführt"
      t.continuedOperatingCore [source],
    .fact "Der Eintritt in die Gesellschaft ist wirksam" a.admissionEffective [source],
    t.takeoverAt.seen t.assessment.asOf "Aufnahme in das bisherige Einzelhandelsgeschäft ist erfolgt" [source],
    a.entrantRole.inPartnership a.legalForm source,
    a.formerHolderRole.inPartnership a.legalForm source]

structure PartnerNotice where
  notice : PartyNotification
  senderIsPartner : Evidence := .unknown
  deriving Repr

structure ContraryTerms where
  id : String
  businessId : String
  partnership : String
  legallyAgreed : Evidence := .unknown
  coversObligation : Evidence := .unknown
  register : Option RegisteredAgreement := none
  notice : Option PartnerNotice := none
  deriving Repr

def ContraryTerms.opposable (t : ContraryTerms) (a : Admission) (o : BusinessObligation) : Guard := .all [
  .check "Die abweichende Vereinbarung betrifft dieselbe Gesellschaft und dasselbe übernommene Geschäft"
    (!t.id.isEmpty && t.businessId == a.business.business && t.partnership == a.business.newHolder),
  .fact "Eine abweichende Vereinbarung wurde wirksam getroffen" t.legallyAgreed [exclusionSource],
  .fact "Die Vereinbarung erfasst genau die geprüfte Verbindlichkeit oder Forderung" t.coversObligation [exclusionSource],
  .any [
    match t.register with
    | none => .bottom
    | some proof => proof.discloses t.id t.partnership a.business.assessment.asOf exclusionSource,
    match t.notice with
    | none => .bottom
    | some sent => .all [
      .check "Der mitteilende Gesellschafter ist namentlich bestimmt" (!sent.notice.sender.isEmpty),
      .fact "Die Mitteilung stammt von einem Gesellschafter dieser Gesellschaft" sent.senderIsPartner [exclusionSource],
      sent.notice.deliveredFor t.id o.counterparty a.business.assessment.asOf exclusionSource]]]

inductive TermsEvidence where
  | noContraryAgreement
  | agreed (terms : ContraryTerms)
  | unresolved
  deriving Repr

def TermsEvidence.opposable (terms : TermsEvidence) (a : Admission) (o : BusinessObligation) : Guard :=
  match terms with
  | .noContraryAgreement => .bottom
  | .agreed provided => provided.opposable a o
  | .unresolved => .fact "Abweichende Vereinbarungen und ihre Drittwirkung sind ungeklärt" .unknown [exclusionSource]

def liableFor (a : Admission) (o : BusinessObligation) (terms : TermsEvidence) : Guard := .all [
  a.formedPartnership debtsSource,
  o.legacy a.business .owedByFormerHolder debtsSource,
  .deny (terms.opposable a o)]

def deemedTransferredToPartnership (a : Admission) (o : BusinessObligation) (terms : TermsEvidence) : Guard := .all [
  a.formedPartnership claimsSource,
  o.legacy a.business .owedToFormerHolder claimsSource,
  .deny (terms.opposable a o)]

structure PartnershipRegistration where
  partnership : String
  entered : Observation
  competentOfficialRegister : Evidence := .unknown
  recordsFormedPartnership : Evidence := .unknown
  deriving Repr

def PartnershipRegistration.matches (r : PartnershipRegistration) (a : Admission) : Guard := .all [
  .check "Die Eintragung hat genau die aus dem Eintritt hervorgegangene Gesellschaft zum Gegenstand"
    (r.partnership == a.business.newHolder),
  .fact "Die Eintragung erfolgt im zuständigen Handelsregister" r.competentOfficialRegister [periodSource],
  .fact "Der Befund betrifft die maßgebliche Eintragung der Gesellschaft"
    r.recordsFormedPartnership [periodSource]]

inductive ManagementRole where
  | none | managesPartnership | managesMember (entity : String)
  deriving Repr

structure FormerMerchant where
  admission : Admission
  obligation : BusinessObligation
  terms : TermsEvidence
  claim : ClaimReview
  registration : PartnershipRegistration
  history : DeadlineHistory
  steps : List Protection
  stepsComplete : Evidence := .unknown
  management : ManagementRole := .none
  deriving Repr

def FormerMerchant.requirements (m : FormerMerchant) : Guard := .all [
  m.claim.identified periodSource,
  .check "Der bisherige Inhaber tritt dem Handelsgeschäft als Kommanditist bei"
    (m.admission.legalForm == .limited && m.admission.formerHolderRole == .limitedPartner),
  .check "Es geht um dieselbe Schuld des früheren Inhabers und denselben Stichtag"
    (m.claim.claimId == m.obligation.id && m.claim.formerHolder == m.admission.business.oldHolder &&
      m.claim.assessment.asOf.noLaterThan m.admission.business.assessment.asOf &&
      m.admission.business.assessment.asOf.noLaterThan m.claim.assessment.asOf),
  liableFor m.admission m.obligation m.terms]

def FormerMerchant.starts (m : FormerMerchant) : Guard := .all [
  m.requirements,
  m.registration.matches m.admission,
  m.registration.entered.seen m.claim.assessment.asOf "Die Gesellschaft ist im Handelsregister eingetragen" [periodSource]]

def FormerMerchant.window (m : FormerMerchant) : RetentionWindow :=
  let trigger := if (m.registration.matches m.admission).established then m.registration.entered else .unknown
  ⟨m.claim,trigger,m.history,m.steps,m.stepsComplete⟩

def FormerMerchant.released (m : FormerMerchant) : Guard := .all [m.requirements, m.window.released]

def FormerMerchant.managementDoesNotBar (m : FormerMerchant) : Guard := .all [
  m.requirements,
  match m.management with
  | .managesPartnership =>
    .fact "Geschäftsführung in der Gesellschaft lässt die Voraussetzungen der Nachhaftungsbegrenzung unberührt"
      .yes [managementSource]
  | .managesMember entity => .all [
    .check "Das Unternehmen, das seinerseits Gesellschafter ist, ist bestimmt" (!entity.isEmpty),
    .fact "Geschäftsführung beim Gesellschafterunternehmen lässt die Begrenzung unberührt" .yes [managementSource]]
  | .none => .fact "Geprüft ist die besondere Fallgruppe der Geschäftsführung" .no [managementSource]]

def FormerMerchant.limitedPartnerLiabilityPreserved (m : FormerMerchant) (underPartnerRules : Evidence) : Guard := .all [
  m.requirements,
  .fact "Eine eigenständig begründete Haftung nach den Kommanditistenregeln besteht fort"
    underPartnerRules [preservedSource]]

end GermanLegalLean.HGB.PartnershipAdmissionLiability
