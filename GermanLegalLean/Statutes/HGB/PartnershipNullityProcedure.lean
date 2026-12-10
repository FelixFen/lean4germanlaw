import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure

namespace GermanLegalLean.HGB.PartnershipNullityProcedure

open BGB.AvoidanceGrounds (Observation)

abbrev analogousProcedureSource := "hgb.114.1.1.apply-standing-and-procedure"
abbrev joinderSource := "hgb.114.1.2.combine-nullity-and-challenge-proceedings"

structure Claim where
  proceeding : PartnershipChallengeProcedure.Proceeding
  party : PartnershipChallengeStanding.Review
  seeksDeclarationOfNullity : Evidence
  ordinaryRepresentationEffective : Evidence
  deriving Repr

def Claim.scope (c : Claim) : Guard := .all [
  c.proceeding.scope analogousProcedureSource,
  .fact "Der Antrag betrifft die Feststellung der Nichtigkeit des Gesellschafterbeschlusses"
    c.seeksDeclarationOfNullity [analogousProcedureSource]]

def Claim.standing (c : Claim) : Guard := .all [
  c.scope,
  .check "Kläger, Gesellschaft und Beschluss sind in der Befugnisprüfung identisch"
    (c.party.claimant.holder == c.proceeding.claimant &&
      c.party.resolution.id == c.proceeding.resolution.id &&
      c.party.resolution.company.business.business.id == c.proceeding.companyId),
  c.party.entitledToProceed]

def Claim.venueAndDefendant (c : Claim) : Guard := .all [
  c.scope,
  c.proceeding.competentCourt,
  c.proceeding.correctDefendant]

def Claim.representation (c : Claim) : Guard := .all [
  c.scope,
  c.proceeding.correctDefendant,
  c.proceeding.partnersDetermined analogousProcedureSource,
  .any [
    .all [.deny c.proceeding.jointRepresentationRequired,
      .fact "Die Gesellschaft ist im Verfahren nach der allgemeinen Regel wirksam vertreten"
        c.ordinaryRepresentationEffective [analogousProcedureSource]],
    c.proceeding.representedByOtherPartners]]

def Claim.notice (c : Claim) (notices : List PartnershipChallengeProcedure.PartnerNotice) : Guard :=
  .all [c.scope, c.proceeding.allOtherPartnersInformed notices]

def Claim.report (c : Claim) (information : PartnershipChallengeProcedure.CourtInformation)
    (notices : List PartnershipChallengeProcedure.PartnerNotice) : Guard :=
  .all [c.scope, information.complies c.proceeding notices]

def Claim.oversight (c : Claim) (court : PartnershipChallengeProcedure.CourtOversight) : Guard :=
  .all [c.scope, court.complies c.proceeding]

def Claim.valuation (c : Claim) (value : PartnershipChallengeProcedure.AssessmentOfValue) : Guard :=
  .all [c.scope, value.complies c.proceeding]

def Claim.canProceedUnderCorrespondingRules (c : Claim) : Guard := .all [
  c.standing,
  c.venueAndDefendant,
  c.representation]

structure DeclaratoryJudgment where
  docket : String
  companyId : String
  resolutionId : String
  findsResolutionVoid : Evidence
  becameFinal : Observation
  subjectPartner : String
  subjectBelongsToPartnership : Evidence
  deriving Repr

def DeclaratoryJudgment.bindsPartner (j : DeclaratoryJudgment) (c : Claim) : Guard := .all [
  c.scope,
  .check "Das Feststellungsurteil betrifft dasselbe Verfahren, dieselbe Gesellschaft und denselben Beschluss"
    (j.docket == c.proceeding.docket && j.companyId == c.proceeding.companyId &&
      j.resolutionId == c.proceeding.resolution.id),
  .fact "Das Urteil stellt die Nichtigkeit des Beschlusses fest" j.findsResolutionVoid [analogousProcedureSource],
  j.becameFinal.seen c.proceeding.asOf "Das Feststellungsurteil ist rechtskräftig" [analogousProcedureSource],
  PartnershipChallengeProcedure.ordered c.proceeding.instituted j.becameFinal analogousProcedureSource,
  .check "Die betroffene Person ist bezeichnet" (!j.subjectPartner.isEmpty),
  .fact "Die betroffene Person gehört zum Kreis der erfassten Gesellschafter"
    j.subjectBelongsToPartnership [analogousProcedureSource]]

inductive OtherAction where
  | nullity | challenge | other | unresolved
  deriving Repr

structure Joinder where
  otherDocket : String
  otherAction : OtherAction
  otherPending : Evidence
  sameDisputedResolution : Evidence
  jointHearingAndDecision : Evidence
  deriving Repr

def Joinder.required (j : Joinder) (c : Claim) : Guard := .all [
  c.scope,
  .check "Es gibt ein weiteres bezeichnetes Verfahren" (!j.otherDocket.isEmpty && j.otherDocket != c.proceeding.docket),
  match j.otherAction with
  | .nullity | .challenge => .top
  | .other => .bottom
  | .unresolved => .fact "Die andere Klageart ist ungeklärt" .unknown [joinderSource],
  .fact "Das andere Verfahren ist anhängig" j.otherPending [joinderSource],
  .fact "Beide Verfahren betreffen denselben maßgeblichen Beschlussstreit" j.sameDisputedResolution [joinderSource]]

def Joinder.complies (j : Joinder) (c : Claim) : Guard := .all [
  j.required c,
  .fact "Die Verfahren werden gemeinsam verhandelt und entschieden" j.jointHearingAndDecision [joinderSource]]

end GermanLegalLean.HGB.PartnershipNullityProcedure
