import GermanLegalLean.Statutes.HGB.PartnershipChallengeProcedure

namespace GermanLegalLean.HGB.PartnershipCombinedDeclaration

abbrev joinderSource := "hgb.115.1.1.join-challenge-and-positive-declaration"
abbrev procedureSource := "hgb.115.1.2.apply-challenge-procedure-to-declaration"

structure Proposal where
  id : String
  rejectingResolutionId : String
  formallyRejectedByResolution : Evidence
  originallyProposedOutcome : String
  requestedOutcome : String
  wouldLawfullyPassIfAccepted : Evidence
  deriving Repr

structure Review where
  challenge : PartnershipChallengeProcedure.Proceeding
  deadline : PartnershipChallengeDeadline.Review
  proposal : Proposal
  requestsAnnulmentOfRejection : Evidence
  requestsDeclarationTogether : Evidence
  coveredByGeneralRulesOfCivilProcedure : Evidence
  ordinaryRepresentationEffective : Evidence
  deriving Repr

def Review.mayJoin (r : Review) : Guard := .all [
  r.challenge.scope joinderSource,
  .check "Ablehnender Beschluss und Vorschlag sind eindeutig einander zugeordnet"
    (!r.proposal.id.isEmpty && r.proposal.rejectingResolutionId == r.challenge.resolution.id),
  .fact "Ein ablehnender Gesellschafterbeschluss wurde förmlich festgestellt"
    r.proposal.formallyRejectedByResolution [joinderSource],
  .fact "Die Klage richtet sich auf Nichtigerklärung dieses ablehnenden Beschlusses"
    r.requestsAnnulmentOfRejection [joinderSource],
  .fact "Mit dem Antrag auf Nichtigerklärung wird der Feststellungsantrag verbunden"
    r.requestsDeclarationTogether [joinderSource],
  .check "Der festzustellende Beschluss entspricht dem ursprünglich gestellten Vorschlag"
    (!r.proposal.originallyProposedOutcome.isEmpty && r.proposal.requestedOutcome == r.proposal.originallyProposedOutcome),
  .fact "Der beantragte Beschluss wäre bei Annahme des Vorschlags rechtmäßig gefasst worden"
    r.proposal.wouldLawfullyPassIfAccepted [joinderSource]]

def Review.deadlineMatches (r : Review) : Guard := .all [
  .check "Fristprüfung und Verfahren betreffen denselben Antragsteller und Beschluss derselben Gesellschaft"
    (r.challenge.claimant == r.deadline.standing.claimant.holder &&
      r.challenge.resolution.id == r.deadline.resolution.id &&
      r.challenge.companyId == r.deadline.resolution.company.business.business.id),
  PartnershipChallengeProcedure.ordered r.challenge.instituted r.deadline.effectiveFiling procedureSource,
  PartnershipChallengeProcedure.ordered r.deadline.effectiveFiling r.challenge.instituted procedureSource]

def Review.representation (r : Review) : Guard := .all [
  r.challenge.partnersDetermined procedureSource,
  .any [
    .all [.deny r.challenge.jointRepresentationRequired,
      .fact "Die Gesellschaft ist im Verfahren nach der allgemeinen Regel wirksam vertreten"
        r.ordinaryRepresentationEffective [procedureSource]],
    r.challenge.representedByOtherPartners]]

def Review.canProceedUnderCorrespondingRules (r : Review) : Guard := .all [
  r.mayJoin,
  r.deadlineMatches,
  r.deadline.standing.entitledToProceed,
  r.deadline.timely,
  r.challenge.competentCourt,
  r.challenge.correctDefendant,
  r.representation,
  .fact "Die übrigen Voraussetzungen der kombinierten Klage nach allgemeinen Prozessregeln sind erfüllt"
    r.coveredByGeneralRulesOfCivilProcedure [procedureSource]]


def Review.notice (r : Review) (notices : List PartnershipChallengeProcedure.PartnerNotice) : Guard :=
  .all [r.mayJoin, r.challenge.allOtherPartnersInformed notices]

def Review.report (r : Review) (information : PartnershipChallengeProcedure.CourtInformation)
    (notices : List PartnershipChallengeProcedure.PartnerNotice) : Guard :=
  .all [r.mayJoin, information.complies r.challenge notices]

def Review.oversight (r : Review) (court : PartnershipChallengeProcedure.CourtOversight) : Guard :=
  .all [r.mayJoin, court.complies r.challenge]

def Review.hearing (r : Review) (sitting : PartnershipChallengeProcedure.Hearing) : Guard :=
  .all [r.mayJoin, sitting.complies r.challenge]

def Review.valuation (r : Review) (value : PartnershipChallengeProcedure.AssessmentOfValue) : Guard :=
  .all [r.mayJoin, value.complies r.challenge]

def Review.annulmentBindsPartner (r : Review) (effect : PartnershipChallengeProcedure.JudgmentEffect) : Guard :=
  .all [r.mayJoin, effect.bindsPartner r.challenge]

end GermanLegalLean.HGB.PartnershipCombinedDeclaration
