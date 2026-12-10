import GermanLegalLean.Statutes.HGB.PartnershipResolutions
import GermanLegalLean.Statutes.HGB.PartnershipAnnualAccounts

namespace GermanLegalLean.HGB.PartnershipAccountsApproval

open BGB.AvoidanceGrounds (Observation)

abbrev approvalSource := "hgb.121.1.1.partners-approve-annual-accounts-by-resolution"

structure Approval where
  governance : PartnershipManagement.Governance
  accounts : PartnershipAnnualAccounts.Accounts
  year : PartnershipAnnualAccounts.FiscalYear
  meeting : PartnershipResolutions.Review
  defects : PartnershipResolutionDefects.Review
  approvedStatementId : String
  formallyAdoptedByPartners : Evidence
  defectsChecked : Evidence
  effectSuspended : Evidence
  deriving Repr

def Approval.matchesPreparedAccounts (a : Approval) : Guard := .all [
  a.accounts.complete a.governance a.year approvalSource,
  a.defects.resolution.adoptedInScope approvalSource,
  .check "Beschlussprüfung und Feststellungsbeschluss betreffen denselben Jahresabschluss derselben Gesellschaft"
    (a.approvedStatementId == a.accounts.statementId &&
      a.governance.companyId == a.meeting.company.business.business.id &&
      a.governance.companyId == a.defects.resolution.company.business.business.id &&
      a.defects.resolution.id == a.meeting.resolutionId),
  PartnershipChallengeProcedure.ordered a.accounts.prepared (.occurred a.meeting.atTime) approvalSource,
  PartnershipChallengeProcedure.ordered (.occurred a.meeting.atTime) a.defects.resolution.adopted approvalSource,
  PartnershipChallengeProcedure.ordered a.defects.resolution.adopted (.occurred a.meeting.atTime) approvalSource]

def Approval.countedMajority (a : Approval) : Guard :=
  let minimum := a.meeting.participants.foldl (fun total p =>
    match p.vote with
    | .yes => total + if p.presentOrProperlyRepresented == .yes && p.votingRight == .yes then p.votingWeight else 0
    | _ => total) 0
  let maximum := a.meeting.participants.foldl (fun total p =>
    match p.vote with
    | .yes | .unresolved =>
      total + if p.presentOrProperlyRepresented != .no && p.votingRight != .no then p.votingWeight else 0
    | _ => total) 0
  .all [a.meeting.majorityQuorum,
    if a.meeting.votesRequired ≤ minimum then .top
    else if maximum < a.meeting.votesRequired then .bottom
    else .fact "Die erforderliche Mehrheit ist wegen ungeklärter Stimmabgabe oder Stimmberechtigung offen"
      .unknown [approvalSource]]

def Approval.meetsVotingRule (a : Approval) : Guard := .all [
  a.matchesPreparedAccounts,
  .any [a.meeting.unanimousConsent,a.countedMajority]]

def Approval.bindsCompanyInternally (a : Approval) : Guard := .all [
  a.matchesPreparedAccounts,
  .fact "Die Gesellschafter haben den konkreten Abschluss durch Beschluss förmlich festgestellt"
    a.formallyAdoptedByPartners [approvalSource],
  .fact "Erhebliche Nichtigkeitsgründe und Urteile wurden geprüft" a.defectsChecked [approvalSource],
  .deny a.defects.nullFromAdoption,
  .deny (.fact "Die Wirkung des Feststellungsbeschlusses ist ausgesetzt" a.effectSuspended [approvalSource])]

end GermanLegalLean.HGB.PartnershipAccountsApproval
