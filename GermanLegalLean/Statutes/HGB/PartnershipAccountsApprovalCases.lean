import GermanLegalLean.Statutes.HGB.PartnershipAccountsApproval
import GermanLegalLean.Statutes.HGB.PartnershipAnnualAccountsCases
import GermanLegalLean.Statutes.HGB.PartnershipResolutionsCases

namespace GermanLegalLean.HGB.PartnershipAccountsApproval
namespace Examples

def g := PartnershipAnnualAccounts.Examples.governance
def year := PartnershipAnnualAccounts.Examples.year
def accounts := PartnershipAnnualAccounts.Examples.profit
def meeting : PartnershipResolutions.Review :=
  let base := PartnershipResolutions.Examples.regular
  { base with atTime := ⟨date("2026-10-01"),0⟩ }
def resolution : PartnershipResolutionDefects.Resolution :=
  ⟨g.company,meeting.resolutionId,.occurred meeting.atTime,.no⟩
def clean : PartnershipResolutionDefects.Review := ⟨resolution,[],none⟩
def approval : Approval := ⟨g,accounts,year,meeting,clean,accounts.statementId,.yes,.yes,.no⟩
def managerOnly : Approval := { approval with formallyAdoptedByPartners := .no }
def anotherStatement : Approval := { approval with approvedStatementId := "Entwurf A" }
def noAccounts : Approval := { approval with accounts := PartnershipAnnualAccounts.Examples.incompleteAccounts }
def premature : Approval :=
  { approval with accounts := { accounts with prepared := .occurred ⟨date("2026-10-04"),0⟩ } }
def notAdopted : Approval :=
  { approval with defects := { clean with resolution := { resolution with adopted := .absent } } }
def anotherResolution : Approval :=
  { approval with defects := { clean with resolution := { resolution with id := "Anderer Beschluss" } } }
def dissentingVote := PartnershipResolutions.Examples.dissenter
def firstVote := PartnershipResolutions.Examples.conveningPartner
def dissentingMeeting : PartnershipResolutions.Review := { meeting with participants := [firstVote,dissentingVote] }
def dissent : Approval := { managerOnly with meeting := dissentingMeeting }
def authorisedMajority : PartnershipResolutions.Review :=
  { dissentingMeeting with
    majorityTerm := some PartnershipResolutions.Examples.clause
    votesRequired := 2
    participants := [{ firstVote with votingWeight := 2 },{ dissentingVote with votingWeight := 1 }] }
def majority : Approval := { approval with meeting := authorisedMajority }
def majorityFails : Approval :=
  { managerOnly with meeting := { authorisedMajority with votesRequired := 3 } }
def majorityOpen : Approval :=
  { managerOnly with
    formallyAdoptedByPartners := .unknown
    meeting := { authorisedMajority with participants := [{ firstVote with votingWeight := 2, vote := .unresolved },{ dissentingVote with votingWeight := 1 }] } }
def substantiveViolation : PartnershipResolutionDefects.Defect := ⟨resolution.id,.yes,.yes,.yes⟩
def proceduralViolation : PartnershipResolutionDefects.Defect := { substantiveViolation with concernsContent := .no }
def pendingChallenge : Approval := { approval with defects := { clean with defects := [proceduralViolation] } }
def invalidContent : Approval := { approval with defects := { clean with defects := [substantiveViolation] } }
def judgment : PartnershipResolutionDefects.Judgment :=
  ⟨g.companyId,resolution.id,.yes,.yes,.occurred ⟨date("2026-11-03"),0⟩⟩
def annulled : Approval := { pendingChallenge with defects := { pendingChallenge.defects with judgment := some judgment } }
def suspended : Approval := { pendingChallenge with effectSuspended := .yes }
def factsOpen : Approval := { approval with defectsChecked := .unknown }

set_option maxHeartbeats 650000

theorem prepared_annual_documents_must_match_the_partner_resolution :
    approval.matchesPreparedAccounts.established ∧ anotherStatement.matchesPreparedAccounts.established false ∧
    noAccounts.matchesPreparedAccounts.established false ∧ premature.matchesPreparedAccounts.established false ∧
    anotherResolution.matchesPreparedAccounts.established false ∧ notAdopted.matchesPreparedAccounts.established false :=
  by decide

theorem votes_must_be_unanimous_or_reach_valid_contractual_majority :
    approval.meetsVotingRule.established ∧ dissent.meetsVotingRule.established false ∧
    majority.meetsVotingRule.established ∧ majorityFails.meetsVotingRule.established false ∧
    !(majorityOpen.meetsVotingRule.established || majorityOpen.meetsVotingRule.established false) := by decide

theorem formal_determination_binds_until_null_or_suspended :
    approval.bindsCompanyInternally.established ∧ managerOnly.bindsCompanyInternally.established false ∧
    pendingChallenge.bindsCompanyInternally.established ∧ invalidContent.bindsCompanyInternally.established false ∧
    annulled.bindsCompanyInternally.established false ∧ suspended.bindsCompanyInternally.established false ∧
    !(factsOpen.bindsCompanyInternally.established || factsOpen.bindsCompanyInternally.established false) := by decide

private def row (id details : String) (a : Approval) : BGB.PackageCase :=
  let check := a.governance.company.assessment
  ⟨"hgb-partnership-accounts-approval-" ++ id,details,[
    check.finding approvalSource [approvalSource] "Der Jahresabschluss ist im Innenverhältnis durch Gesellschafterbeschluss verbindlich festgestellt"
      a.bindsCompanyInternally,
    check.finding "matching-annual-accounts" [approvalSource] "Der Beschluss betrifft die aufgestellten Unterlagen desselben Geschäftsjahrs"
      a.matchesPreparedAccounts,
    check.finding "voting-prerequisites" [approvalSource] "Die Abstimmung erfüllt das anwendbare Einstimmigkeits- oder Mehrheitserfordernis"
      a.meetsVotingRule],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "unanimous-adoption" "Die Gesellschafter haben den konkreten aufgestellten Abschluss einstimmig festgestellt." approval,
  row "prepared-only" "Die geschäftsführenden Gesellschafter haben den Abschluss aufgestellt, doch die Gesellschafter haben ihn noch nicht festgestellt." managerOnly,
  row "wrong-statement" "Der Beschluss bezieht sich auf einen anderen Entwurf." anotherStatement,
  row "missing-income-statement" "Im Abschluss fehlt die Gewinn- und Verlustrechnung." noAccounts,
  row "premature-approval" "Der angeblich festgestellte Abschluss wurde erst nach der Abstimmung aufgestellt." premature,
  row "no-resolution" "Eine förmliche Beschlussfassung ist nicht erfolgt." notAdopted,
  row "other-resolution" "Die Beschlussmängelprüfung gehört zu einem anderen Beschluss." anotherResolution,
  row "dissent-without-majority-clause" "Ein stimmberechtigter Gesellschafter stimmt bei gesetzlicher Einstimmigkeit gegen die Feststellung." dissent,
  row "contractual-majority" "Die vereinbarte Mehrheit trägt die Feststellung gegen eine Gegenstimme." majority,
  row "contractual-majority-missing" "Die anwesenden Stimmgewichte reichen zur Beschlussfähigkeit, die Ja-Stimmen erreichen die vertragliche Mehrheit jedoch nicht." majorityFails,
  row "vote-open" "Eine möglicherweise entscheidende Stimme ist offen." majorityOpen,
  row "challenge-pending" "Ein Verfahrensmangel ist bekannt; die Feststellung wurde noch nicht rechtskräftig für nichtig erklärt oder ausgesetzt." pendingChallenge,
  row "mandatory-violation" "Der Inhalt des Feststellungsbeschlusses verletzt unverzichtbares Recht." invalidContent,
  row "finally-annulled" "Die Feststellung wurde durch rechtskräftiges Urteil für nichtig erklärt." annulled,
  row "effect-suspended" "Die Wirkung des Feststellungsbeschlusses wurde wirksam ausgesetzt." suspended,
  row "defects-open" "Ob ein Nichtigkeitsgrund vorliegt, ist noch ungeklärt." factsOpen
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-accounts-approval","Feststellungsbeschluss zum Jahresabschluss nach § 121 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipAccountsApproval
