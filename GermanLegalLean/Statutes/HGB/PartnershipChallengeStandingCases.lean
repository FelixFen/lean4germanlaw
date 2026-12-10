import GermanLegalLean.Statutes.HGB.PartnershipChallengeStanding
import GermanLegalLean.Statutes.HGB.PartnershipResolutionDefectsCases

namespace GermanLegalLean.HGB.PartnershipChallengeStanding
namespace Examples

def resolution := PartnershipResolutionDefects.Examples.resolution
def companyId := resolution.company.business.business.id
def partner : Membership := ⟨"Elena Kern",companyId,.occurred ⟨date("2026-02-01"),0⟩,.absent⟩
def current : Review := ⟨resolution,partner,none,.no⟩
def memberLeftAt : BGB.AvoidanceGrounds.Observation := .occurred ⟨date("2026-04-01"),0⟩
def previousMember : Membership := { partner with left := memberLeftAt }
def former : Review := { current with claimant := previousMember, legitimateInterest := .yes }
def formerNoInterest : Review := { former with legitimateInterest := .no }
def interestOpen : Review := { former with legitimateInterest := .unknown }
def earlyDeparture : Membership := { previousMember with left := .occurred ⟨date("2026-02-15"),0⟩ }
def leftBeforeVote : Review := { former with claimant := earlyDeparture }
def exitOpen : Review := { former with claimant := { previousMember with left := .unknown } }
def newMember : Membership := ⟨"Mira Seifert",companyId,memberLeftAt,.absent⟩
def laterAdmission : Review := { current with claimant := newMember }
def succession : Succession := ⟨previousMember,newMember.holder,memberLeftAt,.yes⟩
def successor : Review := { laterAdmission with succession := some succession }
def unrelatedPredecessor : Membership := { previousMember with companyId := "Gesellschaft B" }
def unrelatedSuccession : Succession := { succession with predecessor := unrelatedPredecessor }
def wrongCompany : Review := { successor with succession := some unrelatedSuccession }
def wrongHolderSuccession : Succession := { succession with successor := "Weitere Person" }
def wrongHolder : Review := { successor with succession := some wrongHolderSuccession }
def proofOpen : Review := { successor with succession := some { succession with provedForParticipation := .unknown } }
def futureTransfer : Succession := { succession with becameEffective := .occurred ⟨date("2027-01-01"),0⟩ }
def delayedSuccession : Review := { successor with succession := some futureTransfer }
def unestablishedResolution : Review := { current with resolution := { resolution with adopted := .absent } }

set_option maxHeartbeats 600000

theorem standing_flows_from_membership_at_adoption_or_proved_succession :
    current.currentPartnerMayChallenge.established ∧ successor.currentPartnerMayChallenge.established ∧
    laterAdmission.currentPartnerMayChallenge.established false ∧ wrongCompany.currentPartnerMayChallenge.established false ∧
    wrongHolder.currentPartnerMayChallenge.established false ∧ delayedSuccession.currentPartnerMayChallenge.established false ∧
    !(proofOpen.currentPartnerMayChallenge.established || proofOpen.currentPartnerMayChallenge.established false) := by decide

theorem former_partner_requires_post_resolution_loss_and_legitimate_interest :
    former.formerPartnerRetainsInterest.established ∧ formerNoInterest.formerPartnerRetainsInterest.established false ∧
    leftBeforeVote.formerPartnerRetainsInterest.established false ∧ current.formerPartnerRetainsInterest.established false ∧
    !(interestOpen.formerPartnerRetainsInterest.established || interestOpen.formerPartnerRetainsInterest.established false) := by decide

theorem continued_interest_does_not_restore_current_membership :
    former.currentPartnerMayChallenge.established false ∧ former.entitledToProceed.established ∧
    successor.entitledToProceed.established ∧ unestablishedResolution.entitledToProceed.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.resolution.company.assessment
  ⟨"hgb-partnership-challenge-standing-" ++ id,details,[
    check.finding standingSource [standingSource] "Die gegenwärtige Mitgliedschaft vermittelt die Anfechtungsbefugnis"
      r.currentPartnerMayChallenge,
    check.finding interestSource [interestSource] "Der frühere Gesellschafter behält sein Rechtsschutzbedürfnis"
      r.formerPartnerRetainsInterest,
    check.finding "entitled-to-proceed" [standingSource,interestSource] "Die Person darf den Rechtsstreit führen"
      r.entitledToProceed],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "continued-membership" "Die Anspruchstellerin war beim Beschluss und ist beim Prüfzeitpunkt Gesellschafterin." current,
  row "joined-without-succession" "Die Anspruchstellerin trat nach dem Beschluss ohne Rechtsnachfolge bei." laterAdmission,
  row "successor" "Die Anspruchstellerin trat nach dem Beschluss in die Mitgliedschaft eines damaligen Gesellschafters ein." successor,
  row "wrong-company" "Die geltend gemachte frühere Mitgliedschaft betrifft eine andere Gesellschaft." wrongCompany,
  row "wrong-successor" "Die nachgewiesene Nachfolge betrifft eine andere Person." wrongHolder,
  row "delayed-succession" "Die Rechtsnachfolge wird erst nach dem Prüfzeitpunkt wirksam." delayedSuccession,
  row "succession-open" "Die Rechtsnachfolge in die betreffende Beteiligung ist ungeklärt." proofOpen,
  row "former-partner-with-interest" "Die ausgeschiedene Gesellschafterin führt den Rechtsstreit wegen ihres Abfindungsinteresses." former,
  row "former-partner-without-interest" "Die ausgeschiedene Gesellschafterin hat kein berechtigtes Interesse an diesem Rechtsstreit." formerNoInterest,
  row "interest-open" "Ein berechtigtes Interesse der ausgeschiedenen Gesellschafterin steht noch nicht fest." interestOpen,
  row "departure-before-resolution" "Die Mitgliedschaft endete vor dem Zeitpunkt der Beschlussfassung." leftBeforeVote,
  row "departure-open" "Ob die Mitgliedschaft nach dem Beschluss endete, ist ungeklärt." exitOpen,
  row "no-resolution" "Es wurde kein Beschluss gefasst." unestablishedResolution
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-challenge-standing","Anfechtungsbefugnis und verbleibendes Rechtsschutzbedürfnis nach § 111 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipChallengeStanding
