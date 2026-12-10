import GermanLegalLean.Statutes.HGB.PartnershipProfitPayout
import GermanLegalLean.Statutes.HGB.PartnershipAccountsApprovalCases

namespace GermanLegalLean.HGB.PartnershipProfitPayout
namespace Examples

def approval := PartnershipAccountsApproval.Examples.approval
def recipient := PartnershipAnnualAccounts.Examples.manager
def distribution := PartnershipAnnualAccounts.Examples.shares
def demand : Demand :=
  ⟨approval.governance.companyId,recipient,approval.accounts.statementId,.occurred ⟨date("2026-10-04"),0⟩⟩
def claim : Claim := ⟨approval,distribution,recipient,.yes,demand,.none,[],.yes⟩
def noDemand : Claim := { claim with paymentDemand := { demand with received := .absent } }
def wrongDemand : Claim := { claim with paymentDemand := { demand with accountsId := "Entwurf A" } }
def earlyDemand : Claim := { claim with paymentDemand := { demand with received := .occurred ⟨date("2026-09-11"),0⟩ } }
def noApproval : Claim := { claim with approval := PartnershipAccountsApproval.Examples.managerOnly }
def annulled : Claim := { claim with approval := PartnershipAccountsApproval.Examples.annulled }
def accountingLoss : Claim :=
  { claim with approval := { approval with accounts := PartnershipAnnualAccounts.Examples.loss } }
def changedContract : Claim := { claim with statutoryPayoutApplies := .no }
def unknownShare : Claim := { claim with distribution := PartnershipAnnualAccounts.Examples.unclear }
def unauthorized : Claim := { claim with recipient := "Dritte Person" }

def provenCap : Claim := { claim with harmLimit := .provenCeiling 4000 }
def fullHarm : Claim := { claim with harmLimit := .provenCeiling 0 }
def harmBeyondClaim : Claim := { claim with harmLimit := .provenCeiling 10000 }
def harmOpen : Claim := { claim with harmLimit := .unresolved }
def unpaid : Contribution := ⟨1500,.yes,.occurred ⟨date("2026-09-01"),0⟩⟩
def withholding : Claim := { claim with contributions := [unpaid] }
def excessiveDebt : Claim := { claim with contributions := [{ unpaid with remainingCents := 10000 }] }
def fullyPaid : Claim := { claim with contributions := [{ unpaid with remainingCents := 0 }] }
def noAgreement : Claim := { claim with contributions := [{ unpaid with validlyAgreed := .no }] }
def notDue : Claim := { claim with contributions := [{ unpaid with due := .occurred ⟨date("2027-01-01"),0⟩ }] }
def twoDueContributions : Claim := { claim with contributions := [unpaid,{ unpaid with remainingCents := 1250 }] }
def dueDateOpen : Claim := { claim with contributions := [{ unpaid with due := .unknown }] }
def combinedLimits : Claim := { provenCap with contributions := [unpaid] }
def largerDueWithinLimits : Claim := { provenCap with contributions := [{ unpaid with remainingCents := 5000 }] }

set_option maxHeartbeats 850000

theorem approved_accounts_determine_the_right_but_demand_triggers_maturity :
    claim.accrues.established ∧ claim.due.established ∧ claim.payableCents = some 7500 ∧
    noDemand.accrues.established ∧ noDemand.due.established false ∧
    earlyDemand.due.established false ∧ wrongDemand.due.established false ∧
    noApproval.accrues.established false ∧ annulled.accrues.established false ∧
    accountingLoss.accrues.established false ∧ changedContract.accrues.established false := by decide

theorem only_the_amount_causing_manifest_harm_is_held_back :
    provenCap.limitedAgainstHarm.established ∧ provenCap.payableCents = some 4000 ∧
    fullHarm.payableCents = some 0 ∧ harmBeyondClaim.limitedAgainstHarm.established false ∧
    harmOpen.payableCents = none ∧
    !(harmOpen.limitedAgainstHarm.established || harmOpen.limitedAgainstHarm.established false) := by decide

theorem only_unpaid_due_agreed_contributions_limit_the_payment :
    withholding.limitedByContribution.established ∧ withholding.payableCents = some 6000 ∧
    excessiveDebt.payableCents = some 0 ∧ fullyPaid.payableCents = some 7500 ∧
    notDue.payableCents = some 7500 ∧ noAgreement.payableCents = some 7500 ∧
    twoDueContributions.payableCents = some 4750 ∧ dueDateOpen.payableCents = none := by decide

theorem both_ceiling_values_are_checked_against_the_same_payment :
    combinedLimits.limitedAgainstHarm.established ∧ combinedLimits.limitedByContribution.established ∧
    combinedLimits.payableCents = some 4000 ∧ largerDueWithinLimits.payableCents = some 2500 := by decide

private def row (id details : String) (c : Claim) : BGB.PackageCase :=
  let check := c.approval.governance.company.assessment
  ⟨"hgb-partnership-profit-payout-" ++ id,details,[
    check.finding claimSource [claimSource] "Auf Grundlage des festgestellten Jahresabschlusses besteht ein Anspruch auf den positiven Gewinnanteil"
      c.accrues,
    check.finding "claim-maturity" [claimSource] "Der berechtigte Gesellschafter hat die fälligkeitsauslösende Auszahlung verlangt" c.due,
    check.finding harmSource [harmSource] "Die Gefahr eines offenbaren Schadens beschränkt die Auszahlung" c.limitedAgainstHarm,
    check.finding contributionSource [contributionSource] "Ein fälliger offener Beitrag beschränkt die Auszahlung" c.limitedByContribution],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "full-payout" "Die berechtigte Gesellschafterin verlangt die Auszahlung ihres festgestellten positiven Gewinnanteils." claim,
  row "no-demand" "Der festgestellte Gewinn ist noch nicht zur Auszahlung angefordert." noDemand,
  row "premature-demand" "Das Schreiben ging bereits vor Feststellung des Jahresabschlusses zu." earlyDemand,
  row "wrong-statement-demand" "Das Auszahlungsverlangen betrifft einen anderen Abschluss." wrongDemand,
  row "unapproved" "Der Jahresabschluss ist nur aufgestellt." noApproval,
  row "annulled-approval" "Der ursprüngliche Feststellungsbeschluss wurde für nichtig erklärt." annulled,
  row "loss" "Auf die Gesellschafterin entfällt ein Verlustanteil." accountingLoss,
  row "valid-retention-agreement" "Eine wirksame abweichende Gesellschaftsregel ordnet Thesaurierung an." changedContract,
  row "share-open" "Die für die Gewinnzuweisung maßgebliche Beteiligungsquote steht noch nicht fest." unknownShare,
  row "non-partner" "Die Auszahlung wird von einer außenstehenden Person verlangt." unauthorized,
  row "partly-harmful-payout" "Ein Teil des Anspruchs kann ohne offenbaren Schaden für die Gesellschaft ausgezahlt werden." provenCap,
  row "fully-harmful-payout" "Jede Auszahlung würde die Gesellschaft offenbar schädigen." fullHarm,
  row "harm-only-above-claim" "Bei Auszahlung des gesamten konkreten Gewinnanteils entsteht kein offenbarer Schaden." harmBeyondClaim,
  row "harm-open" "Ob die Auszahlung die Gesellschaft offenbar schädigen würde, ist ungeklärt." harmOpen,
  row "due-contribution-outstanding" "Ein vereinbarter fälliger Beitrag ist teilweise offen." withholding,
  row "debt-exceeds-profit" "Der noch ausstehende fällige Beitrag übersteigt den Gewinnanteil." excessiveDebt,
  row "contribution-paid" "Der fällige Beitrag ist bereits vollständig geleistet." fullyPaid,
  row "contribution-not-agreed" "Der angeblich fällige Beitrag ist nicht wirksam vereinbart." noAgreement,
  row "contribution-not-due" "Die vereinbarte Einlage ist noch nicht fällig." notDue,
  row "two-outstanding-contributions" "Zwei vereinbarte, bereits fällige Beiträge sind noch offen." twoDueContributions,
  row "contribution-due-open" "Ob der vereinbarte, noch offene Beitrag fällig ist, steht noch nicht fest." dueDateOpen,
  row "combined-caps" "Die Auszahlung ist sowohl durch offenbaren Schaden als auch durch einen fälligen Beitragsrückstand begrenzt." combinedLimits
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-profit-payout","Anspruch, Fälligkeit und Grenzen der Gewinnauszahlung nach § 122 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipProfitPayout
