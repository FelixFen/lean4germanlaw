import GermanLegalLean.Statutes.HGB.PartnershipInterest
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases

namespace GermanLegalLean.HGB.PartnershipInterest
namespace Examples

open BGB.AvoidanceGrounds (Observation)
open Std.Internal (mkRat)

def company := GeneralPartnership.Examples.ohg
def member : PartnershipChallengeStanding.Membership :=
  ⟨"Elena Kern",company.business.business.id,.occurred ⟨date("2026-01-01"),0⟩,.absent⟩
def context : Context := ⟨company,member,.yes⟩
def differentCompany : Context := { context with member := { member with companyId := "Andere Gesellschaft" } }
def contractualScopeOpen : Context := { context with statutoryRuleApplies := .unknown }
def expenseDay : Observation := .occurred ⟨date("2026-02-11"),0⟩
def expense : Reimbursement := ⟨"Aufwendung",.expenditure,expenseDay,100000,.yes,.yes⟩
def loss : Reimbursement := { expense with kind := .loss }
def privateExpense : Reimbursement := { expense with withinCompanyBusiness := .no }
def noReimbursement : Reimbursement := { expense with eligibleUnder716 := .no }
def reimbursementOpen : Reimbursement := { expense with eligibleUnder716 := .unknown }

def due : Observation := .occurred ⟨date("2026-03-20"),700⟩
def latePayment : Observation := .occurred ⟨date("2026-03-24"),0⟩
def contribution : Withholding := ⟨"Zahlung",100000,.yes,.contribution .yes due latePayment,.yes,.yes⟩
def onTime : Withholding := { contribution with cause := .contribution .yes due due }
def pending : Withholding := { contribution with cause := .contribution .yes due .absent }
def nonAgreed : Withholding := { contribution with cause := .contribution .no due .absent }
def paymentOpen : Withholding := { contribution with cause := .contribution .yes due .unknown }
def future : Withholding := { contribution with cause := .contribution .yes (.occurred ⟨date("2027-01-01"),0⟩) .absent }
def receipts : Withholding := { contribution with cause := .companyReceipt .yes due latePayment }
def privateReceipts : Withholding := { receipts with cause := .companyReceipt .no due latePayment }
def deliveredOnTime : Withholding := { receipts with cause := .companyReceipt .yes due due }
def withdrawn : Observation := .occurred ⟨date("2026-03-22"),0⟩
def selfWithdrawal : Withholding := { contribution with cause := .withdrawal .no .yes withdrawn }
def permissibleWithdrawal : Withholding := { selfWithdrawal with cause := .withdrawal .yes .yes withdrawn }
def businessWithdrawal : Withholding := { selfWithdrawal with cause := .withdrawal .no .no withdrawn }
def noAdditionalLoss : Withholding := { contribution with furtherLossIsProven := .no }
def extraLossOpen : Withholding := { contribution with requirementsOfFurtherDamages := .unknown }
def nonLiquid : Withholding := { contribution with actualLiquidFunds := .no }

set_option maxHeartbeats 600000

theorem reimbursement_bears_five_percent_from_incurrence_when_eligible :
    (expense.commercialRateApplies context).established ∧ (loss.commercialRateApplies context).established ∧
    (privateExpense.commercialRateApplies context).established false ∧ (noReimbursement.commercialRateApplies context).established false ∧
    expense.interestStart context = some (date("2026-02-11")) ∧
    (AccrualSlice.amountCents ⟨1,100000⟩ = some 5000) ∧
    (AccrualSlice.amountCents ⟨mkRat 1 4,100000⟩ = some 1250) := by decide

theorem late_contribution_bears_interest_from_due_date_even_after_payment :
    (contribution.owesInterest context).established ∧ contribution.interestStart context = some (date("2026-03-20")) ∧
    (pending.owesInterest context).established ∧ (onTime.owesInterest context).established false ∧
    (nonAgreed.owesInterest context).established false ∧ (future.owesInterest context).established false ∧
    !((paymentOpen.owesInterest context).established || (paymentOpen.owesInterest context).established false) := by decide

theorem only_company_receipts_and_unpermitted_self_withdrawals_qualify :
    (receipts.owesInterest context).established ∧ receipts.interestStart context = some (date("2026-03-20")) ∧
    (privateReceipts.owesInterest context).established false ∧ (deliveredOnTime.owesInterest context).established false ∧
    (selfWithdrawal.owesInterest context).established ∧ selfWithdrawal.interestStart context = some (date("2026-03-22")) ∧
    (permissibleWithdrawal.owesInterest context).established false ∧
    (businessWithdrawal.owesInterest context).established false := by decide

theorem additional_damages_require_distinct_proven_loss :
    (contribution.furtherDamages context).established ∧ (noAdditionalLoss.furtherDamages context).established false ∧
    !((extraLossOpen.furtherDamages context).established || (extraLossOpen.furtherDamages context).established false) := by decide

private def row (id details : String) (c : Context) (r : Reimbursement := expense)
    (w : Withholding := contribution) : BGB.PackageCase :=
  let check := c.company.assessment
  let applies := w.owesInterest c
  ⟨"hgb-partnership-interest-" ++ id,details,[
    check.finding reimbursementSource [reimbursementSource] "Die Gesellschaft schuldet für die ersatzfähige Aufwendung oder den Verlust fünf Prozent Jahreszinsen"
      (r.commercialRateApplies c),
    check.finding contributionSource [contributionSource] "Für den verspäteten Beitrag fallen Zinsen ab dem Fälligkeitstag an"
      (.all [.check "Der Fall betrifft einen Beitrag" (w.cause.source == contributionSource),applies]),
    check.finding cashDeliverySource [cashDeliverySource] "Für verspätet abgelieferte Gesellschaftsgelder fallen Zinsen ab dem Fälligkeitstag an"
      (.all [.check "Der Fall betrifft eingenommene Gesellschaftsgelder" (w.cause.source == cashDeliverySource),applies]),
    check.finding withdrawalSource [withdrawalSource] "Für die unbefugte Entnahme fallen Zinsen ab dem Tag der Entnahme an"
      (.all [.check "Der Fall betrifft eine Entnahme" (w.cause.source == withdrawalSource),applies]),
    check.finding furtherLossSource [furtherLossSource] "Die Gesellschaft kann den verbleibenden nachgewiesenen Schaden zusätzlich geltend machen"
      (w.furtherDamages c)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "reimbursable-expense" "Die Gesellschaft schuldet Zinsen auf die ersatzfähige Aufwendung eines Gesellschafters." context,
  row "reimbursable-loss" "Ein ersatzfähiger Verlust aus der Geschäftsbesorgung ist zu verzinsen." context (r := loss),
  row "private-expense" "Die Aufwendung erfolgte für private Zwecke." context (r := privateExpense),
  row "not-reimbursable" "Für die Aufwendung schuldet die Gesellschaft nach § 716 BGB keine Verzinsung." context (r := noReimbursement),
  row "reimbursement-open" "Ob eine ersatzfähige Aufwendung oder ein ersatzfähiger Verlust vorliegt, steht noch nicht fest." context (r := reimbursementOpen),
  row "different-company" "Die beteiligte Person gehört zu einer anderen Gesellschaft." differentCompany,
  row "statutory-scope-open" "Die Wirkung einer abweichenden Vereinbarung auf den gesetzlichen Zinsanspruch steht noch nicht fest." contractualScopeOpen,
  row "on-time-contribution" "Der Geldbeitrag wird pünktlich eingezahlt." context (w := onTime),
  row "unpaid-contribution" "Der vereinbarte Geldbeitrag ist fällig und noch nicht bezahlt." context (w := pending),
  row "no-contribution-agreement" "Die angebliche Einlagezahlung wurde nicht vereinbart." context (w := nonAgreed),
  row "payment-open" "Ob der Beitrag pünktlich eingezahlt wurde, steht noch nicht fest." context (w := paymentOpen),
  row "not-yet-due" "Die vereinbarte Einlage ist noch nicht fällig." context (w := future),
  row "late-cash-delivery" "Eingenommenes Gesellschaftsgeld wird verspätet an die Kasse abgeliefert." context (w := receipts),
  row "private-receipts" "Das eingenommene Geld steht dem Gesellschafter selbst zu." context (w := privateReceipts),
  row "receipts-on-time" "Die Einnahmen der Gesellschaft werden pünktlich an die Gesellschaftskasse abgeliefert." context (w := deliveredOnTime),
  row "unauthorized-self-withdrawal" "Der Gesellschafter entnimmt Geld aus der Gesellschaftskasse ohne Erlaubnis für sich." context (w := selfWithdrawal),
  row "permitted-withdrawal" "Die Entnahme aus der Gesellschaftskasse ist erlaubt." context (w := permissibleWithdrawal),
  row "withdrawal-for-company" "Die Entnahme dient der Gesellschaft." context (w := businessWithdrawal),
  row "no-extra-damage" "Über die Zinsen hinaus ist der Gesellschaft kein weiterer Schaden entstanden." context (w := noAdditionalLoss),
  row "extra-damage-open" "Die weiteren Voraussetzungen des Schadensersatzanspruchs sind noch nicht geklärt." context (w := extraLossOpen),
  row "non-liquid-asset" "Der Vorgang betrifft keine liquiden Gesellschaftsmittel." context (w := nonLiquid)
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-interest","Zinsen auf Aufwendungen, Verluste und vorenthaltene Gesellschaftsgelder nach § 119 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipInterest
