import GermanLegalLean.Statutes.HGB.CurrentAccount
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CurrentAccount
namespace Examples

open CommercialTransaction.Examples (merchant customer assessment)

def account : Relation :=
  ⟨"Kontokorrent R",assessment,merchant,customer.id,.occurred ⟨date("2026-03-10"),0⟩,.yes,.yes,.yes⟩
def balance : Balance := ⟨merchant.id,some (10000 + 2000)⟩
def closing : Closing := ⟨account,.occurred ⟨date("2026-06-30"),83500⟩,.yes,balance⟩
def termination : Termination := ⟨account,.occurred ⟨date("2026-08-17"),31200⟩,.yes,.no⟩
def unilateralLedger := { account with mutualBusiness := .no }
def noPeriodicSettlement := { account with regularNettingAndBalance := .no }
def relationOpen := { account with includesClaimsPerformancesAndInterest := .unknown }
def interimStatement := { closing with rendered := .no }
def closureOpen := { closing with closed := .unknown }
def noSurplus := { balance with surplusMinor := some 0 }
def surplusOpen := { balance with surplusMinor := none }
def wrongClaimant := { balance with claimant := "Kontofremder Gläubiger" }
def agreedRestriction := { termination with defaultRightModified := .yes }
def noTermination := { termination with declared := .absent }

set_option maxHeartbeats 600000

theorem a_merchant_and_the_periodic_mutual_settlement_are_required :
    account.isCurrentAccount.established ∧ unilateralLedger.isCurrentAccount.established false ∧
    noPeriodicSettlement.isCurrentAccount.established false ∧
    !(relationOpen.isCurrentAccount.established || relationOpen.isCurrentAccount.established false) := by decide

theorem interest_begins_at_closing_on_the_whole_net_balance :
    closing.surplusInterest.established ∧ closing.interestBaseMinor = some 12000 ∧
    closing.accrualStart.map (fun t => t.second.val) = some 0 ∧
    interimStatement.surplusInterest.established false ∧
    ({ closing with balance := noSurplus }).surplusInterest.established false ∧
    ({ closing with balance := wrongClaimant }).surplusInterest.established false := by decide

theorem one_annual_closing_is_the_default_failing_an_alternative :
    (account.annualClosing .no).established ∧ (account.annualClosing .yes).established false ∧
    !((account.annualClosing .disputed).established || (account.annualClosing .disputed).established false) := by decide

theorem mid_period_termination_creates_payment_claim_only_for_a_resulting_surplus :
    termination.ordinaryTermination.established ∧ (termination.paymentAfterTermination balance .yes).established ∧
    (termination.paymentAfterTermination noSurplus .yes).established false ∧
    (termination.paymentAfterTermination balance .no).established false ∧
    agreedRestriction.ordinaryTermination.established false ∧ noTermination.ordinaryTermination.established false ∧
    !((termination.paymentAfterTermination surplusOpen .yes).established ||
      (termination.paymentAfterTermination surplusOpen .yes).established false) := by decide

private def row (id description : String) (c : Closing) (schedule : Evidence) (t : Termination)
    (balanceAfter : Balance) (resulting : Evidence) : BGB.PackageCase :=
  let check := c.account.assess
  ⟨"hgb-current-account-" ++ id,description,[
    check.finding definitionSource [definitionSource] "Die Geschäftsverbindung ist eine laufende Rechnung" c.account.isCurrentAccount,
    check.finding interestSource [interestSource] "Der ganze Überschuss ist ab dem Tag des Rechnungsabschlusses zu verzinsen"
      c.surplusInterest,
    check.finding periodSource [periodSource] "Die laufende Rechnung wird nach der gesetzlichen Grundregel jährlich einmal abgeschlossen"
      (c.account.annualClosing schedule),
    check.finding terminationSource [terminationSource] "Die laufende Rechnung wurde nach der gesetzlichen Zweifelsregel gekündigt"
      t.ordinaryTermination,
    check.finding paymentSource [paymentSource] "Der Berechtigte kann Zahlung des sich aus dieser Kündigung ergebenden Überschusses verlangen"
      (t.paymentAfterTermination balanceAfter resulting)
  ],check.asOf.tick?,[],[]⟩

def cases := [
  row "closing-includes-interest" "Der Rechnungsabschluss weist 120 Euro Überschuss aus. Davon entfallen 20 Euro auf eingestellte Zinsen."
    closing .no termination balance .yes,
  row "one-sided-record" "Ein einseitiges Forderungsbuch erfasst keine beiderseitigen Ansprüche."
    { closing with account := unilateralLedger } .no { termination with account := unilateralLedger } balance .no,
  row "no-periodic-settlement" "Die Parteien rechnen ohne regelmäßige Saldenfeststellung ab."
    { closing with account := noPeriodicSettlement } .no { termination with account := noPeriodicSettlement } balance .no,
  row "account-open" "Ob das Verhältnis die nötigen Bestandteile einer laufenden Rechnung erfasst, ist ungeklärt."
    { closing with account := relationOpen } .no { termination with account := relationOpen } balance .yes,
  row "interim-statement" "Ein zwischendurch erstellter Kontoauszug ist noch kein Rechnungsabschluss."
    interimStatement .no termination balance .yes,
  row "closure-open" "Ob ein Rechnungsabschluss vorliegt, bleibt offen."
    closureOpen .no termination balance .yes,
  row "different-schedule" "Die Parteien haben einen abweichenden Abschlussrhythmus bestimmt."
    closing .yes termination balance .yes,
  row "schedule-disputed" "Die Parteien streiten, ob sie eine abweichende Abrechnungsperiode bestimmt haben."
    closing .disputed termination balance .yes,
  row "zero-balance" "Weder der Abschluss noch die Abrechnung nach der Kündigung weist einen Überschuss aus."
    { closing with balance := noSurplus } .no termination noSurplus .yes,
  row "mid-period-termination" "Das Kontokorrent wird in einer laufenden Periode gekündigt. Aus dieser Kündigung ergibt sich ein Überschuss."
    closing .no termination balance .yes,
  row "restricted-termination" "Eine bindende Abweichung beschränkt das Kündigungsrecht während der laufenden Periode."
    closing .no agreedRestriction balance .yes,
  row "no-termination" "Es liegt ein positiver Abschlusssaldo vor. Eine Kündigung wurde nicht erklärt."
    closing .no noTermination balance .no,
  row "termination-balance-open" "Die Kündigung ist wirksam. Ob sich daraus ein Überschuss ergibt, ist ungeklärt."
    closing .no termination surplusOpen .yes,
  row "balance-from-earlier-period" "Der angegebene Überschuss stammt aus einem früheren Abschluss."
    closing .no termination balance .no
]

end Examples

def package : BGB.Package :=
  ⟨"current-account","Kontokorrent, Saldozinsen und Kündigung nach § 355 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CurrentAccount
