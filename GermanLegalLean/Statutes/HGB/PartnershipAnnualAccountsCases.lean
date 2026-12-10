import GermanLegalLean.Statutes.HGB.PartnershipAnnualAccounts
import GermanLegalLean.Statutes.HGB.PartnershipManagementCases

namespace GermanLegalLean.HGB.PartnershipAnnualAccounts
namespace Examples

open Std.Internal (mkRat)

def governance := PartnershipManagement.Examples.byLaw
def manager := PartnershipManagement.Examples.office.partner
def second := PartnershipManagement.Examples.colleague.partner
def third := PartnershipManagement.Examples.third.partner
def assigned := PartnershipManagement.Examples.joint
def year : FiscalYear := ⟨"Geschäftsjahr 2026",⟨date("2026-06-30"),86399⟩⟩
def profit : Accounts :=
  ⟨governance.companyId,year.id,"JA 2026",.occurred ⟨date("2026-09-10"),0⟩,.yes,.yes,10000,.yes⟩
def loss : Accounts := { profit with netCents := -30000 }
def zero : Accounts := { profit with netCents := 0 }
def incompleteAccounts : Accounts := { profit with incomeStatement := .no }
def noBalance : Accounts := { profit with balanceSheet := .no }
def notPrepared : Accounts := { profit with prepared := .absent }
def wrongYear : Accounts := { profit with fiscalYearId := "2025" }
def futureYear : FiscalYear := { year with closes := ⟨date("2026-12-31"),86399⟩ }
def profitUnknown : Accounts := { profit with netAmountProven := .unknown }
def differentPreparationTime : Accounts := { profit with prepared := .occurred ⟨date("2026-05-01"),0⟩ }

def shares : Distribution :=
  ⟨.agreed [⟨manager,3⟩,⟨second,1⟩],.agreed [⟨manager,1⟩,⟨second,4⟩],.yes⟩
def contributionRatio : Distribution := { shares with participation := .absent }
def equal : Distribution := { contributionRatio with agreedContributionValues := .absent }
def unclear : Distribution := { shares with participation := .unknown }
def unclearContributions : Distribution := { equal with agreedContributionValues := .disputed }
def partialTerms : Distribution := { shares with participation := .agreed [⟨manager,1⟩] }
def emptyRatio : Distribution := { shares with participation := .agreed [⟨manager,0⟩,⟨second,0⟩] }
def splitCents : Distribution := { shares with participation := .agreed [⟨manager,1⟩,⟨second,2⟩] }
def excluded : Distribution := { shares with participation := .agreed [⟨manager,0⟩,⟨second,1⟩] }
def contractDifferent : Distribution := { shares with statuteApplies := .no }
def account : CapitalAccount := ⟨manager,8000,.yes⟩
def unknownOpening : CapitalAccount := { account with openingAmountProven := .unknown }

set_option maxHeartbeats 650000

theorem managers_owe_preparation_to_company_and_both_components_are_required :
    (profit.preparationOwedBy governance year manager).established ∧
    (profit.preparationOwedBy governance year second).established ∧
    (profit.preparationOwedBy assigned year third).established false ∧
    (profit.preparationOwedBy governance futureYear manager).established false ∧
    (profit.complete governance year preparationSource).established ∧
    (incompleteAccounts.complete governance year preparationSource).established false ∧
    (noBalance.complete governance year preparationSource).established false ∧
    (differentPreparationTime.complete governance year preparationSource).established false := by decide

theorem ratios_use_agreement_then_agreed_contributions_then_equal_parts :
    profit.shareCents governance year shares manager = some 7500 ∧
    profit.shareCents governance year shares second = some 2500 ∧
    profit.shareCents governance year contributionRatio manager = some 2000 ∧
    profit.shareCents governance year equal manager = some 5000 ∧
    profit.shareCents governance year splitCents manager = some (mkRat 10000 3) ∧
    profit.shareCents governance year unclear manager = none ∧
    profit.shareCents governance year unclearContributions manager = none ∧
    profit.shareCents governance year partialTerms manager = none ∧
    profit.shareCents governance year emptyRatio manager = none := by decide

theorem capital_adjustment_is_exact_and_signed :
    account.afterAllocation profit governance year shares = some 15500 ∧
    account.afterAllocation loss governance year shares = some (-14500) ∧
    account.afterAllocation zero governance year shares = some 8000 ∧
    account.afterAllocation profit governance year excluded = some 8000 ∧
    unknownOpening.afterAllocation profit governance year shares = none ∧
    (account.adjustsInDirection profit governance year shares true).established ∧
    (account.adjustsInDirection loss governance year shares false).established ∧
    (account.adjustsInDirection profit governance year excluded true).established false := by decide

private def row (id details : String) (g : PartnershipManagement.Governance) (a : Accounts)
    (d : Distribution := shares) (f : FiscalYear := year) (c : CapitalAccount := account) : BGB.PackageCase :=
  let check := g.company.assessment
  ⟨"hgb-partnership-annual-accounts-" ++ id,details,[
    check.finding preparationSource [preparationSource] "Der geschäftsführungsbefugte Gesellschafter schuldet der Gesellschaft die Aufstellung"
      (a.preparationOwedBy g f c.partner),
    check.finding "complete-accounts" [preparationSource] "Bilanz und Gewinn- und Verlustrechnung sind für das Geschäftsjahr aufgestellt"
      (a.complete g f preparationSource),
    check.finding allocationSource [allocationSource] "Das Ergebnis wird für jeden Gesellschafter nach dem maßgeblichen Verhältnis ermittelt"
      (a.determinesShares g f d),
    check.finding creditSource [creditSource] "Der Gewinnanteil erhöht den Kapitalanteil"
      (c.adjustsInDirection a g f d true),
    check.finding debitSource [debitSource] "Der Verlustanteil mindert den Kapitalanteil"
      (c.adjustsInDirection a g f d false)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agreed-participation" "Beteiligungsquoten gehen abweichenden Beitragswerten vor." governance profit,
  row "second-partner" "Auch der zweite Geschäftsführer schuldet die Aufstellung und erhält seinen eigenen Gewinnanteil." governance profit (c := { account with partner := second }),
  row "contribution-ratio" "Bei fehlender Beteiligungsquote gelten die vereinbarten Beitragswerte." governance profit (d := contributionRatio),
  row "equal-parts" "Weder Beteiligungsquoten noch Beitragswerte sind vereinbart." governance profit (d := equal),
  row "fractional-cent" "Die Ergebniszuteilung bei einer Drittelquote wird exakt ermittelt." governance profit (d := splitCents),
  row "partial-agreement" "Die belegten Quoten erfassen nicht alle Gesellschafter." governance profit (d := partialTerms),
  row "zero-ratio" "Die angegebenen Gewichte haben keine positive Summe." governance profit (d := emptyRatio),
  row "zero-share" "Die wirksam vereinbarte Quote lässt den konkreten Gesellschafter ohne Gewinnanteil." governance profit (d := excluded),
  row "ratio-open" "Es ist offen, ob eine Beteiligungsquote vereinbart wurde." governance profit (d := unclear),
  row "contribution-open" "Die Beitragswerte sind bei fehlender Beteiligungsquote streitig." governance profit (d := unclearContributions),
  row "different-contractual-rule" "Die gesetzliche Verteilungsregel ist wirksam abbedungen." governance profit (d := contractDifferent),
  row "profit-loss-missing" "Zum Geschäftsjahr fehlt die Gewinn- und Verlustrechnung." governance incompleteAccounts,
  row "balance-sheet-missing" "Der Jahresabschluss enthält keine Bilanz." governance noBalance,
  row "accounts-not-prepared" "Ein Jahresabschluss wurde noch nicht aufgestellt." governance notPrepared,
  row "unresolved-net-amount" "Die Höhe des abzurechnenden Ergebnisses ist ungeklärt." governance profitUnknown,
  row "unappointed-partner" "Eine Gesellschafterin ohne Geschäftsführungsbefugnis schuldet die Aufstellung nicht persönlich." assigned profit (d := equal) (c := { account with partner := third }),
  row "another-fiscal-year" "Die vorgelegten Unterlagen betreffen ein anderes Geschäftsjahr." governance wrongYear,
  row "not-yet-closed" "Der Prüfzeitpunkt liegt noch vor dem Jahresabschlussstichtag." governance profit (f := futureYear),
  row "loss" "Der Verlust übersteigt den Ausgangskapitalanteil und wird davon abgeschrieben." governance loss,
  row "balanced-result" "Das Jahresergebnis ist genau null und verändert den Kapitalanteil nicht." governance zero
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-annual-accounts","Jahresabschluss und Gewinn- oder Verlustanteile nach § 120 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipAnnualAccounts
