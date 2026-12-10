import GermanLegalLean.Statutes.HGB.InterestFromMaturity
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.InterestFromMaturity
namespace Examples

open CommercialTransaction.Examples (merchant secondMerchant customer deal assessment)

def base : Review := ⟨assessment,deal,merchant,secondMerchant,.yes,.occurred ⟨date("2026-04-04"),43200⟩,.no,.no⟩
def atMaturity := { base with assess := { base.assess with asOf := ⟨date("2026-04-04"),43200⟩ } }
def beforeMaturity := { base with assess := { base.assess with asOf := ⟨date("2026-04-03"),0⟩ } }
def unilateral := { base with debtor := customer }
def interestClaim := { base with isInterestClaim := .yes }
def excluded := { base with excludedByAgreement := .yes }
def unrelated := { base with claimFromDeal := .no }
def dueOpen := { base with maturity := .unknown }
def principalDisputed := { base with isInterestClaim := .disputed }

set_option maxHeartbeats 600000

theorem interest_begins_on_the_calendar_day_of_maturity :
    atMaturity.interestFromMaturity.established ∧ beforeMaturity.interestFromMaturity.established false ∧
    atMaturity.accrualStart.map (fun time => time.second.val) = some 0 := by decide

theorem mature_claim_must_come_from_bilateral_business_and_remain_unexcluded :
    base.interestFromMaturity.established ∧ unilateral.interestFromMaturity.established false ∧
    unrelated.interestFromMaturity.established false ∧ excluded.interestFromMaturity.established false := by decide

theorem section_353_confers_no_compound_interest :
    base.compoundInterestBar.established false ∧ interestClaim.compoundInterestBar.established ∧
    interestClaim.interestFromMaturity.established false ∧
    !(principalDisputed.compoundInterestBar.established || principalDisputed.compoundInterestBar.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.assess
  ⟨"hgb-interest-from-maturity-" ++ id,description,[
    check.finding maturitySource [maturitySource] "Für die Forderung können ab dem Fälligkeitstag Zinsen verlangt werden"
      r.interestFromMaturity,
    check.finding compoundSource [compoundSource] "Zinseszinsen sind auf Grundlage von § 353 ausgeschlossen"
      r.compoundInterestBar
  ],check.asOf.tick?,[],[]⟩

def cases := [
  row "maturity-day" "Eine Forderung aus dem beiderseitigen Handelsgeschäft ist am Prüfdatum fällig geworden." atMaturity,
  row "premature" "Der Fälligkeitstag steht am Prüftag noch bevor." beforeMaturity,
  row "principal" "Die fällige Hauptforderung entstammt dem Handelsgeschäft beider Kaufleute." base,
  row "unilateral" "Nur der Gläubiger handelt im Betrieb seines Handelsgewerbes." unilateral,
  row "interest-claim" "Der Gläubiger fordert Fälligkeitszinsen auf eine Zinsforderung." interestClaim,
  row "exclusion" "Die Parteien haben Fälligkeitszinsen wirksam abbedungen." excluded,
  row "unrelated" "Die Forderung entstammt einem anderen Rechtsverhältnis." unrelated,
  row "maturity-open" "Der Fälligkeitstag ist nicht belegt." dueOpen,
  row "claim-disputed" "Die Parteien streiten darüber, ob die Forderung Zinsen umfasst." principalDisputed
]

end Examples

def package : BGB.Package :=
  ⟨"interest-from-maturity","Fälligkeitszinsen unter Kaufleuten nach § 353 HGB",Examples.cases⟩

end GermanLegalLean.HGB.InterestFromMaturity
