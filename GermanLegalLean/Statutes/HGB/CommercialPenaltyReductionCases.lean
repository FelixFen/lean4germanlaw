import GermanLegalLean.Statutes.HGB.CommercialPenaltyReduction
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialPenaltyReduction
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant,
    .yes, .yes, .no, .yes, .yes, .no⟩
def privatePromise : Review := { base with promisor := CommercialTransaction.Examples.privateMerchant }
def customerPromise : Review := { base with promisor := CommercialTransaction.Examples.customer }
def otherClaim : Review := { base with isContractualPenalty := .no }
def paid : Review := { privatePromise with paymentMade := .yes }
def noApplication : Review := { privatePromise with applicationForReduction := .no }
def extraordinary : Review := { base with extraordinaryDisproportion := .yes }
def notPayable : Review := { extraordinary with becamePayable := .no }
def businessOpen : Review := { base with promisor := CommercialTransaction.Examples.unclearRelationship }
def extremeOpen : Review := { base with extraordinaryDisproportion := .disputed }

set_option maxHeartbeats 600000

theorem exclusion_depends_on_the_promisors_own_commercial_transaction :
    base.reductionExcluded.established ∧ base.reductionUnderBgb343.established false ∧
    privatePromise.reductionExcluded.established false ∧ customerPromise.reductionExcluded.established false ∧
    otherClaim.reductionExcluded.established false := by decide

theorem ordinary_reduction_and_good_faith_follow_different_conditions :
    privatePromise.reductionUnderBgb343.established ∧ paid.reductionUnderBgb343.established false ∧
    noApplication.reductionUnderBgb343.established false ∧ base.furtherControlUnderGoodFaith.established false ∧
    extraordinary.furtherControlUnderGoodFaith.established ∧ notPayable.furtherControlUnderGoodFaith.established false := by decide

theorem commercial_status_and_extraordinary_disproportion_can_remain_open :
    !(businessOpen.reductionExcluded.established || businessOpen.reductionExcluded.established false) ∧
    !(businessOpen.reductionUnderBgb343.established || businessOpen.reductionUnderBgb343.established false) ∧
    !(extremeOpen.furtherControlUnderGoodFaith.established ||
      extremeOpen.furtherControlUnderGoodFaith.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.promise.assessment
  ⟨"hgb-commercial-penalty-reduction-" ++ id, details, [
    check.finding exclusionSource [exclusionSource] "Die Herabsetzung nach § 343 BGB ist nach § 348 HGB ausgeschlossen"
      r.reductionExcluded,
    check.finding "ordinary-reduction" [exclusionSource] "Die Voraussetzungen einer Herabsetzung nach § 343 BGB sind erfüllt"
      r.reductionUnderBgb343,
    check.finding "good-faith-control" [exclusionSource] "Die Vertragsstrafe unterliegt der weitergehenden Kontrolle nach § 242 BGB"
      r.furtherControlUnderGoodFaith], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "merchant-promisor" "Der Kaufmann verspricht die Vertragsstrafe in seinem Handelsgewerbe. Sie ist unverhältnismäßig hoch." base,
  row "private-promise" "Der Kaufmann verspricht die Strafe privat und beantragt die Herabsetzung der unverhältnismäßigen Strafe." privatePromise,
  row "non-merchant-promisor" "Ein nichtkaufmännischer Schuldner verspricht die Vertragsstrafe." customerPromise,
  row "other-claim" "Bei der Forderung handelt es sich nachweislich um keine Vertragsstrafe." otherClaim,
  row "already-paid" "Der private Schuldner hat die Vertragsstrafe bereits entrichtet." paid,
  row "no-application" "Der private Schuldner hat keinen Herabsetzungsantrag gestellt." noApplication,
  row "extraordinary-disproportion" "Die verwirkte Vertragsstrafe steht in einem außerordentlichen Missverhältnis zur Zuwiderhandlung." extraordinary,
  row "not-payable" "Die zugesagte Vertragsstrafe ist noch nicht verwirkt." notPayable,
  row "commercial-status-open" "Der betriebliche Bezug des Strafversprechens ist ungeklärt." businessOpen,
  row "extraordinary-disproportion-open" "Ob ein außerordentliches Missverhältnis besteht, bleibt zwischen den Parteien streitig." extremeOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-penalty-reduction", "Vertragsstrafen im Handelsgewerbe nach § 348 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialPenaltyReduction
