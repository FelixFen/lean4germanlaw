import GermanLegalLean.Statutes.HGB.CommercialInterestRate
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialInterestRate
namespace Examples

open CommercialTransaction.Examples (deal merchant secondMerchant customer unclearRelationship)

def bilateral : Review := ⟨deal,merchant,secondMerchant,.statutory,.yes,.no⟩
def unilateral := { bilateral with debtor := customer }
def defaultInterest := { bilateral with basis := .defaultInterest }
def notOwed := { bilateral with interestOwed := .no }
def promised := { bilateral with basis := .promised }
def rateAgreed := { promised with rateSpecified := .yes }
def agreementOpen := { promised with rateSpecified := .disputed }
def unilateralCode := { unilateral with basis := .thisCode }
def codeSpecified := { unilateralCode with rateSpecified := .yes }
def codeDutyOpen := { unilateralCode with interestOwed := .unknown }
def tradeOpen := { bilateral with creditor := unclearRelationship }
def dutyOpen := { bilateral with interestOwed := .unknown }

set_option maxHeartbeats 600000

theorem statutory_rate_requires_bilateral_trade_and_existing_nondefault_interest :
    bilateral.statutoryRate.established ∧ bilateral.basisPoints = some 500 ∧
    unilateral.statutoryRate.established false ∧ defaultInterest.statutoryRate.established false ∧
    notOwed.statutoryRate.established false := by decide

theorem promise_without_a_rate_is_separate_from_an_agreed_rate :
    promised.promisedRate.established ∧ rateAgreed.promisedRate.established false ∧
    !(agreementOpen.promisedRate.established || agreementOpen.promisedRate.established false) := by decide

theorem the_hgb_residual_rate_does_not_require_bilateral_trade :
    unilateralCode.codeRate.established ∧ unilateralCode.basisPoints = some 500 ∧
    codeSpecified.codeRate.established false ∧ !(codeDutyOpen.codeRate.established || codeDutyOpen.codeRate.established false) ∧
    !(dutyOpen.applies.established || dutyOpen.applies.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-interest-rate-" ++ id,description,[
    check.finding statutorySource [statutorySource] "Die gesetzlichen Zinsen betragen fünf Prozent pro Jahr" r.statutoryRate,
    check.finding promiseSource [promiseSource] "Das Zinsversprechen ohne Zinsfuß führt zu fünf Prozent pro Jahr" r.promisedRate,
    check.finding codeSource [codeSource] "Die offene HGB-Zinsvorschrift führt zu fünf Prozent pro Jahr" r.codeRate
  ],check.asOf.tick?,[],[]⟩

def cases := [
  row "both-traders" "Eine gesetzliche Zinsverpflichtung außerhalb des Verzugs besteht aus einem beiderseitigen Handelsgeschäft." bilateral,
  row "non-merchant" "Das verzinste Geschäft ist nur für eine Partei ein Handelsgeschäft." unilateral,
  row "default-interest" "Die Schuld ist wegen Verzugs zu verzinsen." defaultInterest,
  row "no-interest-duty" "Die Schuld ist dem Grunde nach nicht zu verzinsen." notOwed,
  row "promised-without-rate" "Die Parteien haben Zinsen ohne Zinsfuß versprochen." promised,
  row "agreed-rate" "Die Parteien haben die Höhe der versprochenen Zinsen festgelegt." rateAgreed,
  row "agreement-disputed" "Die Parteien streiten über die Vereinbarung eines Zinsfußes." agreementOpen,
  row "hgb-open-rate" "Eine HGB-Vorschrift verpflichtet ohne Höhenangabe zu Zinsen für ein einseitiges Handelsgeschäft." unilateralCode,
  row "hgb-duty-open" "Ob die angeführte HGB-Vorschrift zur Zahlung von Zinsen verpflichtet, bleibt offen." codeDutyOpen,
  row "hgb-rate-specified" "Die HGB-Zinsvorschrift bestimmt die Höhe selbst." codeSpecified,
  row "business-status-open" "Der betriebliche Bezug auf Gläubigerseite bleibt ungeklärt." tradeOpen,
  row "duty-open" "Ob eine gesetzliche Zinsverpflichtung besteht, bleibt offen." dutyOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-interest-rate","Handelsrechtlicher Zinssatz nach § 352 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialInterestRate
