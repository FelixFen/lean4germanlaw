import GermanLegalLean.Statutes.HGB.InsuranceAgency

namespace GermanLegalLean.HGB.InsuranceAgency
namespace Examples

def assessment : CompanyRegister.Assessment := ⟨"Vertreterin Hansen",⟨date("2026-03-15"),0⟩,.yes⟩
def receipt : Receipt := ⟨"Police P","Rate 1","Klein",.occurred ⟨date("2026-03-10"),0⟩⟩
def paid : Review := ⟨assessment,.insurance,.yes,.yes,.no,.yes,.yes,.yes,"Police P","Klein","Rate 1",receipt⟩
def concluding : Review := { paid with entrustedToMediate := .no, entrustedToConclude := .yes }
def introducer : Review := { paid with entrustedToMediate := .no }
def openStatus : Review := { paid with commercialAgent := .disputed }
def goods : Review := { paid with sector := .other }
def otherPrincipal : Review := { paid with principalIsSectorProvider := .no }
def districtOnly : Review := { paid with attributableToAgent := .no }
def noContract : Review := { paid with concludedDealInMandate := .no }
def later : Review := { paid with receipt := { receipt with payment := .occurred ⟨date("2026-03-16"),0⟩ } }
def anotherRate : Review := { paid with receipt := { receipt with installment := "Rate 2" } }
def anotherContract : Review := { paid with contract := "Police Q" }
def paymentOpen : Review := { paid with receipt := { receipt with payment := .disputed } }
def savings : Review := { paid with sector := .buildingSociety, contract := "Bausparvertrag B", commissionBaseInstallment := "Provisionsauslösende Rate", receipt := ⟨"Bausparvertrag B","Provisionsauslösende Rate","Klein",receipt.payment⟩ }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem sector_and_appointment_determine_insurance_status :
    paid.insuranceAgent.established ∧ concluding.insuranceAgent.established ∧ introducer.insuranceAgent.established false ∧
    goods.insuranceAgent.established false ∧ !(openStatus.insuranceAgent.established || openStatus.insuranceAgent.established false) := by decide

theorem general_rules_apply_with_a_special_causation_requirement :
    paid.generalRegime.established ∧ otherPrincipal.generalRegime.established false ∧ paid.causalDeal.established ∧
    districtOnly.districtRuleExcluded.established ∧ goods.districtRuleExcluded.established false ∧ districtOnly.causalDeal.established false := by decide

theorem only_matching_and_timely_payment_opens_the_commission_claim :
    paid.commissionAccrued.established ∧ later.commissionAccrued.established false ∧ anotherRate.commissionAccrued.established false ∧
    anotherContract.commissionAccrued.established false ∧ !(paymentOpen.commissionAccrued.established || paymentOpen.commissionAccrued.established false) := by decide

theorem savings_contracts_follow_the_same_commission_test :
    savings.savingsAgent.established ∧ savings.insuranceAgent.established false ∧ savings.generalRegime.established ∧
    savings.commissionAccrued.established ∧ paid.savingsAgent.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-insurance-agency-" ++ id,details,[
    r.assessment.finding definitionSource [definitionSource] "Die Person ist Versicherungsvertreter." r.insuranceAgent,
    r.assessment.finding generalSource [generalSource] "Das allgemeine Handelsvertreterrecht gilt vorbehaltlich der Sonderregeln." r.generalRegime,
    r.assessment.finding causationSource [causationSource] "Dieses Geschäft ist auf die Tätigkeit des Vertreters zurückzuführen." r.causalDeal,
    r.assessment.finding districtSource [districtSource] "Der gesetzliche Provisionsanspruch wegen Bezirks- oder Kundenkreiszuweisung ist ausgeschlossen." r.districtRuleExcluded,
    r.assessment.finding premiumSource [premiumSource] "Der Provisionsanspruch ist mit der maßgebenden Zahlung entstanden." r.commissionAccrued,
    r.assessment.finding savingsSource [savingsSource] "Das Sonderregime gilt sinngemäß im Bauspargeschäft." r.savingsAgent],
    r.assessment.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "policy-mediation" "Vermittelte Police und zugehörige Erstprämie sind belegt." paid,
  row "concluding-authority" "Der Vertreter ist allein mit dem Abschluss von Versicherungsverträgen betraut." concluding,
  row "introducer" "Die Person weist nur Kontakte nach und ist nicht mit der Vermittlung oder dem Abschluss betraut." introducer,
  row "agency-status-open" "Die Selbständigkeit des Vertreters ist streitig." openStatus,
  row "ordinary-goods" "Die Vertretung betrifft den Warenhandel." goods,
  row "different-principal" "Der Vertrag besteht mit einem anderen Unternehmer als dem Versicherer." otherPrincipal,
  row "district-without-causation" "Im zugewiesenen Bezirk wird eine neue Police ohne zurechenbare Tätigkeit abgeschlossen." districtOnly,
  row "no-completed-business" "Die Versicherungsanfrage führte zu keinem Vertrag." noContract,
  row "later-premium" "Die Zahlung geht nach dem Stichtag ein." later,
  row "other-installment" "Die gezahlte Rate ist nicht die vertragliche Provisionsgrundlage." anotherRate,
  row "other-contract" "Der Zahlungseingang betrifft eine andere Police des Kunden." anotherContract,
  row "receipt-disputed" "Der Zahlungseingang des Versicherungsnehmers ist streitig." paymentOpen,
  row "savings-plan" "Der Bausparkassenvertreter vermittelt den Vertrag mit der zugehörigen provisionsbegründenden Zahlung." savings
]

end Examples

def package : BGB.Package :=
  ⟨"insurance-agency","Versicherungs- und Bausparkassenvertreter nach § 92 HGB",Examples.cases⟩

end GermanLegalLean.HGB.InsuranceAgency
