import GermanLegalLean.Statutes.HGB.CommercialGuaranteeDefence
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialGuaranteeDefence
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant, .guarantee, .yes, .no, .yes⟩
def creditOrder : Review := { base with basis := .creditOrder }
def privateGuarantee : Review := { base with guarantor := CommercialTransaction.Examples.privateMerchant }
def privateCreditOrder : Review := { privateGuarantee with basis := .creditOrder }
def aktgGuarantee : Review := { base with underAktg303 := .yes }
def generalException : Review := { aktgGuarantee with generalDefenceAvailable := .no }
def otherBasis : Review := { base with basis := .other }
def noObligation : Review := { base with guaranteeObligationExists := .no }
def basisOpen : Review := { base with basis := .unresolved }
def aktgOpen : Review := { base with underAktg303 := .unknown }

set_option maxHeartbeats 600000

theorem guarantee_and_credit_order_are_separate_commercial_paths :
    base.guaranteeDefenceExcluded.established ∧ base.creditOrderDefenceExcluded.established false ∧
    creditOrder.creditOrderDefenceExcluded.established ∧ creditOrder.guaranteeDefenceExcluded.established false ∧
    privateGuarantee.guaranteeDefenceExcluded.established false ∧
    privateCreditOrder.creditOrderDefenceExcluded.established false ∧ otherBasis.mayRaiseDefence.established false := by decide

theorem aktg_exception_preserves_the_general_requirements_for_the_defence :
    aktgGuarantee.guaranteeDefenceExcluded.established false ∧ aktgGuarantee.mayRaiseDefence.established ∧
    generalException.mayRaiseDefence.established false ∧ privateGuarantee.mayRaiseDefence.established ∧
    privateCreditOrder.mayRaiseDefence.established ∧ base.mayRaiseDefence.established false ∧
    creditOrder.mayRaiseDefence.established false ∧ noObligation.guaranteeDefenceExcluded.established false := by decide

theorem unresolved_basis_or_aktg_exception_leaves_defence_open :
    !(basisOpen.guaranteeDefenceExcluded.established || basisOpen.guaranteeDefenceExcluded.established false) ∧
    !(basisOpen.creditOrderDefenceExcluded.established || basisOpen.creditOrderDefenceExcluded.established false) ∧
    !(aktgOpen.mayRaiseDefence.established || aktgOpen.mayRaiseDefence.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-guarantee-defence-" ++ id, details, [
    check.finding guaranteeSource [guaranteeSource] "Die Handelsbürgschaft schließt die Einrede der Vorausklage aus"
      r.guaranteeDefenceExcluded,
    check.finding creditOrderSource [creditOrderSource] "Der kaufmännische Kreditauftrag schließt die Einrede der Vorausklage aus"
      r.creditOrderDefenceExcluded,
    check.finding "defence-available" [guaranteeSource,creditOrderSource]
      "Der Bürge kann im geprüften Fall die Einrede der Vorausklage erheben" r.mayRaiseDefence
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "commercial-guarantee" "Ein Kaufmann übernimmt eine wirksame Bürgschaft in seinem Handelsgewerbe." base,
  row "commercial-credit-order" "Ein Kaufmann haftet aus einem in seinem Handelsgewerbe erteilten Kreditauftrag." creditOrder,
  row "private-guarantee" "Der Kaufmann übernimmt die Bürgschaft außerhalb seines Handelsgewerbes." privateGuarantee,
  row "private-credit-order" "Der Kaufmann erteilt den Kreditauftrag außerhalb seines Handelsgewerbes." privateCreditOrder,
  row "aktg-security" "Ein Bürge wird nach § 303 Abs. 3 AktG anstelle einer Sicherheitsleistung gestellt." aktgGuarantee,
  row "other-statutory-exclusion" "Die Bürgschaft fällt unter § 303 Abs. 3 AktG. Ein Ausschlussgrund nach dem BGB liegt vor." generalException,
  row "other-basis" "Die geprüfte Haftung beruht weder auf Bürgschaft noch auf Kreditauftrag." otherBasis,
  row "no-guarantee-obligation" "Eine Haftung als Bürge ist aus dem erklärten Geschäft nicht entstanden." noObligation,
  row "basis-open" "Der rechtliche Grund der vermuteten Bürgenhaftung ist offen." basisOpen,
  row "aktg-exception-open" "Ob die Bürgschaft nach § 303 Abs. 3 AktG anstelle einer Sicherheit gestellt wurde, ist ungeklärt." aktgOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-guarantee-defence", "Einrede der Vorausklage nach § 349 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialGuaranteeDefence
