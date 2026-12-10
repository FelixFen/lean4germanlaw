import GermanLegalLean.Statutes.HGB.CommercialSecurityForm
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialSecurityForm
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant, .guarantee, .yes, .no, .no⟩
def abstractPromise : Review := { base with instrument := .abstractPromise }
def abstractAcknowledgement : Review := { base with instrument := .abstractAcknowledgement }
def declaratory : Review := { base with instrument := .other }
def privateGuarantee : Review := { base with declarant := CommercialTransaction.Examples.privateMerchant }
def privatePromise : Review := { privateGuarantee with instrument := .abstractPromise }
def privateAcknowledgement : Review := { privateGuarantee with instrument := .abstractAcknowledgement }
def otherFormMissing : Review := { base with otherFormRequired := .yes }
def otherFormMet : Review := { otherFormMissing with otherFormSatisfied := .yes }
def noAgreement : Review := { base with instrumentAgreedApartFromForm := .no }
def kindOpen : Review := { base with instrument := .unresolved }
def connectionOpen : Review := { base with declarant := CommercialTransaction.Examples.unclearRelationship }
def otherFormOpen : Review := { base with otherFormRequired := .unknown }

set_option maxHeartbeats 600000

theorem exceptions_follow_the_type_and_the_declarants_commercial_character :
    base.guaranteeFormWaived.established ∧ base.promiseFormWaived.established false ∧
    abstractPromise.promiseFormWaived.established ∧ abstractPromise.acknowledgementFormWaived.established false ∧
    abstractAcknowledgement.acknowledgementFormWaived.established ∧
    abstractAcknowledgement.guaranteeFormWaived.established false ∧ privateGuarantee.guaranteeFormWaived.established false ∧
    privatePromise.promiseFormWaived.established false ∧ privateAcknowledgement.acknowledgementFormWaived.established false ∧
    declaratory.noBarrierUnderCheckedFormRules.established false := by decide

theorem other_required_form_and_agreement_can_still_bar_the_instrument :
    base.noBarrierUnderCheckedFormRules.established ∧ otherFormMissing.guaranteeFormWaived.established ∧
    otherFormMissing.noBarrierUnderCheckedFormRules.established false ∧ otherFormMet.noBarrierUnderCheckedFormRules.established ∧
    noAgreement.guaranteeFormWaived.established ∧ noAgreement.noBarrierUnderCheckedFormRules.established false := by decide

theorem open_type_commercial_connection_or_other_form_can_leave_form_review_open :
    !(kindOpen.promiseFormWaived.established || kindOpen.promiseFormWaived.established false) ∧
    !(connectionOpen.guaranteeFormWaived.established || connectionOpen.guaranteeFormWaived.established false) ∧
    !(otherFormOpen.noBarrierUnderCheckedFormRules.established || otherFormOpen.noBarrierUnderCheckedFormRules.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-security-form-" ++ id, details, [
    check.finding guaranteeSource [guaranteeSource] "Die Formvorschriften aus § 766 Sätze 1 und 2 BGB gelten hier nicht"
      r.guaranteeFormWaived,
    check.finding promiseSource [promiseSource] "Die Formvorschriften aus § 780 BGB gelten hier nicht"
      r.promiseFormWaived,
    check.finding acknowledgementSource [acknowledgementSource] "Die Formvorschriften aus § 781 Sätze 1 und 2 BGB gelten hier nicht"
      r.acknowledgementFormWaived,
    check.finding "no-form-bar" [guaranteeSource,promiseSource,acknowledgementSource]
      "Für das vereinbarte Geschäft besteht kein Hindernis unter den geprüften Formerfordernissen"
      r.noBarrierUnderCheckedFormRules
    ], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "commercial-guarantee" "Im Betrieb erklärt ein Kaufmann eine Bürgschaft, die im Übrigen vereinbart ist." base,
  row "commercial-abstract-promise" "Ein Kaufmann gibt im Betrieb ein abstraktes Schuldversprechen ab." abstractPromise,
  row "commercial-abstract-acknowledgement" "Ein Kaufmann gibt im Betrieb ein abstraktes Schuldanerkenntnis ab." abstractAcknowledgement,
  row "declaratory-acknowledgement" "Die Erklärung ist nur deklaratorisch und fällt nicht unter § 781 BGB." declaratory,
  row "private-guarantee" "Der Kaufmann erklärt eine private Bürgschaft." privateGuarantee,
  row "private-promise" "Der Kaufmann gibt ein privates abstraktes Schuldversprechen ab." privatePromise,
  row "private-acknowledgement" "Der Kaufmann gibt ein privates abstraktes Schuldanerkenntnis ab." privateAcknowledgement,
  row "other-form-missing" "Eine wirksam vereinbarte eigenständige Formanforderung bleibt unerfüllt." otherFormMissing,
  row "other-form-met" "Die vereinbarte eigenständige Formanforderung ist erfüllt." otherFormMet,
  row "agreement-missing" "Die kaufmännische Erklärung betrifft eine Bürgschaft, über die keine Einigung zustande gekommen ist." noAgreement,
  row "kind-open" "Die rechtliche Art der Erklärung steht noch nicht fest." kindOpen,
  row "commercial-connection-open" "Der betriebliche Bezug der Bürgschaft ist ungeklärt." connectionOpen,
  row "other-form-open" "Ein eigenständiges, unerfülltes Formerfordernis kommt in Betracht." otherFormOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-security-form", "Formausnahmen für Handelsgeschäfte nach § 350 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialSecurityForm
