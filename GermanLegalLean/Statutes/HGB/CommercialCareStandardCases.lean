import GermanLegalLean.Statutes.HGB.CommercialCareStandard
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialCareStandard
namespace Examples

def base : Review :=
  ⟨CommercialTransaction.Examples.deal, CommercialTransaction.Examples.merchant,
    CommercialTransaction.Examples.customer.id, .yes, .none, .yes, .no, .no⟩
def ordinaryCareMet : Review := { base with fellShortOfPrudentMerchant := .no }
def noDuty : Review := { base with owesCareFromDeal := .no }
def privateDebtor : Review := { base with debtor := CommercialTransaction.Examples.privateMerchant }
def grossPrivilege : Review := { base with privilege := .onlyGrossNegligence }
def grossBreach : Review := { grossPrivilege with grossNegligence := .yes }
def ownPrivilege : Review := { base with privilege := .careInOwnAffairs }
def ownCareBreach : Review := { ownPrivilege with fellShortOfOwnCare := .yes }
def ownCareGrossBreach : Review := { ownPrivilege with grossNegligence := .yes }
def privilegeOpen : Review := { base with privilege := .unresolved }
def breachOpen : Review := { ownPrivilege with grossNegligence := .unknown }

set_option maxHeartbeats 600000

theorem ordinary_merchant_standard_requires_an_existing_duty_in_own_commercial_deal :
    base.requiresPrudentMerchantCare.established ∧ base.breachesCareStandard.established ∧
    ordinaryCareMet.breachesCareStandard.established false ∧ noDuty.requiresPrudentMerchantCare.established false ∧
    privateDebtor.requiresPrudentMerchantCare.established false := by decide

theorem bgb_privileges_continue_with_gross_negligence_as_a_floor :
    grossPrivilege.preservesGrossPrivilege.established ∧ grossPrivilege.breachesCareStandard.established false ∧
    grossBreach.breachesCareStandard.established ∧ ownPrivilege.preservesOwnCare.established ∧
    ownPrivilege.breachesCareStandard.established false ∧ ownCareBreach.breachesCareStandard.established ∧
    ownCareGrossBreach.breachesCareStandard.established := by decide

theorem unresolved_privilege_or_gross_negligence_leaves_applicable_test_open :
    !(privilegeOpen.preservesGrossPrivilege.established || privilegeOpen.preservesGrossPrivilege.established false) ∧
    !(privilegeOpen.preservesOwnCare.established || privilegeOpen.preservesOwnCare.established false) ∧
    !(breachOpen.breachesCareStandard.established || breachOpen.breachesCareStandard.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let check := r.deal.assessment
  ⟨"hgb-commercial-care-standard-" ++ id, details, [
    check.finding careSource [careSource] "Für die Pflicht gilt die Sorgfalt eines ordentlichen Kaufmanns"
      r.requiresPrudentMerchantCare,
    check.finding grossSource [grossSource] "Der BGB-Maßstab mit Haftung für grobe Fahrlässigkeit bleibt bestehen"
      r.preservesGrossPrivilege,
    check.finding ownCareSource [ownCareSource] "Der BGB-Maßstab der eigenüblichen Sorgfalt bleibt bestehen"
      r.preservesOwnCare,
    check.finding "breach" [careSource,grossSource,ownCareSource] "Der Schuldner unterschreitet den einschlägigen Maßstab"
      r.breachesCareStandard], check.asOf.tick?, [], []⟩

def cases : List BGB.PackageCase := [
  row "ordinary-breach" "Ein Kaufmann unterschreitet gegenüber einem nichtkaufmännischen Vertragspartner die geschuldete Sorgfalt." base,
  row "ordinary-care-met" "Der Kaufmann erfüllt den maßgeblichen Sorgfaltsstandard." ordinaryCareMet,
  row "no-duty" "Aus dem Handelsgeschäft besteht für diesen Vorgang keine Sorgfaltspflicht." noDuty,
  row "private-deal" "Der Kaufmann schuldet Sorgfalt aus einem privaten Vertrag." privateDebtor,
  row "gross-privilege" "Das einschlägige BGB-Privileg schließt die Haftung für leichte Fahrlässigkeit aus." grossPrivilege,
  row "gross-breach" "Der Schuldner handelt grob fahrlässig, obwohl ihm das BGB-Privileg zugutekommt." grossBreach,
  row "own-care-met" "Der Schuldner wahrt seine eigenübliche Sorgfalt und handelt ohne grobe Fahrlässigkeit." ownPrivilege,
  row "below-own-care" "Der Schuldner unterschreitet seine eigenübliche Sorgfalt." ownCareBreach,
  row "own-care-gross" "Das Verhalten entspricht der eigenen Übung, ist aber grob fahrlässig." ownCareGrossBreach,
  row "privilege-open" "Welches BGB-Privileg auf die Sorgfaltspflicht anwendbar ist, bleibt offen." privilegeOpen,
  row "gross-negligence-open" "Der Schuldner wahrt seine eigenübliche Sorgfalt. Grobe Fahrlässigkeit ist ungeklärt." breachOpen
]

end Examples

def package : BGB.Package := ⟨"commercial-care-standard", "Kaufmännische Sorgfalt nach § 347 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CommercialCareStandard
