import GermanLegalLean.Statutes.HGB.CommercialClaimAssignment
import GermanLegalLean.Statutes.HGB.CommercialTransactionCases

namespace GermanLegalLean.HGB.CommercialClaimAssignment
namespace Examples

open CommercialTransaction.Examples (merchant customer secondMerchant deal assessment)

def base : Review := {
  assess := assessment, deal := deal, originalCreditor := merchant, debtor := secondMerchant,
  assignee := "Neue Gläubigerin", monetaryClaimFromDeal := .yes,
  contractualAssignmentProhibition := .yes, otherwiseValidAssignment := .yes,
  assignment := .occurred ⟨date("2026-04-04"),0⟩, debtorKind := .privateLaw,
  loanClaim := .no, creditorIsCreditInstitution := .no,
  performance := .occurred ⟨date("2026-04-08"),0⟩, otherwiseProperPerformanceToAssignor := .yes,
  knowingSpecificWaiverAfterAssignment := .no, contraryAgreement := .yes
}
def privateUnilateral := { base with debtor := customer }
def publicUnilateral := { privateUnilateral with debtorKind := .publicEntity }
def specialAssets := { privateUnilateral with debtorKind := .publicSpecialAssets }
def kindOpen := { privateUnilateral with debtorKind := .unresolved }
def noProhibition := { base with contractualAssignmentProhibition := .no }
def otherDefect := { base with otherwiseValidAssignment := .no }
def nonMonetary := { base with monetaryClaimFromDeal := .no }
def institutionalLoan := { base with loanClaim := .yes, creditorIsCreditInstitution := .yes }
def ordinaryLoan := { base with loanClaim := .yes }
def institutionalStatusOpen := { institutionalLoan with creditorIsCreditInstitution := .unknown }
def performedBeforeAssignment := { base with performance := .occurred ⟨date("2026-04-02"),0⟩ }
def waiver := { base with knowingSpecificWaiverAfterAssignment := .yes, contraryAgreement := .no }
def noDeviation := { base with contraryAgreement := .no }

set_option maxHeartbeats 600000

theorem public_debtor_routes_do_not_require_bilateral_commercial_status :
    base.validDespiteProhibition.established ∧ publicUnilateral.validDespiteProhibition.established ∧
    specialAssets.validDespiteProhibition.established ∧ privateUnilateral.validDespiteProhibition.established false ∧
    !(kindOpen.validDespiteProhibition.established || kindOpen.validDespiteProhibition.established false) := by decide

theorem money_claim_prohibition_and_remaining_assignment_requirements_are_separate :
    nonMonetary.validDespiteProhibition.established false ∧ noProhibition.validDespiteProhibition.established false ∧
    otherDefect.validDespiteProhibition.established false := by decide

theorem credit_institution_exception_is_confined_to_its_loan_claims :
    institutionalLoan.loanExcluded.established ∧ institutionalLoan.validDespiteProhibition.established false ∧
    ordinaryLoan.loanExcluded.established false ∧ ordinaryLoan.validDespiteProhibition.established ∧
    !(institutionalStatusOpen.loanExcluded.established || institutionalStatusOpen.loanExcluded.established false) := by decide

theorem discharge_and_mandatory_protection_stand_separately :
    base.dischargedToAssignor.established ∧ base.deviationInvalid.established ∧
    performedBeforeAssignment.dischargedToAssignor.established false ∧
    waiver.dischargedToAssignor.established false ∧ noDeviation.deviationInvalid.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  ⟨"hgb-commercial-claim-assignment-" ++ id,description,[
    r.assess.finding validitySource [validitySource] "Die Abtretung ist trotz vereinbarten Abtretungsverbots wirksam"
      r.validDespiteProhibition,
    r.assess.finding dischargeSource [dischargeSource] "Die Leistung an den bisherigen Gläubiger wirkt nach Abs. 1 Satz 2 befreiend"
      r.dischargedToAssignor,
    r.assess.finding divergenceSource [divergenceSource] "Die abweichende Vereinbarung ist nach Abs. 1 Satz 3 unwirksam"
      r.deviationInvalid,
    r.assess.finding loanSource [loanSource] "Die Darlehensforderung eines Kreditinstituts fällt unter Abs. 2"
      r.loanExcluded
  ],r.assess.asOf.tick?,[],[]⟩

def cases := [
  row "bilateral" "Eine Geldforderung aus beiderseitigem Handelsgeschäft wird trotz Verbots abgetreten. Es wird an den Altgläubiger geleistet." base,
  row "private-unilateral" "Die Forderung beruht gegenüber einem privaten Schuldner auf einem einseitigen Handelsgeschäft." privateUnilateral,
  row "public-entity" "Die Schuldnerin ist eine juristische Person des öffentlichen Rechts." publicUnilateral,
  row "special-assets" "Das einseitige Handelsgeschäft begründet eine Forderung gegen ein öffentlich-rechtliches Sondervermögen." specialAssets,
  row "status-open" "Die öffentlich-rechtliche Einordnung der Schuldnerin bleibt ungeklärt." kindOpen,
  row "no-prohibition" "Die Parteien haben die Abtretbarkeit nicht durch Vereinbarung ausgeschlossen." noProhibition,
  row "other-defect" "Die bezeichnete Abtretung leidet an einem weiteren Wirksamkeitsmangel." otherDefect,
  row "nonmonetary" "Die abzutretende Forderung hat eine Sachleistung zum Gegenstand." nonMonetary,
  row "bank-loan" "Das Kreditinstitut tritt eine Forderung aus einem Darlehensvertrag ab." institutionalLoan,
  row "nonbank-loan" "Die abgetretene Darlehensforderung steht einem Gläubiger außerhalb des KWG-Kreditinstitutsbegriffs zu." ordinaryLoan,
  row "institution-open" "Die Kreditinstitutseigenschaft des Darlehensgläubigers ist ungeklärt." institutionalStatusOpen,
  row "performance-before-assignment" "Die Leistung an den bisherigen Gläubiger erfolgte schon vor der Abtretung." performedBeforeAssignment,
  row "specific-waiver" "Der Schuldner verzichtet nach Kenntnis der konkreten Abtretung wirksam auf die Möglichkeit der Zahlung an den Altgläubiger." waiver,
  row "no-deviation" "Eine abweichende Vereinbarung wurde nicht getroffen." noDeviation
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-claim-assignment","Abtretung trotz Abtretungsverbots nach § 354a HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialClaimAssignment
