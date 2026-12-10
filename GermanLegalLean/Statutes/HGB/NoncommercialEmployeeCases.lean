import GermanLegalLean.Statutes.HGB.NoncommercialEmployee
import GermanLegalLean.Statutes.HGB.CommercialEmployeeTermsCases

namespace GermanLegalLean.HGB.NoncommercialEmployee
namespace Examples

def warehouse : Review := ⟨CommercialEmployeeTerms.Examples.manualWork.relationship,.yes,.yes,.no⟩
def covenant : Review := { warehouse with agreedPostEmploymentRestraint := .yes }
def accounts : Review := { covenant with relationship := CommercialEmployeeTerms.Examples.employee }
def mixedOpen : Review := { covenant with relationship := { warehouse.relationship with commercialServices := .unknown } }
def contractor : Review := { covenant with relationship := { warehouse.relationship with employedByOperator := .no } }
def statusOpen : Review := { warehouse with relationship := { warehouse.relationship with employedByOperator := .unknown } }
def payOpen : Review := { warehouse with relationship := { warehouse.relationship with forRemuneration := .unknown } }
def wrongOperator : Review := { warehouse with relationship :=
  { warehouse.relationship with employee := warehouse.relationship.operation.business.operator } }
def formerVersion : Review := { warehouse with relationship := { warehouse.relationship with operation :=
  { warehouse.relationship.operation with pinnedVersionApplies := .no } } }
def noCommercialOperation : Review := { covenant with relationship := { covenant.relationship with merchantBasis := .excluded } }
def outsideOperation : Review := { warehouse with servicesWithinOperation := .no }
def outsideGewO : Review := { covenant with gewoApplies := .no }

theorem trade_operation_and_actual_character_determine_other_services :
    warehouse.otherServices.established ∧ accounts.otherServices.established false ∧
    !(mixedOpen.otherServices.established || mixedOpen.otherServices.established false) ∧
    formerVersion.otherServices.established false ∧ noCommercialOperation.otherServices.established false ∧
    outsideOperation.otherServices.established false := by decide

theorem employment_rules_continue_and_can_refer_to_commercial_covenant_law :
    warehouse.employmentLawContinues.established ∧ contractor.employmentLawContinues.established false ∧
    wrongOperator.employmentLawContinues.established false ∧ payOpen.employmentLawContinues.established ∧
    covenant.gewoCovenantReferral.established ∧ warehouse.gewoCovenantReferral.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let rel := r.relationship
  let a : CompanyRegister.Assessment := ⟨rel.employee,rel.operation.atTime,rel.operation.pinnedVersionApplies⟩
  ⟨"hgb-noncommercial-employee-" ++ id,details,[
    a.finding servicesSource [servicesSource] "Andere als kaufmännische Dienste im Handelsgewerbe" r.otherServices,
    a.finding employmentSource [servicesSource,employmentSource] "Die arbeitsrechtlichen Vorschriften gelten nach § 83 fort"
      r.employmentLawContinues,
    a.finding "gewo-covenant-referral" [employmentSource] "§ 110 GewO verweist für das vereinbarte Wettbewerbsverbot auf §§ 74 bis 75f HGB"
      r.gewoCovenantReferral
  ],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "warehouse" "Eine Lageristin bewegt und sortiert Waren im Handelsbetrieb." warehouse,
  row "post-employment" "Die Lageristin vereinbart eine Beschränkung ihrer Berufstätigkeit nach dem Ausscheiden." covenant,
  row "accounts" "Ein angestellter Buchhalter leistet kaufmännische Dienste und vereinbart eine Konkurrenzklausel." accounts,
  row "mixed-open" "Bei wechselnden Lager- und Verkaufsaufgaben ist der Charakter der Gesamttätigkeit ungeklärt." mixedOpen,
  row "status-open" "Die persönliche Abhängigkeit bei der Lagertätigkeit ist ungeklärt." statusOpen,
  row "contractor" "Ein selbständiger Auftragnehmer erledigt die Packarbeiten." contractor,
  row "pay-open" "Die Anstellung steht fest, die Entgeltabrede ist offen." payOpen,
  row "same-person" "Als Arbeitnehmer wird der Inhaber seines eigenen Einzelbetriebs angegeben." wrongOperator,
  row "other-version" "Der geprüfte Fassungsstand gilt für die frühere Tätigkeit nicht." formerVersion,
  row "nonmerchant" "Der Arbeitgeber betreibt kein Handelsgewerbe. Die Arbeitnehmerin hat ein nachvertragliches Wettbewerbsverbot vereinbart." noCommercialOperation,
  row "outside-trade-operation" "Der Kaufmann beschäftigt die Person ausschließlich für seinen Privatbereich." outsideOperation,
  row "gewo-outside" "Das Arbeitsrecht gilt für die Lagerarbeit, der zusätzliche Anwendungsbereich des § 110 GewO ist verneint." outsideGewO
]

end Examples

def package : BGB.Package :=
  ⟨"noncommercial-employee","Arbeitsverhältnisse bei nichtkaufmännischen Diensten nach § 83 HGB",Examples.cases⟩

end GermanLegalLean.HGB.NoncommercialEmployee
