import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms
import GermanLegalLean.Statutes.HGB.CommercialFirmCases

namespace GermanLegalLean.HGB.CommercialEmployeeTerms
namespace Examples

def employee : Relationship :=
  ⟨CommercialFirm.Examples.adopted.operation,.ordinary,"Luise Werner",.yes,.yes,.yes⟩
def duty : TermValue := .duties "Einkauf"
def extent : TermValue := .extent 32 "Stunden pro Woche"
def pay : TermValue := .pay 320000 "Monat"
def customary (v : TermValue) : TermEvidence := ⟨v,.no,none,.yes,some v,.unknown⟩
def localTerms : Review := ⟨employee,customary duty,customary extent,customary pay⟩
def agreedSalary : Review := { localTerms with remuneration :=
  { customary pay with effectiveAgreement := .yes, agreedValue := some (.pay 340000 "Monat") } }
def correctSalary : Review := { agreedSalary with remuneration :=
  { agreedSalary.remuneration with candidate := .pay 340000 "Monat" } }
def fixedHours : Review := { localTerms with serviceExtent :=
  { customary extent with effectiveAgreement := .yes, agreedValue := some (.extent 28 "Stunden pro Woche") } }
def noCustom (v : TermValue) (reasonable : Evidence) : TermEvidence :=
  ⟨v,.no,none,.no,none,reasonable⟩
def fallback : Review := ⟨employee,noCustom duty .yes,noCustom extent .yes,noCustom pay .yes⟩
def excessive : Review := { fallback with remuneration := noCustom pay .no }
def customOpen : Review := { fallback with remuneration := { fallback.remuneration with localCustom := .unknown } }
def customValueOpen : Review := { localTerms with remuneration := { customary pay with customaryValue := none } }
def otherPeriod : Review := { localTerms with remuneration := { customary pay with candidate := .pay 320000 "Woche" } }
def manualWork : Review := { localTerms with relationship := { employee with commercialServices := .no } }
def unpaid : Review := { localTerms with relationship := { employee with forRemuneration := .no } }
def independent : Review := { localTerms with relationship := { employee with employedByOperator := .no } }
def statusOpen : Review := { localTerms with relationship := { employee with employedByOperator := .unknown } }

theorem commercial_employee_requires_remunerated_employment_for_commercial_services :
    employee.qualifies.established ∧ unpaid.relationship.qualifies.established false ∧
    manualWork.relationship.qualifies.established false ∧ independent.relationship.qualifies.established false := by decide

theorem service_kind_and_extent_take_their_own_agreement_or_local_custom :
    (fixedHours.customGoverns .serviceType).established ∧ (fixedHours.customGoverns .serviceExtent).established false ∧
    (fixedHours.termApplies .serviceExtent).established false ∧ (localTerms.termApplies .serviceExtent).established := by decide

theorem remuneration_requires_the_customary_or_expressly_agreed_amount_and_period :
    (localTerms.termApplies .remuneration).established ∧ (agreedSalary.termApplies .remuneration).established false ∧
    (correctSalary.termApplies .remuneration).established ∧ (otherPeriod.termApplies .remuneration).established false := by decide

theorem reasonable_performance_requires_absence_of_custom_and_agreement :
    (fallback.termApplies .serviceType).established ∧ (fallback.termApplies .remuneration).established ∧
    (excessive.termApplies .remuneration).established false ∧ (agreedSalary.reasonableTermGoverns .remuneration).established false ∧
    !((customOpen.reasonableTermGoverns .remuneration).established ||
      (customOpen.reasonableTermGoverns .remuneration).established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let op := r.relationship.operation
  let a : CompanyRegister.Assessment := ⟨r.relationship.employee,op.atTime,op.pinnedVersionApplies⟩
  ⟨"hgb-commercial-employee-terms-" ++ id,details,[
    a.finding employeeSource [employeeSource] "Die Person ist Handlungsgehilfe" r.relationship.qualifies,
    a.finding servicesSource [servicesSource] "Der Ortsgebrauch bestimmt die Art der Dienste" (r.customGoverns .serviceType),
    a.finding "service-extent-by-custom" [servicesSource] "Der Ortsgebrauch bestimmt den Umfang der Dienste" (r.customGoverns .serviceExtent),
    a.finding paySource [paySource] "Der Ortsgebrauch bestimmt die Vergütung" (r.customGoverns .remuneration),
    a.finding reasonableSource [reasonableSource] "Die angemessene Vergütung gilt mangels Vereinbarung und Ortsgebrauch als vereinbart"
      (r.reasonableTermGoverns .remuneration),
    a.finding "type-owed" [servicesSource,reasonableSource] "Die geprüfte Art der Dienste ist geschuldet" (r.termApplies .serviceType),
    a.finding "extent-owed" [servicesSource,reasonableSource] "Der geprüfte Umfang der Dienste ist geschuldet" (r.termApplies .serviceExtent),
    a.finding "pay-owed" [paySource,reasonableSource] "Die geprüfte Vergütung ist für den Bezugszeitraum geschuldet" (r.termApplies .remuneration)
  ],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "local-custom" "Art, Wochenstunden und Monatsvergütung folgen dem einschlägigen Ortsgebrauch." localTerms,
  row "agreed-salary" "Die vereinbarte Monatsvergütung beträgt 3.400 Euro. Geprüft werden die ortsüblichen 3.200 Euro." agreedSalary,
  row "agreed-amount-matches" "Die Handlungsgehilfin verlangt die vereinbarten 3.400 Euro im Monat." correctSalary,
  row "partial-agreement" "Der Vertrag legt nur den Stundenumfang fest. Bei der Art der Tätigkeit bleibt eine Lücke." fixedHours,
  row "no-local-custom" "Für die offenen Bedingungen fehlt ein Ortsgebrauch. Die geprüften Leistungen sind angemessen." fallback,
  row "amount-unreasonable" "Bei fehlendem Ortsgebrauch verlangt die Gehilfin eine nach den Umständen unangemessene Vergütung." excessive,
  row "custom-unresolved" "Ob ein Ortsgebrauch zur Monatsvergütung besteht, ist ungeklärt." customOpen,
  row "custom-value-unresolved" "Ein Ortsgebrauch ist belegt. Seine konkrete Vergütungshöhe bleibt ungeklärt." customValueOpen,
  row "wrong-period" "Der monatlich übliche Betrag wird für eine Woche beansprucht." otherPeriod,
  row "manual-services" "Die Arbeitnehmerin leistet ausschließlich nichtkaufmännische Dienste." manualWork,
  row "unpaid" "Die Dienste werden unentgeltlich erbracht." unpaid,
  row "independent" "Die Person erledigt die Tätigkeit als selbständige Auftragnehmerin." independent,
  row "employment-open" "Die persönliche Abhängigkeit und damit die Anstellung sind ungeklärt." statusOpen
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-employee-terms","Handlungsgehilfen, Dienste und Vergütung nach § 59 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialEmployeeTerms
