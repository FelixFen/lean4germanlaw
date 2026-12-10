import GermanLegalLean.Statutes.HGB.PartnershipContractFreedom
import GermanLegalLean.Statutes.HGB.GeneralPartnershipCases

namespace GermanLegalLean.HGB.PartnershipContractFreedom
namespace Examples

def company := GeneralPartnership.Examples.ohg
def management : Clause := ⟨company.business.business.id,116,.yes,.yes,.occurred ⟨date("2026-03-01"),0⟩,.no⟩
def majority : Clause := { management with provision := 109 }
def defectRules : Clause := { management with provision := 110 }
def shortChallengePeriod : Clause := { management with provision := 112, mandatoryLawPrecludesDeparture := .yes }
def otherMandatory : Clause := { management with mandatoryLawPrecludesDeparture := .yes }
def laterClause : Clause := { management with effective := .occurred ⟨date("2027-01-01"),0⟩ }
def outsideTitle : Clause := { management with provision := 126 }
def precedingTitle : Clause := { management with provision := 107 }
def noTerm : Clause := { management with partOfAgreement := .no }
def noDifference : Clause := { management with differsFromRule := .no }
def differentCompany : Clause := { management with companyId := "Gesellschaft B" }
def legalLimitOpen : Clause := { management with mandatoryLawPrecludesDeparture := .unknown }
def agreementOpen : Clause := { management with partOfAgreement := .disputed }

set_option maxHeartbeats 600000

theorem departing_clause_requires_same_partnership_current_agreement_and_scope :
    (management.appliesUnder108 company).established ∧ (majority.appliesUnder108 company).established ∧
    (defectRules.appliesUnder108 company).established ∧ (outsideTitle.appliesUnder108 company).established false ∧
    (precedingTitle.appliesUnder108 company).established false ∧ (noTerm.appliesUnder108 company).established false ∧
    (noDifference.appliesUnder108 company).established false ∧ (differentCompany.appliesUnder108 company).established false ∧
    (laterClause.appliesUnder108 company).established false := by decide

theorem contractual_freedom_cannot_override_a_mandatory_limit :
    (shortChallengePeriod.mandatoryLimit company).established ∧ (shortChallengePeriod.appliesUnder108 company).established false ∧
    (otherMandatory.appliesUnder108 company).established false ∧ (management.mandatoryLimit company).established false ∧
    !((legalLimitOpen.appliesUnder108 company).established || (legalLimitOpen.appliesUnder108 company).established false) := by decide

private def row (id details : String) (c : Clause) : BGB.PackageCase :=
  let check := company.assessment
  ⟨"hgb-partnership-contract-freedom-" ++ id,details,[
    check.finding departureSource [departureSource,mandatorySource] "Die abweichende Vertragsregelung geht nach § 108 HGB vor"
      (c.appliesUnder108 company),
    check.finding mandatorySource [mandatorySource] "Das Gesetz schließt die konkrete Abweichung aus"
      (c.mandatoryLimit company)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "joint-management" "Der Gesellschaftsvertrag bestimmt Gesamtgeschäftsführung anstelle der gesetzlichen Einzelgeschäftsführung." management,
  row "majority" "Der Gesellschaftsvertrag führt für die bezeichneten Beschlüsse eine zulässige Mehrheitsregel ein." majority,
  row "defect-rules" "Der Gesellschaftsvertrag weicht für den konkreten Fall zulässig vom dispositiven Beschlussmängelrecht ab." defectRules,
  row "short-challenge-period" "Die abweichende gesellschaftsvertragliche Klagefrist unterschreitet die gesetzliche Mindestdauer." shortChallengePeriod,
  row "mandatory-law" "Eine zwingende gesetzliche Vorgabe schließt die konkrete Abweichung aus." otherMandatory,
  row "future-clause" "Die Änderung des Gesellschaftsvertrags tritt erst nach dem Stichtag in Kraft." laterClause,
  row "external-liability" "Die Vereinbarung begrenzt die Haftung gegenüber Gesellschaftsgläubigern nach § 126 HGB." outsideTitle,
  row "formation-rule" "Die Vereinbarung betrifft eine Vorschrift des Ersten Titels." precedingTitle,
  row "not-in-agreement" "Eine tatsächliche Übung ist nachweislich kein Bestandteil des Gesellschaftsvertrags." noTerm,
  row "same-as-default" "Der Vertrag wiederholt die gesetzliche Regelung." noDifference,
  row "other-partnership" "Die vorgelegte Regelung stammt aus dem Vertrag einer anderen Gesellschaft." differentCompany,
  row "legal-limit-open" "Ob eine gesetzliche Vorgabe diese Abweichung sperrt, ist ungeklärt." legalLimitOpen,
  row "agreement-disputed" "Die Aufnahme der Regelung in den Gesellschaftsvertrag ist streitig." agreementOpen
]

end Examples

def package : BGB.Package :=
  ⟨"partnership-contract-freedom","Gestaltungsfreiheit im Innenverhältnis der OHG nach § 108 HGB",Examples.cases⟩

end GermanLegalLean.HGB.PartnershipContractFreedom
