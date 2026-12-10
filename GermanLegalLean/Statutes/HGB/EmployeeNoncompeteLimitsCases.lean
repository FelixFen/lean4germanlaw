import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteLimits
import GermanLegalLean.Statutes.HGB.EmployeeNoncompeteCases

namespace GermanLegalLean.HGB.EmployeeNoncompeteLimits
namespace Examples

open Std.Time
def core := EmployeeNoncompete.Examples.complete
def covered : Review :=
  ⟨core,.yes,.yes,.no,.no,.no,date("2024-02-29"),date("2026-02-28"),some 18,.no,.no,core.relationship.employee,.no,.no⟩
def differentActivity := { covered with activityThreatensInterest := .no }
def distant := { covered with unfairPlaceGivenCompensation := .yes }
def dayAfter := { covered with activityDay := date("2026-03-01") }
def underage := { covered with ageAtAgreement := some 17 }
def assurance := { covered with equivalentAssurance := .yes }
def thirdParty := { covered with promisor := "Vater", takesEmployeesPlace := .yes }
def immoral := { covered with offendsGoodMorals := .yes }
def unclear := { covered with legitimateBusinessInterest := .disputed, ageAtAgreement := none }

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem activity_interest_and_burden_are_separate :
    covered.employerCanRestrictActivity.established ∧ differentActivity.unprotectedActivity.established ∧
    distant.unfairRestriction.established ∧ distant.voidCovenant.established false := by decide

theorem calendar_limit_ends_on_last_day :
    covered.outsideTwoYears.established false ∧ dayAfter.outsideTwoYears.established ∧ dayAfter.voidCovenant.established false := by decide

theorem minor_oath_and_substitution_void_whole_agreement :
    underage.voidCovenant.established ∧ assurance.voidCovenant.established ∧ thirdParty.voidCovenant.established := by decide

theorem immorality_is_an_independent_ground :
    immoral.voidCovenant.established ∧ immoral.minorAtAgreement.established false ∧ covered.voidCovenant.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-employee-noncompete-limits-" ++ id,description,[
    a.finding interestSource [interestSource] "Die untersuchte Tätigkeit ist mangels Schutzinteresses freigegeben" (r.unprotectedActivity),
    a.finding hardshipSource [hardshipSource] "Die Beschränkung ist im geprüften Umfang unbillig" (r.unfairRestriction),
    a.finding durationSource [durationSource] "Die konkrete Tätigkeit liegt jenseits der Höchstdauer" (r.outsideTwoYears),
    a.finding minoritySource [minoritySource] "Minderjährigkeit bei Abschluss macht das Verbot nichtig" (r.minorAtAgreement),
    a.finding honourSource [honourSource] "Ein Ehrenwort oder eine gleichartige Versicherung macht das Verbot nichtig" (r.honourAssurance),
    a.finding thirdSource [thirdSource] "Die Übernahme an Stelle des Gehilfen macht die Vereinbarung nichtig" (r.substitutePromisor),
    a.finding moralsSource [moralsSource] "Sittenwidrigkeit begründet selbständig Nichtigkeit" (r.voidForImmorality),
    a.finding "employer-may-restrict" [durationSource, interestSource, hardshipSource] "Der Prinzipal kann die konkrete Tätigkeit nach §§ 74 und 74a beschränken" (r.employerCanRestrictActivity)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "protected-last-day" "Eine interessengefährdende Tätigkeit fällt auf den letzten zulässigen Tag." covered,
  row "other-activity" "Eine andere Tätigkeit berührt das schutzwürdige Interesse nicht." differentActivity,
  row "excessive-place" "Die räumliche Reichweite erschwert das Fortkommen trotz der Entschädigung unbillig." distant,
  row "after-cap" "Die Tätigkeit fällt auf den ersten Tag nach der Zweijahresgrenze." dayAfter,
  row "minor" "Bei Abschluss war die Gehilfin siebzehn." underage,
  row "assurance" "Der Prinzipal ließ sich eine dem Ehrenwort gleichartige Versicherung geben." assurance,
  row "third-party" "Ein Elternteil übernimmt die Verpflichtung an Stelle der Gehilfin." thirdParty,
  row "independently-immoral" "Die gesonderte Würdigung ergibt einen Verstoß gegen die guten Sitten." immoral,
  row "interest-age-open" "Schutzinteresse und Alter bei Abschluss sind ungeklärt." unclear
]

end Examples

def package : BGB.Package :=
  ⟨"employee-noncompete-limits","Reichweite und Nichtigkeit nach § 74a HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeNoncompeteLimits
