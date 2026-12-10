import GermanLegalLean.Statutes.HGB.EmployeeProtection
import GermanLegalLean.Statutes.HGB.EmployeeCompetitionCases

namespace GermanLegalLean.HGB.EmployeeProtection
namespace Examples

def workplace : Review := ⟨EmployeeCompetition.Examples.employee,.workplace .maintainInstallations,.health,
  .yes,.yes,.no,.no,.yes,.yes,.impairedEarningsOrAdvancement,.no,.advanceExclusion⟩
def decency : Review := { workplace with measure := .workplace .regulateWorkingTime, interest := .decencyAndMorals }
def infeasible : Review := { workplace with feasibleInOperation := .no }
def domestic : Review := { workplace with measure := .domestic .sleepingQuarters, admittedToHousehold := .yes }
def religion : Review := { domestic with measure := .domestic .catering, interest := .religion, term := .advanceRestriction }
def hosted : Review := { domestic with admittedToHousehold := .no }
def privateSpending : Review := { domestic with measure := .domestic .privatePurchases }
def fulfilled : Review := { workplace with protectionProvided := .yes }
def bereaved : Review := { domestic with loss := .deathBurialMaintenanceOrBereavement, injuredPartyContributed := .yes }
def privilege : Review := { domestic with otherwiseLiableForDamages := .no }
def chattel : Review := { workplace with loss := .ordinaryProperty }
def later : Review := { workplace with term := .subsequentSettlement }
def uncertain : Review := { domestic with admittedToHousehold := .disputed }
def uncertainWork : Review := { workplace with neededForInterest := .unknown }
def uncertainDecency : Review := { decency with neededForInterest := .unknown }

theorem protection_follows_the_scope_and_interest_of_the_measure : workplace.workplaceHealth.established ∧ infeasible.workplaceHealth.established false ∧
    decency.workplaceDecency.established ∧ workplace.workplaceDecency.established false := by decide

theorem domestic_protection_requires_admission_to_the_household : domestic.domesticProtection.established ∧ religion.domesticProtection.established ∧
    hosted.domesticProtection.established false ∧ privateSpending.domesticProtection.established false := by decide

theorem injury_rules_require_a_causal_unfulfilled_health_duty : workplace.injuryRules.established ∧ fulfilled.injuryRules.established false ∧
    privilege.injuryRules.established false ∧ chattel.injuryRules.established false ∧ bereaved.thirdPartyContribution.established ∧
    religion.injuryRules.established false := by decide

theorem advance_restrictions_cannot_remove_a_duty : workplace.advanceWaiverIneffective.established ∧ religion.advanceWaiverIneffective.established ∧
    later.advanceWaiverIneffective.established false ∧ hosted.advanceWaiverIneffective.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a : CompanyRegister.Assessment := ⟨r.employee.employee,r.employee.operation.atTime,r.employee.operation.pinnedVersionApplies⟩
  ⟨"hgb-employee-protection-" ++ id,details,[
    a.finding healthSource [healthSource] "Die betriebliche Gesundheitsschutzmaßnahme ist geschuldet" r.workplaceHealth,
    a.finding decencySource [decencySource] "Die Maßnahme zur Sicherung der guten Sitten und des Anstandes ist geschuldet" r.workplaceDecency,
    a.finding householdSource [householdSource] "Der Prinzipal schuldet Schutz im gemeinsamen Haushalt" r.domesticProtection,
    a.finding damagesSource [damagesSource] "Die besonderen Regeln über Personenschäden sind entsprechend anzuwenden" r.injuryRules,
    a.finding waiverSource [waiverSource] "Die vertragliche Vorabbeschränkung ist unwirksam" r.advanceWaiverIneffective],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "installation" "Eine gesundheitlich erforderliche Wartung an Betriebsvorrichtungen unterblieb." workplace,
  row "decency" "Die Arbeitszeit bedarf zur Wahrung des Anstands betrieblicher Regelung." decency,
  row "infeasible" "Die konkret verlangte Gesundheitsmaßnahme lässt die Natur des Betriebs nicht zu." infeasible,
  row "bedroom" "Der in den Haushalt aufgenommene Gehilfe hat einen gesundheitsgefährdenden Schlafplatz." domestic,
  row "religion" "Eine Verpflegungsanordnung ist zur Rücksicht auf die Religion im Haushalt erforderlich." religion,
  row "not-in-household" "Es besteht keine Zugehörigkeit zur häuslichen Gemeinschaft." hosted,
  row "private-spending" "Es geht um die privaten Einkäufe des Gehilfen." privateSpending,
  row "fulfilled" "Die gebotene Maßnahme wurde getroffen." fulfilled,
  row "third-party-loss" "Der Gehilfe wirkte schuldhaft an einem aus seiner Tötung entstandenen Drittschaden mit." bereaved,
  row "privilege" "Ein festgestelltes Haftungsprivileg schließt die Ersatzpflicht aus." privilege,
  row "property" "Die fragliche Position ist ein reiner Sachschaden." chattel,
  row "later-settlement" "Die Parteien einigen sich erst nach dem Schadensereignis." later,
  row "disputed-household" "Die Haushaltsaufnahme ist streitig." uncertain,
  row "unknown-danger" "Die Eignung der Maßnahme für den Gesundheitsschutz ist ungeklärt." uncertainWork,
  row "unknown-decency" "Der Bezug zur Sicherung des Anstands ist ungeklärt." uncertainDecency
]

end Examples

def package : BGB.Package := ⟨"employee-protection","Fürsorgepflichten des Prinzipals nach § 62 HGB",Examples.cases⟩

end GermanLegalLean.HGB.EmployeeProtection
