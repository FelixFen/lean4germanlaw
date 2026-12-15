import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.AGG.EmploymentProhibition

open BGB (Branch Package PackageCase)

abbrev employeeCategoriesSource := "agg.6.1.1.employee-categories"
abbrev applicantsSource := "agg.6.1.2.applicants-and-former-employees"
abbrev employerDefinitionSource := "agg.6.2.1.employer-definition"
abbrev lenderSource := "agg.6.2.2.lender-also-employer"
abbrev homeworkPrincipalSource := "agg.6.2.3.homework-principal-takes-employer-place"
abbrev selfEmployedSource := "agg.6.3.1.self-employed-organ-members-access-promotion"
abbrev mustNotSource := "agg.7.1.1.employees-must-not-be-disadvantaged"
abbrev assumedGroundSource := "agg.7.1.2.only-assumed-ground-also-covered"
abbrev clauseSource := "agg.7.2.1.violating-clauses-ineffective"
abbrev breachSource := "agg.7.3.1.breach-of-contractual-duties"
abbrev essentialSource := "agg.8.1.1.essential-decisive-occupational-requirement"
abbrev lowerPaySource := "agg.8.2.1.lower-pay-not-justified-by-protective-rules"
abbrev religionSource := "agg.9.1.1.religion-employer-justified-requirement"
abbrev loyalSource := "agg.9.2.1.loyal-conduct-demand-unaffected"
abbrev ageObjectiveSource := "agg.10.1.1.age-treatment-objective-appropriate-legitimate"
abbrev ageMeansSource := "agg.10.1.2.age-means-appropriate-and-necessary"

/-- Person im persönlichen Anwendungsbereich des § 6. Die Einordnung und der
    Bezug zu Zugang oder Aufstieg sind festgestellte Eingangstatsachen. -/
structure PersonRec where
  subject : String
  isEmployeeCategory : Evidence := .unknown
  isApplicantOrFormer : Evidence := .unknown
  isSelfEmployedOrOrgan : Evidence := .unknown
  accessOrPromotion : Evidence := .unknown
  deriving Repr

/-- § 6 Abs. 1 Satz 1 Nr. 1 bis 3 werden als eine Eingangskategorie gebündelt;
    der Quellenausschnitt des Pakets verankert nur Nr. 1. -/
def PersonRec.employeeStatus (p : PersonRec) : Guard := .all [
  .check "Die Person ist bezeichnet" !p.subject.isEmpty,
  .fact "Die Person gehört zu den in § 6 Abs. 1 genannten Beschäftigtenkategorien"
    p.isEmployeeCategory [employeeCategoriesSource]]

def PersonRec.applicantOrFormerStatus (p : PersonRec) : Guard := .all [
  .check "Die Person ist bezeichnet" !p.subject.isEmpty,
  .fact "Die Person ist Bewerberin oder Bewerber oder ihr Beschäftigungsverhältnis ist beendet"
    p.isApplicantOrFormer [applicantsSource]]

def PersonRec.selfEmployedScope (p : PersonRec) : Guard := .all [
  .check "Die Person ist bezeichnet" !p.subject.isEmpty,
  .fact "Die Person ist selbstständig oder Organmitglied"
    p.isSelfEmployedOrOrgan [selfEmployedSource],
  .fact "Es geht um Bedingungen für den Zugang zur Erwerbstätigkeit oder den beruflichen Aufstieg"
    p.accessOrPromotion [selfEmployedSource]]

def PersonRec.findings (p : PersonRec) : List (Branch String) :=
  [⟨"agg-6-1-employee", [employeeCategoriesSource], p.subject,
      s!"{p.subject} ist Beschäftigte oder Beschäftigter im Sinne von § 6 Abs. 1", p.employeeStatus, none⟩,
   ⟨"agg-6-1-applicant-former", [applicantsSource], p.subject,
      s!"{p.subject} gilt als Beschäftigte oder Beschäftigter im Sinne von § 6 Abs. 1 Satz 2", p.applicantOrFormerStatus, none⟩,
   ⟨"agg-6-3-self-employed", [selfEmployedSource], p.subject,
      s!"Für {p.subject} gelten die Vorschriften dieses Abschnitts bei Zugang zur Erwerbstätigkeit und beruflichem Aufstieg entsprechend (§ 6 Abs. 3)",
      p.selfEmployedScope, none⟩]

/-- Arbeitgeber im Sinne des § 6 Abs. 2. -/
structure EmployerRec where
  employer : String
  employsAbs1Persons : Evidence := .unknown
  lendsWorkers : Evidence := .unknown
  homeworkPrincipal : Evidence := .unknown
  deriving Repr

def EmployerRec.employerStatus (e : EmployerRec) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Der Arbeitgeber beschäftigt Personen nach § 6 Abs. 1"
    e.employsAbs1Persons [employerDefinitionSource]]

def EmployerRec.lenderStatus (e : EmployerRec) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Beschäftigte werden einem Dritten zur Arbeitsleistung überlassen"
    e.lendsWorkers [lenderSource]]

def EmployerRec.homeworkStatus (e : EmployerRec) : Guard := .all [
  .check "Der Arbeitgeber ist bezeichnet" !e.employer.isEmpty,
  .fact "Der Arbeitgeber ist Auftraggeber oder Zwischenmeister für in Heimarbeit Beschäftigte"
    e.homeworkPrincipal [homeworkPrincipalSource]]

def EmployerRec.findings (e : EmployerRec) : List (Branch String) :=
  [⟨"agg-6-2-employer", [employerDefinitionSource], e.employer,
      s!"{e.employer} ist Arbeitgeber im Sinne von § 6 Abs. 2 Satz 1", e.employerStatus, none⟩,
   ⟨"agg-6-2-lender", [lenderSource], e.employer,
      s!"{e.employer} gilt als Arbeitgeber, weil Beschäftigte einem Dritten zur Arbeitsleistung überlassen werden (§ 6 Abs. 2 Satz 2)",
      e.lenderStatus, none⟩,
   ⟨"agg-6-2-homework", [homeworkPrincipalSource], e.employer,
      s!"An die Stelle des Arbeitgebers tritt für die in Heimarbeit Beschäftigten der Auftraggeber oder Zwischenmeister: {e.employer} (§ 6 Abs. 2 Satz 3)",
      e.homeworkStatus, none⟩]

/-- Sachverhalt zum Benachteiligungsverbot des § 7. -/
structure BanRec where
  subject : String
  disadvantagedOnGround : Evidence := .unknown
  groundOnlyAssumed : Evidence := .unknown
  clauseViolatesBan : Evidence := .unknown
  breachByEmployerOrEmployee : Evidence := .unknown
  deriving Repr

def BanRec.mustNotDisadvantage (b : BanRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !b.subject.isEmpty,
  .fact "Die Person wird wegen eines in § 1 genannten Grundes benachteiligt"
    b.disadvantagedOnGround [mustNotSource]]

def BanRec.assumedGroundCovered (b : BanRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !b.subject.isEmpty,
  .fact "Die Person wird wegen eines in § 1 genannten Grundes benachteiligt"
    b.disadvantagedOnGround [mustNotSource],
  .fact "Die benachteiligende Person nimmt das Vorliegen eines § 1-Grundes nur an"
    b.groundOnlyAssumed [assumedGroundSource]]

def BanRec.clauseIneffective (b : BanRec) : Guard := .all [
  .check "Die betroffene Person oder Klausel ist bezeichnet" !b.subject.isEmpty,
  .fact "Eine Bestimmung in einer Vereinbarung verstößt gegen das Benachteiligungsverbot des § 7 Abs. 1"
    b.clauseViolatesBan [clauseSource]]

def BanRec.breachOfDuties (b : BanRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !b.subject.isEmpty,
  .fact "Die Person wird wegen eines in § 1 genannten Grundes benachteiligt"
    b.disadvantagedOnGround [mustNotSource],
  .fact "Die Benachteiligung erfolgt durch den Arbeitgeber oder durch Beschäftigte"
    b.breachByEmployerOrEmployee [breachSource]]

def BanRec.findings (b : BanRec) : List (Branch String) :=
  [⟨"agg-7-1-must-not", [mustNotSource], b.subject,
      s!"{b.subject} darf wegen eines in § 1 genannten Grundes nicht benachteiligt werden (§ 7 Abs. 1)",
      b.mustNotDisadvantage, none⟩,
   ⟨"agg-7-1-assumed-ground", [mustNotSource, assumedGroundSource], b.subject,
      s!"Der Schutz des § 7 Abs. 1 gilt für {b.subject} auch, wenn der Grund nach § 1 nur angenommen wurde",
      b.assumedGroundCovered, none⟩,
   ⟨"agg-7-2-clause-ineffective", [clauseSource], b.subject,
      s!"Die Bestimmung bei {b.subject} ist unwirksam (§ 7 Abs. 2)", b.clauseIneffective, none⟩,
   ⟨"agg-7-3-breach", [mustNotSource, breachSource], b.subject,
      s!"Die Benachteiligung von {b.subject} ist eine Verletzung vertraglicher Pflichten (§ 7 Abs. 3)",
      b.breachOfDuties, none⟩]

/-- Sachverhalt zu den Rechtfertigungen der §§ 8 bis 10. Alle für einen Zweig
    genannten Voraussetzungen müssen ausdrücklich mit `.yes` festgestellt sein. -/
structure JustificationRec where
  subject : String
  essentialRequirement : Evidence := .unknown
  purposeLawful : Evidence := .unknown
  requirementAppropriate : Evidence := .unknown
  lowerPayForEqualWork : Evidence := .unknown
  lowerPayDueToProtectiveRules : Evidence := .unknown
  religionEmployer : Evidence := .unknown
  justifiedReligionRequirement : Evidence := .unknown
  loyalConductDemand : Evidence := .unknown
  ageObjectiveAppropriate : Evidence := .unknown
  ageLegitimateAim : Evidence := .unknown
  ageMeansAppropriateNecessary : Evidence := .unknown
  deriving Repr

def JustificationRec.essentialJustified (j : JustificationRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !j.subject.isEmpty,
  .fact "Der Grund stellt wegen Art oder Bedingungen der Tätigkeit eine wesentliche und entscheidende berufliche Anforderung dar"
    j.essentialRequirement [essentialSource],
  .fact "Der Zweck ist rechtmäßig" j.purposeLawful [essentialSource],
  .fact "Die Anforderung ist angemessen" j.requirementAppropriate [essentialSource]]

def JustificationRec.lowerPayNotJustified (j : JustificationRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !j.subject.isEmpty,
  .fact "Eine geringere Vergütung für gleiche oder gleichwertige Arbeit wird wegen eines § 1-Grundes vereinbart"
    j.lowerPayForEqualWork [lowerPaySource],
  .fact "Die geringere Vergütung soll mit besonderen Schutzvorschriften wegen eines § 1-Grundes gerechtfertigt werden"
    j.lowerPayDueToProtectiveRules [lowerPaySource]]

def JustificationRec.religionJustified (j : JustificationRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !j.subject.isEmpty,
  .fact "Die Behandlung erfolgt bei der Beschäftigung durch einen Arbeitgeber nach § 9 Abs. 1"
    j.religionEmployer [religionSource],
  .fact "Eine bestimmte Religion oder Weltanschauung stellt eine gerechtfertigte berufliche Anforderung dar"
    j.justifiedReligionRequirement [religionSource]]

def JustificationRec.loyalConductUnaffected (j : JustificationRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !j.subject.isEmpty,
  .fact "Die Beschäftigte oder der Beschäftigte ist bei einem Arbeitgeber nach § 9 Abs. 1 beschäftigt"
    j.religionEmployer [loyalSource],
  .fact "Es wird ein loyales und aufrichtiges Verhalten im Sinne des Selbstverständnisses verlangt"
    j.loyalConductDemand [loyalSource]]

def JustificationRec.ageJustified (j : JustificationRec) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !j.subject.isEmpty,
  .fact "Die unterschiedliche Behandlung wegen des Alters ist objektiv und angemessen"
    j.ageObjectiveAppropriate [ageObjectiveSource],
  .fact "Die Behandlung ist durch ein legitimes Ziel gerechtfertigt"
    j.ageLegitimateAim [ageObjectiveSource],
  .fact "Die Mittel zur Erreichung des Ziels sind angemessen und erforderlich"
    j.ageMeansAppropriateNecessary [ageMeansSource]]

def JustificationRec.findings (j : JustificationRec) : List (Branch String) :=
  [⟨"agg-8-1-essential", [essentialSource], j.subject,
      s!"Die unterschiedliche Behandlung von {j.subject} ist nach § 8 Abs. 1 zulässig", j.essentialJustified, none⟩,
   ⟨"agg-8-2-lower-pay", [lowerPaySource], j.subject,
      s!"Die geringere Vergütung für {j.subject} wird durch besondere Schutzvorschriften nicht gerechtfertigt (§ 8 Abs. 2)",
      j.lowerPayNotJustified, none⟩,
   ⟨"agg-9-1-religion", [religionSource], j.subject,
      s!"Die unterschiedliche Behandlung von {j.subject} wegen der Religion ist nach § 9 Abs. 1 zulässig",
      j.religionJustified, none⟩,
   ⟨"agg-9-2-loyal-conduct", [loyalSource], j.subject,
      s!"§ 9 Abs. 2 berührt nicht das Recht, von {j.subject} ein loyales und aufrichtiges Verhalten zu verlangen",
      j.loyalConductUnaffected, none⟩,
   ⟨"agg-10-age-justified", [ageObjectiveSource, ageMeansSource], j.subject,
      s!"Die unterschiedliche Behandlung von {j.subject} wegen des Alters ist nach § 10 zulässig", j.ageJustified, none⟩]

namespace Examples

def employee : PersonRec :=
  { subject := "Mara Lehmann", isEmployeeCategory := .yes, isApplicantOrFormer := .no,
    isSelfEmployedOrOrgan := .no, accessOrPromotion := .no }

def applicant : PersonRec :=
  { subject := "Ben Aydın", isEmployeeCategory := .no, isApplicantOrFormer := .yes,
    isSelfEmployedOrOrgan := .no, accessOrPromotion := .no }

def selfEmployed : PersonRec :=
  { subject := "Selbstständige Carla Roth", isEmployeeCategory := .no, isApplicantOrFormer := .no,
    isSelfEmployedOrOrgan := .yes, accessOrPromotion := .yes }

def employer : EmployerRec :=
  { employer := "Beispiel GmbH", employsAbs1Persons := .yes, lendsWorkers := .no, homeworkPrincipal := .no }

def lender : EmployerRec :=
  { employer := "Verleih AG", employsAbs1Persons := .no, lendsWorkers := .yes, homeworkPrincipal := .no }

def homeworkPrincipal : EmployerRec :=
  { employer := "Auftraggeber Heimtextil", employsAbs1Persons := .no, lendsWorkers := .no,
    homeworkPrincipal := .yes }

def disadvantaged : BanRec :=
  { subject := "Nora Seidel", disadvantagedOnGround := .yes, groundOnlyAssumed := .no,
    clauseViolatesBan := .no, breachByEmployerOrEmployee := .no }

def assumedGround : BanRec := { disadvantaged with groundOnlyAssumed := .yes }

def clauseCase : BanRec :=
  { subject := "Klausel im Arbeitsvertrag von Nora Seidel", disadvantagedOnGround := .yes,
    groundOnlyAssumed := .no, clauseViolatesBan := .yes, breachByEmployerOrEmployee := .no }

def breachCase : BanRec := { disadvantaged with breachByEmployerOrEmployee := .yes }

def essentialCase : JustificationRec :=
  { subject := "Tischler mit Leitungsaufgabe", essentialRequirement := .yes, purposeLawful := .yes,
    requirementAppropriate := .yes, lowerPayForEqualWork := .no, lowerPayDueToProtectiveRules := .no,
    religionEmployer := .no, justifiedReligionRequirement := .no, loyalConductDemand := .no,
    ageObjectiveAppropriate := .no, ageLegitimateAim := .no, ageMeansAppropriateNecessary := .no }

def lowerPayCase : JustificationRec :=
  { subject := "Beschäftigte mit geringerem Lohn", essentialRequirement := .no, purposeLawful := .no,
    requirementAppropriate := .no, lowerPayForEqualWork := .yes, lowerPayDueToProtectiveRules := .yes,
    religionEmployer := .no, justifiedReligionRequirement := .no, loyalConductDemand := .no,
    ageObjectiveAppropriate := .no, ageLegitimateAim := .no, ageMeansAppropriateNecessary := .no }

def religionCase : JustificationRec :=
  { subject := "Gemeindereferentin", essentialRequirement := .no, purposeLawful := .no,
    requirementAppropriate := .no, lowerPayForEqualWork := .no, lowerPayDueToProtectiveRules := .no,
    religionEmployer := .yes, justifiedReligionRequirement := .yes, loyalConductDemand := .no,
    ageObjectiveAppropriate := .no, ageLegitimateAim := .no, ageMeansAppropriateNecessary := .no }

def loyalCase : JustificationRec :=
  { religionCase with justifiedReligionRequirement := .no, loyalConductDemand := .yes }

def ageCase : JustificationRec :=
  { subject := "ältere Bewerberin", essentialRequirement := .no, purposeLawful := .no,
    requirementAppropriate := .no, lowerPayForEqualWork := .no, lowerPayDueToProtectiveRules := .no,
    religionEmployer := .no, justifiedReligionRequirement := .no, loyalConductDemand := .no,
    ageObjectiveAppropriate := .yes, ageLegitimateAim := .yes, ageMeansAppropriateNecessary := .yes }

def ageNotNecessary : JustificationRec := { ageCase with ageMeansAppropriateNecessary := .no }

theorem employee_and_applicant_cases :
    employee.employeeStatus.established ∧
    applicant.applicantOrFormerStatus.established ∧
    ({ applicant with isApplicantOrFormer := .no } : PersonRec).applicantOrFormerStatus.established false ∧
    ({ employee with isEmployeeCategory := .unknown } : PersonRec).employeeStatus.established = false := by
  decide

theorem self_employed_access_case :
    selfEmployed.selfEmployedScope.established ∧
    ({ selfEmployed with accessOrPromotion := .no } : PersonRec).selfEmployedScope.established false ∧
    ({ selfEmployed with isSelfEmployedOrOrgan := .unknown } : PersonRec).selfEmployedScope.established = false := by
  decide

theorem employer_lender_and_homework_cases :
    employer.employerStatus.established ∧
    lender.lenderStatus.established ∧
    homeworkPrincipal.homeworkStatus.established ∧
    ({ lender with lendsWorkers := .no } : EmployerRec).lenderStatus.established false ∧
    ({ homeworkPrincipal with homeworkPrincipal := .unknown } : EmployerRec).homeworkStatus.established = false := by
  decide

theorem must_not_and_assumed_ground_cases :
    disadvantaged.mustNotDisadvantage.established ∧
    assumedGround.assumedGroundCovered.established ∧
    disadvantaged.assumedGroundCovered.established false ∧
    ({ assumedGround with disadvantagedOnGround := .no } : BanRec).assumedGroundCovered.established false := by
  decide

theorem clause_ineffective_and_breach_cases :
    clauseCase.clauseIneffective.established ∧
    breachCase.breachOfDuties.established ∧
    ({ clauseCase with clauseViolatesBan := .no } : BanRec).clauseIneffective.established false ∧
    ({ breachCase with breachByEmployerOrEmployee := .no } : BanRec).breachOfDuties.established false := by
  decide

theorem essential_requirement_justifies_case :
    essentialCase.essentialJustified.established ∧
    ({ essentialCase with purposeLawful := .no } : JustificationRec).essentialJustified.established false ∧
    ({ essentialCase with requirementAppropriate := .unknown } : JustificationRec).essentialJustified.established = false ∧
    ({ essentialCase with essentialRequirement := .no } : JustificationRec).essentialJustified.established false := by
  decide

theorem lower_pay_not_justified_by_protective_rules_case :
    lowerPayCase.lowerPayNotJustified.established ∧
    ({ lowerPayCase with lowerPayDueToProtectiveRules := .no } : JustificationRec).lowerPayNotJustified.established false ∧
    ({ lowerPayCase with lowerPayForEqualWork := .unknown } : JustificationRec).lowerPayNotJustified.established = false := by
  decide

theorem religion_justified_and_loyal_conduct_cases :
    religionCase.religionJustified.established ∧
    loyalCase.loyalConductUnaffected.established ∧
    ({ religionCase with justifiedReligionRequirement := .no } : JustificationRec).religionJustified.established false ∧
    ({ loyalCase with loyalConductDemand := .no } : JustificationRec).loyalConductUnaffected.established false := by
  decide

theorem age_justified_and_not_necessary_cases :
    ageCase.ageJustified.established ∧
    ageNotNecessary.ageJustified.established false ∧
    ({ ageCase with ageLegitimateAim := .no } : JustificationRec).ageJustified.established false ∧
    ({ ageCase with ageObjectiveAppropriate := .unknown } : JustificationRec).ageJustified.established = false := by
  decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"agg-employment-" ++ id, description, findings, none, [],
    ["Die Einordnungen als Beschäftigte, Arbeitgeber, Benachteiligung und Rechtfertigungsvoraussetzungen sind festgestellte Eingaben."]⟩

def cases : List PackageCase := [
  demo "employee" "Eine Arbeitnehmerin ist Beschäftigte nach § 6 Abs. 1." employee.findings,
  demo "applicant" "Ein Bewerber für ein Beschäftigungsverhältnis gilt als Beschäftigter nach § 6 Abs. 1 Satz 2."
    applicant.findings,
  demo "employer" "Eine juristische Person beschäftigt Personen nach § 6 Abs. 1 und ist Arbeitgeberin."
    employer.findings,
  demo "lender-as-employer" "Beschäftigte werden einem Dritten zur Arbeitsleistung überlassen; auch der Dritte gilt als Arbeitgeber."
    lender.findings,
  demo "homework-principal" "Für in Heimarbeit Beschäftigte tritt der Auftraggeber an die Stelle des Arbeitgebers."
    homeworkPrincipal.findings,
  demo "self-employed-access" "Eine Selbstständige ist nur bei Bedingungen für den Zugang zur Erwerbstätigkeit betroffen."
    selfEmployed.findings,
  demo "must-not-disadvantage" "Eine Beschäftigte wird wegen eines § 1-Grundes benachteiligt; das ist verboten."
    disadvantaged.findings,
  demo "assumed-ground" "Die benachteiligende Person nimmt einen § 1-Grund nur an; das Verbot gilt trotzdem."
    assumedGround.findings,
  demo "clause-ineffective" "Eine Bestimmung in einer Vereinbarung verstößt gegen § 7 Abs. 1 und ist unwirksam."
    clauseCase.findings,
  demo "breach-of-duties" "Die Benachteiligung durch den Arbeitgeber verletzt vertragliche Pflichten."
    breachCase.findings,
  demo "essential-justified" "Eine wesentliche und entscheidende berufliche Anforderung mit rechtmäßigem Zweck und angemessener Anforderung rechtfertigt die Behandlung (§ 8 Abs. 1)."
    essentialCase.findings,
  demo "lower-pay-protective-rules" "Für gleiche Arbeit wird weniger gezahlt und dies mit besonderen Schutzvorschriften versucht zu rechtfertigen; das rechtfertigt die geringere Vergütung nicht (§ 8 Abs. 2)."
    lowerPayCase.findings,
  demo "religion-justified" "Eine bestimmte Religion stellt bei einem Arbeitgeber nach § 9 Abs. 1 eine gerechtfertigte berufliche Anforderung dar."
    religionCase.findings,
  demo "loyal-conduct" "Ein loyales und aufrichtiges Verhalten wird im Sinne des Selbstverständnisses verlangt; § 9 Abs. 2 lässt das Verlangen unberührt."
    loyalCase.findings,
  demo "age-justified" "Die Behandlung wegen des Alters ist objektiv und angemessen, durch ein legitimes Ziel gerechtfertigt und die Mittel sind angemessen und erforderlich (§ 10)."
    ageCase.findings,
  demo "age-not-necessary" "Die Behandlung wegen des Alters ist objektiv und angemessen und hat ein legitimes Ziel, aber die Mittel sind nicht erforderlich."
    ageNotNecessary.findings
]

end Examples

def package : Package :=
  ⟨"employment-prohibition", "Persönlicher Anwendungsbereich, Benachteiligungsverbot und Rechtfertigungen nach §§ 6–10 AGG", Examples.cases⟩

end GermanLegalLean.AGG.EmploymentProhibition
