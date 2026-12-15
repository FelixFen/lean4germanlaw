import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BDSG.SpecialEmployment

open BGB (Branch Package PackageCase)

abbrev specialInterestSource := "bdsg.22.1.1.controller-interest-prevails-in-listed-cases"
abbrev safeguardsSource := "bdsg.22.2.1.adequate-specific-safeguards-required"
abbrev employmentPurposeSource := "bdsg.26.1.1.employment-purpose-necessary"
abbrev crimeSource := "bdsg.26.1.2.crime-detection-documented-indicia"
abbrev consentSource := "bdsg.26.2.1.consent-voluntariness-form-and-information"
abbrev researchSource := "bdsg.27.1.1.research-or-statistics-interest-significantly-prevails"
abbrev anonymisationSource := "bdsg.27.3.1.anonymization-as-soon-as-possible"

/-- Sachverhalt zu besonderen Kategorien, Beschäftigtendaten und Forschung.
    Zwecke und die Einwilligungsform sind Bool-Eingaben; Erforderlichkeit,
    Interessenabwägungen und Maßnahmen sind Evidence-Eingaben. -/
structure Processing where
  person : String
  purposeEstablishment : Bool := false
  purposeImplementation : Bool := false
  purposeTermination : Bool := false
  purposeRepresentationRights : Bool := false
  employmentProcessingNecessary : Evidence := .unknown
  listedPublicInterestCase : Evidence := .unknown
  controllerInterestPrevails : Evidence := .unknown
  safeguardsInPlace : Evidence := .unknown
  crimeDocumentedIndicia : Evidence := .unknown
  crimeProcessingNecessary : Evidence := .unknown
  crimeNoOverridingEmployeeInterest : Evidence := .unknown
  crimeProportionate : Evidence := .unknown
  consentGiven : Bool := false
  voluntarinessDependencyConsidered : Evidence := .unknown
  voluntarinessCircumstancesConsidered : Evidence := .unknown
  consentAdvantageOrAlignedInterests : Evidence := .unknown
  formOk : Bool := false
  textFormInformationGiven : Evidence := .unknown
  specialEmploymentNecessary : Evidence := .unknown
  specialEmploymentNoReasonOverriding : Evidence := .unknown
  collectiveAgreementBasis : Evidence := .unknown
  researchProcessingNecessary : Evidence := .unknown
  researchControllerInterestSignificantlyPrevails : Evidence := .unknown
  researchAnonymisationPossible : Evidence := .unknown
  noLegitimateInterestsOpposeAnonymisation : Evidence := .unknown
  deriving Repr

def Processing.safeguards (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Angemessene und spezifische Maßnahmen zur Wahrung der Interessen der betroffenen Person sind vorgesehen"
    p.safeguardsInPlace [safeguardsSource]]

/-- § 22 Abs. 1 Schlusssatz: der Interessenvorrang gilt nur in den Fällen der
    Nummer 1 Buchstabe d und der Nummer 2; § 22 Abs. 2 geht kumulativ ein. -/
def Processing.specialCategoryInterest (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Ein Fall der Nummer 1 Buchstabe d oder der Nummer 2 des § 22 Abs. 1 liegt vor"
    p.listedPublicInterestCase [specialInterestSource],
  .fact "Die Interessen des Verantwortlichen an der Datenverarbeitung überwiegen in diesem Fall die Interessen der betroffenen Person"
    p.controllerInterestPrevails [specialInterestSource],
  .fact "Angemessene und spezifische Maßnahmen zur Wahrung der Interessen der betroffenen Person sind vorgesehen"
    p.safeguardsInPlace [safeguardsSource]]

def Processing.employmentPurpose (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .any [
    .check "Die Verarbeitung dient der Entscheidung über die Begründung eines Beschäftigungsverhältnisses"
      p.purposeEstablishment,
    .check "Die Verarbeitung dient nach Begründung des Beschäftigungsverhältnisses dessen Durchführung"
      p.purposeImplementation,
    .check "Die Verarbeitung dient nach Begründung des Beschäftigungsverhältnisses dessen Beendigung"
      p.purposeTermination,
    .check "Die Verarbeitung dient der Ausübung oder Erfüllung der Rechte und Pflichten der Interessenvertretung der Beschäftigten"
      p.purposeRepresentationRights],
  .fact "Die Verarbeitung ist für den genannten Zweck des Beschäftigungsverhältnisses erforderlich"
    p.employmentProcessingNecessary [employmentPurposeSource]]

def Processing.crimeDetection (p : Processing) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !p.person.isEmpty,
  .fact "Zu dokumentierende tatsächliche Anhaltspunkte begründen den Verdacht, dass die betroffene Person im Beschäftigungsverhältnis eine Straftat begangen hat"
    p.crimeDocumentedIndicia [crimeSource],
  .fact "Die Verarbeitung zur Aufdeckung der Straftat ist erforderlich"
    p.crimeProcessingNecessary [crimeSource],
  .fact "Das schutzwürdige Interesse der oder des Beschäftigten an dem Ausschluss der Verarbeitung überwiegt nicht"
    p.crimeNoOverridingEmployeeInterest [crimeSource],
  .fact "Art und Ausmaß der Verarbeitung sind im Hinblick auf den Anlass nicht unverhältnismäßig"
    p.crimeProportionate [crimeSource]]

/-- § 26 Abs. 2 Sätze 1, 3 und 4 in einem Zweig; Satz 2 ist der gesonderte
    Indiz-Zweig unten und keine notwendige Voraussetzung dieses Zweigs. -/
def Processing.consentVoluntariness (p : Processing) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !p.person.isEmpty,
  .check "Die Verarbeitung erfolgt auf der Grundlage einer Einwilligung" p.consentGiven,
  .fact "Für die Beurteilung der Freiwilligkeit wird die im Beschäftigungsverhältnis bestehende Abhängigkeit der beschäftigten Person berücksichtigt"
    p.voluntarinessDependencyConsidered [consentSource],
  .fact "Für die Beurteilung der Freiwilligkeit werden die Umstände berücksichtigt, unter denen die Einwilligung erteilt worden ist"
    p.voluntarinessCircumstancesConsidered [consentSource],
  .check "Die Einwilligung erfolgt schriftlich oder elektronisch oder ist wegen besonderer Umstände in anderer Form angemessen"
    p.formOk,
  .fact "Der Arbeitgeber hat die beschäftigte Person über den Zweck der Datenverarbeitung und über ihr Widerrufsrecht in Textform aufgeklärt"
    p.textFormInformationGiven [consentSource]]

def Processing.voluntarinessIndicium (p : Processing) : Guard := .all [
  .check "Die beschäftigte Person ist bezeichnet" !p.person.isEmpty,
  .check "Die Verarbeitung erfolgt auf der Grundlage einer Einwilligung" p.consentGiven,
  .fact "Für die beschäftigte Person wird ein rechtlicher oder wirtschaftlicher Vorteil erreicht oder Arbeitgeber und beschäftigte Person verfolgen gleichgelagerte Interessen"
    p.consentAdvantageOrAlignedInterests [consentSource]]

/-- § 26 Abs. 3 als eigener Zweig, an der Aussage zu § 26 Abs. 1 Satz 1
    verankert; § 22 Abs. 2 gilt nach Abs. 3 Satz 3 entsprechend. -/
def Processing.specialEmploymentCategories (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Die Verarbeitung besonderer Kategorien ist zur Ausübung von Rechten oder zur Erfüllung rechtlicher Pflichten aus dem Arbeitsrecht, dem Recht der sozialen Sicherheit und des Sozialschutzes erforderlich"
    p.specialEmploymentNecessary [employmentPurposeSource],
  .fact "Es besteht kein Grund zu der Annahme, dass das schutzwürdige Interesse der betroffenen Person an dem Ausschluss der Verarbeitung überwiegt"
    p.specialEmploymentNoReasonOverriding [employmentPurposeSource],
  .fact "Die Maßnahmen des § 22 Abs. 2 sind entsprechend vorgesehen"
    p.safeguardsInPlace [safeguardsSource]]

/-- § 26 Abs. 4 als eigener, alternativer Zweig neben Abs. 1, an der
    Kollektivvereinbarung in § 26 Abs. 1 Satz 1 verankert. -/
def Processing.collectiveAgreementProcessing (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Die Verarbeitung erfolgt auf der Grundlage einer Kollektivvereinbarung"
    p.collectiveAgreementBasis [employmentPurposeSource]]

def Processing.researchProcessing (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Die Verarbeitung ist für wissenschaftliche oder historische Forschungszwecke oder für statistische Zwecke erforderlich"
    p.researchProcessingNecessary [researchSource],
  .fact "Die Interessen des Verantwortlichen an der Verarbeitung überwiegen die Interessen der betroffenen Person an einem Ausschluss der Verarbeitung erheblich"
    p.researchControllerInterestSignificantlyPrevails [researchSource],
  .fact "Angemessene und spezifische Maßnahmen zur Wahrung der Interessen der betroffenen Person sind vorgesehen"
    p.safeguardsInPlace [safeguardsSource]]

def Processing.anonymisationDue (p : Processing) : Guard := .all [
  .check "Die betroffene Person ist bezeichnet" !p.person.isEmpty,
  .fact "Die Anonymisierung ist nach dem Forschungs- oder Statistikzweck möglich"
    p.researchAnonymisationPossible [anonymisationSource],
  .fact "Berechtigte Interessen der betroffenen Person stehen der Anonymisierung nicht entgegen"
    p.noLegitimateInterestsOpposeAnonymisation [anonymisationSource]]

def Processing.findings (p : Processing) : List (Branch String) :=
  [⟨"bdsg-special-22-controller-interest", [specialInterestSource, safeguardsSource], p.person,
     s!"Für {p.person} überwiegen im Fall des § 22 Abs. 1 Nr. 1 Buchstabe d oder Nr. 2 die Interessen des Verantwortlichen, und angemessene Maßnahmen sind vorgesehen (§ 22 Abs. 1 Schlusssatz, Abs. 2)",
     p.specialCategoryInterest, none⟩,
   ⟨"bdsg-special-22-safeguards", [safeguardsSource], p.person,
     s!"Angemessene und spezifische Maßnahmen zur Wahrung der Interessen von {p.person} sind vorzusehen (§ 22 Abs. 2 Satz 1)",
     p.safeguards, none⟩,
   ⟨"bdsg-special-26-employment-purpose", [employmentPurposeSource], p.person,
     s!"Die Verarbeitung der Daten von {p.person} ist für Zwecke des Beschäftigungsverhältnisses erforderlich (§ 26 Abs. 1 Satz 1)",
     p.employmentPurpose, none⟩,
   ⟨"bdsg-special-26-crime-detection", [crimeSource], p.person,
     s!"Die Daten von {p.person} dürfen zur Aufdeckung einer Straftat im Beschäftigungsverhältnis verarbeitet werden (§ 26 Abs. 1 Satz 2)",
     p.crimeDetection, none⟩,
   ⟨"bdsg-special-26-consent-voluntariness", [consentSource], p.person,
     s!"Die auf eine Einwilligung gestützte Verarbeitung der Daten von {p.person} genügt den Freiwilligkeits-, Form- und Aufklärungsanforderungen des § 26 Abs. 2",
     p.consentVoluntariness, none⟩,
   ⟨"bdsg-special-26-voluntariness-indicium", [consentSource], p.person,
     s!"Freiwilligkeit kann insbesondere vorliegen, wenn für {p.person} ein rechtlicher oder wirtschaftlicher Vorteil erreicht wird oder gleichgelagerte Interessen verfolgt werden (§ 26 Abs. 2 Satz 2)",
     p.voluntarinessIndicium, none⟩,
   ⟨"bdsg-special-26-special-categories", [employmentPurposeSource, safeguardsSource], p.person,
     s!"Die Verarbeitung besonderer Kategorien von {p.person} für Zwecke des Beschäftigungsverhältnisses ist zulässig (§ 26 Abs. 3 Satz 1)",
     p.specialEmploymentCategories, none⟩,
   ⟨"bdsg-special-26-collective-agreement", [employmentPurposeSource], p.person,
     s!"Die Verarbeitung der Daten von {p.person} ist auf der Grundlage einer Kollektivvereinbarung zulässig (§ 26 Abs. 4 Satz 1)",
     p.collectiveAgreementProcessing, none⟩,
   ⟨"bdsg-special-27-research", [researchSource, safeguardsSource], p.person,
     s!"Die Verarbeitung besonderer Kategorien von {p.person} ist für Forschungs- oder Statistikzwecke auch ohne Einwilligung zulässig (§ 27 Abs. 1 Satz 1)",
     p.researchProcessing, none⟩,
   ⟨"bdsg-special-27-anonymisation", [anonymisationSource], p.person,
     s!"Die besonderen Kategorien von {p.person} sind zu anonymisieren, sobald dies nach dem Forschungs- oder Statistikzweck möglich ist (§ 27 Abs. 3 Satz 1)",
     p.anonymisationDue, none⟩]

namespace Examples

def employee : Processing := { person := "Jonas Weber" }

def employmentCase : Processing :=
  { employee with purposeImplementation := true, employmentProcessingNecessary := .yes }

def crimeCase : Processing :=
  { employee with crimeDocumentedIndicia := .yes, crimeProcessingNecessary := .yes, crimeNoOverridingEmployeeInterest := .yes, crimeProportionate := .yes }

def crimeUndocumented : Processing := { crimeCase with crimeDocumentedIndicia := .no }

def consentCase : Processing :=
  { employee with consentGiven := true, voluntarinessDependencyConsidered := .yes, voluntarinessCircumstancesConsidered := .yes, consentAdvantageOrAlignedInterests := .yes, formOk := true, textFormInformationGiven := .yes }

def consentOpen : Processing := { consentCase with voluntarinessDependencyConsidered := .unknown }

def consentRefuted : Processing := { consentCase with voluntarinessDependencyConsidered := .no }

def specialCase : Processing :=
  { employee with listedPublicInterestCase := .yes, controllerInterestPrevails := .yes, safeguardsInPlace := .yes }

def specialEmploymentCase : Processing :=
  { employee with specialEmploymentNecessary := .yes, specialEmploymentNoReasonOverriding := .yes, safeguardsInPlace := .yes }

def collectiveCase : Processing := { employee with collectiveAgreementBasis := .yes }

def researchCase : Processing :=
  { employee with researchProcessingNecessary := .yes, researchControllerInterestSignificantlyPrevails := .yes, safeguardsInPlace := .yes, researchAnonymisationPossible := .yes, noLegitimateInterestsOpposeAnonymisation := .yes }

theorem employment_purpose_needs_any_purpose_and_necessity :
    employmentCase.employmentPurpose.established ∧
    ({ employmentCase with purposeImplementation := false, purposeEstablishment := true } :
      Processing).employmentPurpose.established ∧
    ({ employee with employmentProcessingNecessary := .yes } :
      Processing).employmentPurpose.established false ∧
    ({ employee with purposeEstablishment := true } :
      Processing).employmentPurpose.established = false := by decide

theorem crime_detection_needs_documented_indicia_and_all_conditions :
    crimeCase.crimeDetection.established ∧
    crimeUndocumented.crimeDetection.established false ∧
    ({ crimeCase with crimeProcessingNecessary := .no } : Processing).crimeDetection.established false ∧
    ({ crimeCase with crimeNoOverridingEmployeeInterest := .no } :
      Processing).crimeDetection.established false ∧
    ({ crimeCase with crimeProportionate := .unknown } :
      Processing).crimeDetection.established = false := by decide

theorem consent_voluntariness_open_and_refuted_cases :
    consentCase.consentVoluntariness.established ∧
    consentCase.voluntarinessIndicium.established ∧
    ({ consentCase with voluntarinessDependencyConsidered := .unknown } :
      Processing).consentVoluntariness.established = false ∧
    ¬ ({ consentCase with voluntarinessDependencyConsidered := .unknown } :
      Processing).consentVoluntariness.established false ∧
    consentRefuted.consentVoluntariness.established false ∧
    ({ consentCase with formOk := false } : Processing).consentVoluntariness.established false ∧
    ({ consentCase with textFormInformationGiven := .no } :
      Processing).consentVoluntariness.established false := by decide

theorem special_interest_prevails_only_with_safeguards_in_listed_cases :
    specialCase.specialCategoryInterest.established ∧
    specialCase.safeguards.established ∧
    ({ specialCase with controllerInterestPrevails := .no } :
      Processing).specialCategoryInterest.established false ∧
    ({ specialCase with listedPublicInterestCase := .no } :
      Processing).specialCategoryInterest.established false ∧
    ({ specialCase with safeguardsInPlace := .unknown } :
      Processing).safeguards.established = false := by decide

theorem special_employment_and_collective_agreement_are_separate_branches :
    specialEmploymentCase.specialEmploymentCategories.established ∧
    ({ specialEmploymentCase with specialEmploymentNoReasonOverriding := .no } :
      Processing).specialEmploymentCategories.established false ∧
    ({ specialEmploymentCase with safeguardsInPlace := .unknown } :
      Processing).specialEmploymentCategories.established = false ∧
    collectiveCase.collectiveAgreementProcessing.established ∧
    ({ collectiveCase with collectiveAgreementBasis := .no } :
      Processing).collectiveAgreementProcessing.established false := by decide

theorem research_needs_significant_prevailing_and_anonymisation :
    researchCase.researchProcessing.established ∧
    researchCase.anonymisationDue.established ∧
    ({ researchCase with researchControllerInterestSignificantlyPrevails := .no } :
      Processing).researchProcessing.established false ∧
    ({ researchCase with researchAnonymisationPossible := .unknown } :
      Processing).anonymisationDue.established = false ∧
    ({ researchCase with noLegitimateInterestsOpposeAnonymisation := .no } :
      Processing).anonymisationDue.established false := by decide

private def demo (id description : String) (p : Processing) : PackageCase :=
  ⟨"bdsg-special-" ++ id, description, p.findings, none, [],
    ["Zwecke, Erforderlichkeit, Interessenlage, Maßnahmen und Einwilligungsumstände sind festgestellte Eingaben; die Abwägung selbst wird nicht nachgerechnet."]⟩

def cases : List PackageCase := [
  demo "employment-purpose" "Die Verarbeitung dient der Durchführung des Beschäftigungsverhältnisses und ist dafür erforderlich (§ 26 Abs. 1 Satz 1)."
    employmentCase,
  demo "crime-documented" "Dokumentierte tatsächliche Anhaltspunkte begründen den Tatverdacht; Aufdeckung ist erforderlich, kein Überwiegen und keine Unverhältnismäßigkeit."
    crimeCase,
  demo "crime-undocumented" "Zur Straftataufdeckung fehlen dokumentierte tatsächliche Anhaltspunkte (§ 26 Abs. 1 Satz 2)."
    crimeUndocumented,
  demo "consent-voluntary" "Abhängigkeit und Umstände sind berücksichtigt, die Form ist gewahrt und über Zweck und Widerruf wurde in Textform aufgeklärt (§ 26 Abs. 2)."
    consentCase,
  demo "consent-open" "Die Abhängigkeit ist für die Beurteilung der Freiwilligkeit noch nicht festgestellt; der Freiwilligkeitszweig bleibt offen (§ 26 Abs. 2)."
    consentOpen,
  demo "consent-refuted" "Die Abhängigkeit ist ausdrücklich nicht berücksichtigt worden; der Freiwilligkeitszweig ist widerlegt (§ 26 Abs. 2)."
    consentRefuted,
  demo "22-controller-interest" "Im Fall der Nr. 1 Buchstabe d oder Nr. 2 überwiegen die Interessen des Verantwortlichen, und angemessene Maßnahmen sind vorgesehen (§ 22 Abs. 1, Abs. 2)."
    specialCase,
  demo "26-special-categories" "Besondere Kategorien sind für arbeitsrechtliche Rechte oder Pflichten erforderlich, kein Überwiegen ist anzunehmen, und die Maßnahmen des § 22 Abs. 2 sind entsprechend vorgesehen (§ 26 Abs. 3)."
    specialEmploymentCase,
  demo "collective-agreement" "Die Verarbeitung erfolgt auf der Grundlage einer Kollektivvereinbarung (§ 26 Abs. 4)."
    collectiveCase,
  demo "research-anonymisation" "Forschung ist erforderlich, die Interessen überwiegen erheblich, Maßnahmen sind vorgesehen und Anonymisierung ist möglich (§ 27 Abs. 1, Abs. 3)."
    researchCase,
  demo "research-not-prevailing" "Die Interessen des Verantwortlichen überwiegen die Ausschlussinteressen nicht erheblich (§ 27 Abs. 1)."
    { researchCase with researchControllerInterestSignificantlyPrevails := .no }
]

end Examples

def package : Package := ⟨"special-employment","Besondere Kategorien, Beschäftigtendaten und Forschung nach §§ 22, 26, 27 BDSG",Examples.cases⟩

end GermanLegalLean.BDSG.SpecialEmployment
