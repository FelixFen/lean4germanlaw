import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.Definitions

open BGB

abbrev personalDataSource := "dsgvo.art4.0.nr1-personal-data"
abbrev processingSource := "dsgvo.art4.0.nr2-processing"
abbrev pseudonymisationSource := "dsgvo.art4.0.nr5-pseudonymisation"
abbrev controllerSource := "dsgvo.art4.0.nr7-controller"
abbrev processorSource := "dsgvo.art4.0.nr8-processor"
abbrev consentSource := "dsgvo.art4.0.nr11-consent"
abbrev dataBreachSource := "dsgvo.art4.0.nr12-data-breach"
abbrev healthDataSource := "dsgvo.art4.0.nr15-health-data"

/-- Die in Art. 4 Nr. 2 DSGVO aufgezählten Vorgänge. -/
def processingOperationNames : List String :=
  ["Erheben", "Erfassen", "Organisation", "Ordnen", "Speicherung", "Anpassung",
   "Veränderung", "Auslesen", "Abfragen", "Verwendung",
   "Offenlegung durch Übermittlung", "Verbreitung", "Bereitstellung", "Abgleich",
   "Verknüpfung", "Einschränkung", "Löschen", "Vernichtung"]

/-- Die in Art. 4 Nr. 12 DSGVO aufgezählten Folgen einer Sicherheitsverletzung. -/
def breachConsequenceNames : List String :=
  ["Vernichtung", "Verlust", "Veränderung", "Offenlegung", "Zugang"]

structure Facts where
  subject : String := ""
  refersNaturalPerson : Evidence := .no
  identifiable : Evidence := .no
  operation : String := ""
  decidesPurposesMeans : Evidence := .no
  processesOnBehalf : Evidence := .no
  voluntary : Evidence := .no
  forSpecificCase : Evidence := .no
  informed : Evidence := .no
  unambiguous : Evidence := .no
  declarationOrConfirmingAct : Evidence := .no
  securityIncident : Evidence := .no
  breachConsequences : List String := []
  processedDataState : Evidence := .no
  withoutAdditionalInfoNotAssignable : Evidence := .no
  additionalInfoKeptSeparate : Evidence := .no
  technicalOrganisationalMeasures : Evidence := .no
  refersHealth : Evidence := .no
  healthStateInfo : Evidence := .no
  deriving Repr

/-- Art. 4 Nr. 1: Informationen über eine identifizierte oder identifizierbare natürliche Person. -/
def Facts.personalData (f : Facts) : Guard := .all [
  .fact "Die Information bezieht sich auf eine natürliche Person" f.refersNaturalPerson [personalDataSource],
  .fact "Die natürliche Person ist identifiziert oder identifizierbar" f.identifiable [personalDataSource]]

/-- Art. 4 Nr. 2: aufgezählter Vorgang im Zusammenhang mit personenbezogenen Daten. -/
def Facts.processing (f : Facts) : Guard := .all [
  f.personalData,
  .check "Ausgeführter Vorgang oder Vorgangsreihe aus der Aufzählung des Art. 4 Nr. 2"
    (processingOperationNames.contains f.operation)]

/-- Art. 4 Nr. 5: Verarbeitung, die ohne zusätzliche Informationen keine Zuordnung mehr erlaubt. -/
def Facts.pseudonymisation (f : Facts) : Guard := .all [
  f.processing,
  .fact "Ohne Hinzuziehung zusätzlicher Informationen nicht mehr zuordenbar"
    f.withoutAdditionalInfoNotAssignable [pseudonymisationSource],
  .fact "Zusätzliche Informationen werden gesondert aufbewahrt"
    f.additionalInfoKeptSeparate [pseudonymisationSource],
  .fact "Technische und organisatorische Maßnahmen gewährleisten die Nichtzuweisung"
    f.technicalOrganisationalMeasures [pseudonymisationSource]]

/-- Art. 4 Nr. 7: Entscheidung allein oder gemeinsam über Zwecke und Mittel. -/
def Facts.isController (f : Facts) : Guard := .all [
  .fact "Entscheidet allein oder gemeinsam mit anderen über Zwecke und Mittel der Verarbeitung"
    f.decidesPurposesMeans [controllerSource]]

/-- Art. 4 Nr. 8: Verarbeitung im Auftrag des Verantwortlichen. -/
def Facts.isProcessor (f : Facts) : Guard := .all [
  f.processing,
  .fact "Verarbeitet personenbezogene Daten im Auftrag des Verantwortlichen"
    f.processesOnBehalf [processorSource]]

/-- Art. 4 Nr. 11: freiwillige, für den bestimmten Fall, informierte und unmissverständliche Willensbekundung. -/
def Facts.consentDefinition (f : Facts) : Guard := .all [
  .fact "Willensbekundung freiwillig" f.voluntary [consentSource],
  .fact "Willensbekundung für den bestimmten Fall" f.forSpecificCase [consentSource],
  .fact "Willensbekundung in informierter Weise" f.informed [consentSource],
  .fact "Willensbekundung unmissverständlich" f.unambiguous [consentSource],
  .fact "Willensbekundung durch Erklärung oder sonstige eindeutige bestätigende Handlung"
    f.declarationOrConfirmingAct [consentSource]]

/-- Art. 4 Nr. 12: Sicherheitsverletzung mit aufgezählter Folge. -/
def Facts.dataBreach (f : Facts) : Guard := .all [
  .fact "Verletzung der Sicherheit" f.securityIncident [dataBreachSource],
  .check "Folge Vernichtung, Verlust, Veränderung, unbefugte Offenlegung oder unbefugter Zugang"
    (breachConsequenceNames.any fun c => f.breachConsequences.contains c),
  .fact "Die Daten wurden übermittelt, gespeichert oder auf sonstige Weise verarbeitet"
    f.processedDataState [dataBreachSource]]

/-- Art. 4 Nr. 15: personenbezogene Daten mit Gesundheitsbezug und Gesundheitszustandsinformation. -/
def Facts.healthData (f : Facts) : Guard := .all [
  f.personalData,
  .fact "Bezug zu körperlicher oder geistiger Gesundheit einschließlich Gesundheitsdienstleistungen"
    f.refersHealth [healthDataSource],
  .fact "Information über den Gesundheitszustand" f.healthStateInfo [healthDataSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"dsgvo-art4-nr1-personal-data", [personalDataSource], f.subject,
     "Es liegen personenbezogene Daten vor (Art. 4 Nr. 1)", f.personalData, none⟩,
   ⟨"dsgvo-art4-nr2-processing", [personalDataSource, processingSource], f.subject,
     "Es liegt eine Verarbeitung vor (Art. 4 Nr. 2)", f.processing, none⟩,
   ⟨"dsgvo-art4-nr5-pseudonymisation", [personalDataSource, processingSource, pseudonymisationSource],
     f.subject, "Es liegt eine Pseudonymisierung vor (Art. 4 Nr. 5)", f.pseudonymisation, none⟩,
   ⟨"dsgvo-art4-nr7-controller", [controllerSource], f.subject,
     "Es liegt ein Verantwortlicher vor (Art. 4 Nr. 7)", f.isController, none⟩,
   ⟨"dsgvo-art4-nr8-processor", [personalDataSource, processingSource, processorSource], f.subject,
     "Es liegt ein Auftragsverarbeiter vor (Art. 4 Nr. 8)", f.isProcessor, none⟩,
   ⟨"dsgvo-art4-nr11-consent", [consentSource], f.subject,
     "Es liegt eine Einwilligung im Sinne des Art. 4 Nr. 11 vor", f.consentDefinition, none⟩,
   ⟨"dsgvo-art4-nr12-data-breach", [dataBreachSource], f.subject,
     "Es liegt eine Verletzung des Schutzes personenbezogener Daten vor (Art. 4 Nr. 12)", f.dataBreach, none⟩,
   ⟨"dsgvo-art4-nr15-health-data", [personalDataSource, healthDataSource], f.subject,
     "Es liegen Gesundheitsdaten vor (Art. 4 Nr. 15)", f.healthData, none⟩]

namespace Examples

def namedEmail : Facts :=
  { subject := "Name und E-Mail-Adresse", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Speicherung" }

def anonymisedStatistics : Facts :=
  { subject := "Anonymisierte Statistik", refersNaturalPerson := .no, identifiable := .no,
    operation := "Verwendung" }

def accountingProcessing : Facts :=
  { subject := "Buchhaltungssoftware", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Speicherung", processedDataState := .yes }

def itProcessor : Facts :=
  { subject := "IT-Dienstleister", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Verwendung", processesOnBehalf := .yes }

def selfDecidingProvider : Facts :=
  { subject := "Anbieter mit eigener Kundendatenbank", refersNaturalPerson := .yes,
    identifiable := .yes, operation := "Speicherung", decidesPurposesMeans := .yes }

def doubleOptInConsent : Facts :=
  { subject := "Doppelte Opt-in-Anmeldung", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Erheben", voluntary := .yes, forSpecificCase := .yes, informed := .yes,
    unambiguous := .yes, declarationOrConfirmingAct := .yes }

def incompleteConsent : Facts :=
  { doubleOptInConsent with informed := .no, unambiguous := .no }

def ransomwareBreach : Facts :=
  { subject := "Ransomware-Vorfall", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Vernichtung", securityIncident := .yes,
    breachConsequences := ["Vernichtung"], processedDataState := .yes }

def routineDeletion : Facts :=
  { subject := "Planmäßiges Löschen", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Löschen", processedDataState := .yes }

def pseudonymisedResearch : Facts :=
  { subject := "Pseudonymisierte Forschungsdaten", refersNaturalPerson := .yes,
    identifiable := .yes, operation := "Verknüpfung",
    withoutAdditionalInfoNotAssignable := .yes, additionalInfoKeptSeparate := .yes,
    technicalOrganisationalMeasures := .yes }

def researchWithoutSeparation : Facts :=
  { subject := "Forschungsdaten ohne Trennung", refersNaturalPerson := .yes,
    identifiable := .yes, operation := "Verknüpfung",
    withoutAdditionalInfoNotAssignable := .no, additionalInfoKeptSeparate := .no,
    technicalOrganisationalMeasures := .no }

def diagnosis : Facts :=
  { subject := "Arztdiagnose", refersNaturalPerson := .yes, identifiable := .yes,
    operation := "Erheben", refersHealth := .yes, healthStateInfo := .yes }

theorem personal_data_requires_identifiability :
    namedEmail.personalData.established ∧
    anonymisedStatistics.personalData.established false ∧
    anonymisedStatistics.processing.established false ∧
    ({ namedEmail with identifiable := .no } : Facts).personalData.established false ∧
    ({ namedEmail with refersNaturalPerson := .no } : Facts).personalData.established false := by
  decide

theorem processing_requires_listed_operation :
    accountingProcessing.processing.established ∧
    ({ accountingProcessing with operation := "Ansehen" } : Facts).processing.established false ∧
    ({ accountingProcessing with identifiable := .no } : Facts).processing.established false ∧
    processingOperationNames.contains "Speicherung" ∧
    !(processingOperationNames.contains "Ansehen") := by
  decide

theorem pseudonymisation_requires_separation_and_measures :
    pseudonymisedResearch.pseudonymisation.established ∧
    researchWithoutSeparation.pseudonymisation.established false ∧
    ({ pseudonymisedResearch with additionalInfoKeptSeparate := .no } :
      Facts).pseudonymisation.established false ∧
    ({ pseudonymisedResearch with withoutAdditionalInfoNotAssignable := .no } :
      Facts).pseudonymisation.established false ∧
    ({ pseudonymisedResearch with technicalOrganisationalMeasures := .no } :
      Facts).pseudonymisation.established false := by
  decide

theorem controller_and_processor_are_distinct :
    itProcessor.isProcessor.established ∧
    itProcessor.isController.established false ∧
    selfDecidingProvider.isController.established ∧
    selfDecidingProvider.isProcessor.established false := by
  decide

theorem consent_definition_requires_all_elements :
    doubleOptInConsent.consentDefinition.established ∧
    incompleteConsent.consentDefinition.established false ∧
    ({ doubleOptInConsent with voluntary := .no } : Facts).consentDefinition.established false ∧
    ({ doubleOptInConsent with forSpecificCase := .no } :
      Facts).consentDefinition.established false ∧
    ({ doubleOptInConsent with declarationOrConfirmingAct := .no } :
      Facts).consentDefinition.established false := by
  decide

theorem data_breach_requires_incident_and_consequence :
    ransomwareBreach.dataBreach.established ∧
    routineDeletion.dataBreach.established false ∧
    ({ ransomwareBreach with breachConsequences := [] } : Facts).dataBreach.established false ∧
    ({ ransomwareBreach with securityIncident := .no } : Facts).dataBreach.established false ∧
    ({ ransomwareBreach with processedDataState := .no } : Facts).dataBreach.established false ∧
    ({ ransomwareBreach with breachConsequences := ["Verlust"] } :
      Facts).dataBreach.established := by
  decide

theorem health_data_requires_health_reference :
    diagnosis.healthData.established ∧
    ({ diagnosis with refersHealth := .no } : Facts).healthData.established false ∧
    ({ diagnosis with healthStateInfo := .no } : Facts).healthData.established false ∧
    ({ diagnosis with identifiable := .no } : Facts).healthData.established false ∧
    namedEmail.healthData.established false := by
  decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"dsgvo-art4-" ++ id, description, f.findings, none, [],
    ["Identifizierbarkeit, Vorgang, Zweck- und Mittelentscheidung, Auftragsbezug, Einwilligungselemente, Sicherheitsfolge, Trennung und Maßnahmen sowie Gesundheitsbezug sind als Evidence- oder Listeneingaben festgestellt; qualitative Bewertungen sind nicht modelliert."]⟩

def cases : List PackageCase := [
  demo "nr1-name-email" "Name und E-Mail-Adresse einer identifizierten Person." namedEmail,
  demo "nr1-anonymised-statistics" "Anonymisierte Statistik ohne Personenbezug." anonymisedStatistics,
  demo "nr2-accounting-processing" "Buchhaltungssoftware speichert Rechnungen mit Kundennamen." accountingProcessing,
  demo "nr8-processor-it-provider" "IT-Dienstleister verarbeitet im Auftrag des Verantwortlichen." itProcessor,
  demo "nr7-controller-provider" "Anbieter entscheidet selbst über Zwecke und Mittel seiner Kundendatenbank." selfDecidingProvider,
  demo "nr11-double-opt-in-consent" "Doppelte Opt-in-Anmeldung mit freiwilliger, für den bestimmten Fall informierter und unmissverständlicher Bestätigung." doubleOptInConsent,
  demo "nr11-incomplete-consent" "Anmeldung ohne informierte und unmissverständliche Willensbekundung." incompleteConsent,
  demo "nr12-ransomware-breach" "Ransomware vernichtet gespeicherte personenbezogene Daten." ransomwareBreach,
  demo "nr12-routine-deletion" "Planmäßiges Löschen nach Ablauf der Aufbewahrungsfrist ohne Sicherheitsvorfall." routineDeletion,
  demo "nr5-pseudonymised-research" "Pseudonymisierte Forschungsdaten; Zusatzinformationen gesondert aufbewahrt unter technischen und organisatorischen Maßnahmen." pseudonymisedResearch,
  demo "nr5-research-without-separation" "Forschungsdaten lassen sich ohne Zusatzinformationen zuordnen; keine gesonderte Aufbewahrung und keine Maßnahmen." researchWithoutSeparation,
  demo "nr15-diagnosis-health-data" "Arztdiagnose zur körperlichen Gesundheit mit Information über den Gesundheitszustand." diagnosis
]

end Examples

def package : Package := ⟨"definitions", "Begriffsbestimmungen nach Art. 4 DSGVO (Nr. 1, 2, 5, 7, 8, 11, 12 und 15)", Examples.cases⟩

end GermanLegalLean.DSGVO.Definitions
