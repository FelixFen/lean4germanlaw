import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.PrinciplesAndLawfulness

open BGB

abbrev art5aSource := "dsgvo.art5.1.a-lawfulness"
abbrev art5bSource := "dsgvo.art5.1.b-purpose-limitation"
abbrev art5cSource := "dsgvo.art5.1.c-data-minimisation"
abbrev art5dSource := "dsgvo.art5.1.d-accuracy"
abbrev art5eSource := "dsgvo.art5.1.e-storage-limitation"
abbrev art5fSource := "dsgvo.art5.1.f-integrity-confidentiality"
abbrev art5AccountabilitySource := "dsgvo.art5.2.accountability"
abbrev art6IntroSource := "dsgvo.art6.1.intro-lawfulness"
abbrev art6aSource := "dsgvo.art6.1.a-consent"
abbrev art6bSource := "dsgvo.art6.1.b-contract"
abbrev art6cSource := "dsgvo.art6.1.c-legal-obligation"
abbrev art6dSource := "dsgvo.art6.1.d-vital-interests"
abbrev art6eSource := "dsgvo.art6.1.e-public-task"
abbrev art6fSource := "dsgvo.art6.1.f-legitimate-interests"
abbrev art6AuthoritySource := "dsgvo.art6.1.authority-exclusion"
abbrev art6Abs4IntroSource := "dsgvo.art6.4.intro-compatibility-test"
abbrev art6Abs4aSource := "dsgvo.art6.4.a-link-between-purposes"
abbrev art6Abs4bSource := "dsgvo.art6.4.b-context-of-collection"
abbrev art6Abs4cSource := "dsgvo.art6.4.c-nature-of-data"
abbrev art6Abs4dSource := "dsgvo.art6.4.d-consequences"
abbrev art6Abs4eSource := "dsgvo.art6.4.e-safeguards"

inductive LawfulnessBasis where
  | consent
  | contract
  | legalObligation
  | vital
  | publicTask
  | legitimateInterests
  deriving Repr, DecidableEq, BEq

/-- Festgestellte oder nicht festgestellte Merkmale einer Verarbeitung
    nach Art. 5 und 6 DSGVO. Alle Evidence-Felder sind Fallprämissen. -/
structure Processing where
  actor : String
  lawfulFairTransparent : Evidence := .yes
  purposeSpecifiedAndCompatible : Evidence := .yes
  adequateRelevantLimited : Evidence := .yes
  accurate : Evidence := .yes
  storageLimited : Evidence := .yes
  secure : Evidence := .yes
  controller : Evidence := .yes
  canDemonstrateCompliance : Evidence := .yes
  consentGiven : Evidence := .no
  contractNecessary : Evidence := .no
  legalObligationNecessary : Evidence := .no
  vitalInterestsNecessary : Evidence := .no
  publicTaskNecessary : Evidence := .no
  legitimateInterestsNecessary : Evidence := .no
  overriddenInterests : Evidence := .no
  authorityTask : Evidence := .no
  otherPurposeWithoutConsentOrLaw : Evidence := .no
  link : Evidence := .yes
  context : Evidence := .yes
  dataNature : Evidence := .yes
  consequences : Evidence := .yes
  safeguards : Evidence := .yes
  deriving Repr

def Processing.basisEvidence (p : Processing) : LawfulnessBasis → Evidence
  | .consent => p.consentGiven
  | .contract => p.contractNecessary
  | .legalObligation => p.legalObligationNecessary
  | .vital => p.vitalInterestsNecessary
  | .publicTask => p.publicTaskNecessary
  | .legitimateInterests => p.legitimateInterestsNecessary

def Processing.principlesSatisfied (p : Processing) : Guard := .all [
  .fact "a) Verarbeitung auf rechtmäßige Weise, nach Treu und Glauben und nachvollziehbar" p.lawfulFairTransparent [art5aSource],
  .fact "b) Erhebung für festgelegte, eindeutige und legitime Zwecke, keine unvereinbare Weiterverarbeitung" p.purposeSpecifiedAndCompatible [art5bSource],
  .fact "c) Dem Zweck angemessen, erheblich und auf das notwendige Maß beschränkt" p.adequateRelevantLimited [art5cSource],
  .fact "d) Sachlich richtig und erforderlichenfalls auf dem neuesten Stand" p.accurate [art5dSource],
  .fact "e) Identifizierung nur so lange wie für die Zwecke erforderlich" p.storageLimited [art5eSource],
  .fact "f) Angemessene Sicherheit einschließlich Schutz vor unbefugter oder unrechtmäßiger Verarbeitung" p.secure [art5fSource]]

def Processing.accountability (p : Processing) : Guard := .all [
  .fact "Die handelnde Stelle ist Verantwortlicher" p.controller [art5AccountabilitySource],
  .fact "Der Verantwortliche ist für die Einhaltung des Absatzes 1 verantwortlich und kann sie nachweisen" p.canDemonstrateCompliance [art5AccountabilitySource]]

def Processing.lawfulProcessing (p : Processing) : Guard := .any [
  .fact "a) Einwilligung der betroffenen Person für einen oder mehrere bestimmte Zwecke" p.consentGiven [art6aSource],
  .fact "b) Erforderlichkeit für Vertrag oder vorvertragliche Maßnahmen auf Anfrage" p.contractNecessary [art6bSource],
  .fact "c) Erforderlichkeit zur Erfüllung einer rechtlichen Verpflichtung des Verantwortlichen" p.legalObligationNecessary [art6cSource],
  .fact "d) Erforderlichkeit zum Schutz lebenswichtiger Interessen" p.vitalInterestsNecessary [art6dSource],
  .fact "e) Erforderlichkeit für eine Aufgabe im öffentlichen Interesse oder in Ausübung öffentlicher Gewalt" p.publicTaskNecessary [art6eSource],
  .all [
    .fact "f) Erforderlichkeit zur Wahrung berechtigter Interessen des Verantwortlichen oder eines Dritten" p.legitimateInterestsNecessary [art6fSource],
    .deny (.fact "Interessen oder Grundrechte der betroffenen Person überwiegen" p.overriddenInterests [art6fSource]),
    .deny (.fact "Verarbeitung durch eine Behörde in Erfüllung ihrer Aufgaben" p.authorityTask [art6AuthoritySource])]]

def Processing.purposeCompatible (p : Processing) : Guard := .all [
  .fact "Weiterverarbeitung zu anderem Zweck ohne Einwilligung oder Rechtsvorschrift nach Art. 6 Abs. 4 Eingang" p.otherPurposeWithoutConsentOrLaw [art6Abs4IntroSource],
  .fact "a) Verbindung zwischen ursprünglichen und beabsichtigten Zwecken" p.link [art6Abs4aSource],
  .fact "b) Zusammenhang der Erhebung, insbesondere Verhältnis zum Verantwortlichen" p.context [art6Abs4bSource],
  .fact "c) Art der personenbezogenen Daten" p.dataNature [art6Abs4cSource],
  .fact "d) Mögliche Folgen der beabsichtigten Weiterverarbeitung" p.consequences [art6Abs4dSource],
  .fact "e) Vorhandensein geeigneter Garantien wie Verschlüsselung oder Pseudonymisierung" p.safeguards [art6Abs4eSource]]

def Processing.findings (p : Processing) : List (Branch String) :=
  [⟨"dsgvo-art5-principles", [art5aSource, art5bSource, art5cSource, art5dSource, art5eSource, art5fSource], p.actor,
     "Grundsätze nach Art. 5 Abs. 1 erfüllt", p.principlesSatisfied, none⟩,
   ⟨"dsgvo-art5-accountability", [art5AccountabilitySource], p.actor,
     "Rechenschaftspflicht nach Art. 5 Abs. 2 erfüllt", p.accountability, none⟩,
   ⟨"dsgvo-art6-lawful", [art6IntroSource, art6aSource, art6bSource, art6cSource, art6dSource, art6eSource, art6fSource, art6AuthoritySource], p.actor,
     "Verarbeitung ist nach Art. 6 Abs. 1 rechtmäßig", p.lawfulProcessing, none⟩,
   ⟨"dsgvo-art6-purpose-compatible", [art6Abs4IntroSource, art6Abs4aSource, art6Abs4bSource, art6Abs4cSource, art6Abs4dSource, art6Abs4eSource], p.actor,
     "Weiterverarbeitung zu anderem Zweck ist nach Art. 6 Abs. 4 vereinbar", p.purposeCompatible, none⟩]

namespace Examples

def contractProcessing : Processing := { actor := "Händlerin", contractNecessary := .yes }
def consentProcessing : Processing := { actor := "Verein", consentGiven := .yes }
def legalObligationProcessing : Processing := { actor := "Arbeitgeber", legalObligationNecessary := .yes }
def vitalProcessing : Processing := { actor := "Krankenhaus", vitalInterestsNecessary := .yes }
def publicTaskProcessing : Processing := { actor := "Behörde", publicTaskNecessary := .yes, authorityTask := .yes }
def legitimateBalancedProcessing : Processing := { actor := "Hausverwaltung", legitimateInterestsNecessary := .yes }
def legitimateOverriddenProcessing : Processing := { legitimateBalancedProcessing with overriddenInterests := .yes }
def authorityLegitimateProcessing : Processing := { actor := "Behörde", legitimateInterestsNecessary := .yes, authorityTask := .yes }
def noBasisProcessing : Processing := { actor := "Werbeunternehmen" }
def compatibleProcessing : Processing := { actor := "Versandhändler", otherPurposeWithoutConsentOrLaw := .yes }
def incompatibleProcessing : Processing := { compatibleProcessing with consequences := .no }

theorem ordinary_processing_satisfies_all_principles :
    contractProcessing.principlesSatisfied.established ∧
    ({ contractProcessing with purposeSpecifiedAndCompatible := .no } : Processing).principlesSatisfied.established false ∧
    ({ contractProcessing with secure := .no } : Processing).principlesSatisfied.established false := by decide

theorem accountability_requires_responsible_and_demonstrable_compliance :
    contractProcessing.accountability.established ∧
    ({ contractProcessing with canDemonstrateCompliance := .no } : Processing).accountability.established false ∧
    ({ contractProcessing with controller := .no } : Processing).accountability.established false := by decide

theorem contract_is_a_lawful_basis :
    contractProcessing.lawfulProcessing.established := by decide

theorem consent_is_a_lawful_basis_and_no_basis_is_unlawful :
    consentProcessing.lawfulProcessing.established ∧
    noBasisProcessing.lawfulProcessing.established false := by decide

theorem legal_obligation_vital_interests_and_public_task_are_lawful_bases :
    legalObligationProcessing.lawfulProcessing.established ∧
    vitalProcessing.lawfulProcessing.established ∧
    publicTaskProcessing.lawfulProcessing.established := by decide

theorem legitimate_interests_depend_on_balancing_and_authority_exclusion :
    legitimateBalancedProcessing.lawfulProcessing.established ∧
    legitimateOverriddenProcessing.lawfulProcessing.established false ∧
    authorityLegitimateProcessing.lawfulProcessing.established false := by decide

theorem purpose_change_compatibility_depends_on_all_factors :
    compatibleProcessing.purposeCompatible.established ∧
    incompatibleProcessing.purposeCompatible.established false ∧
    ({ compatibleProcessing with safeguards := .no } : Processing).purposeCompatible.established false := by decide

theorem lawfulness_basis_evidence_mapping :
    contractProcessing.basisEvidence .contract = .yes ∧
    consentProcessing.basisEvidence .consent = .yes ∧
    legalObligationProcessing.basisEvidence .legalObligation = .yes ∧
    vitalProcessing.basisEvidence .vital = .yes ∧
    publicTaskProcessing.basisEvidence .publicTask = .yes ∧
    legitimateBalancedProcessing.basisEvidence .legitimateInterests = .yes ∧
    noBasisProcessing.basisEvidence .contract = .no := by decide

private def demo (id description issue : String) (p : Processing) : PackageCase :=
  ⟨"dsgvo-" ++ id, description, p.findings, none, [], [issue]⟩

def cases : List PackageCase := [
  demo "art5-6-contract-fulfilment" "Die Händlerin verarbeitet die Anschrift der Kundin zur Vertragserfüllung; alle Grundsätze sind festgestellt."
    "Die Erforderlichkeit für den Vertrag ist Eingabe; die Art. 7, 9 und 13 DSGVO sind nicht Teil des Pakets." contractProcessing,
  demo "art5-missing-purpose-binding" "Die Händlerin verarbeitet die Anschrift der Kundin, ohne dass die Zweckbindung festgestellt ist."
    "Die Zweckbindung ist Eingabe; die Ausnahme für Archiv-, Forschungs- und Statistikzwecke nach Art. 89 Abs. 1 ist nicht modelliert."
    { contractProcessing with purposeSpecifiedAndCompatible := .no },
  demo "art6-consent-basis" "Der Verein verarbeitet die Mitgliedsdaten mit festgestellter Einwilligung für bestimmte Zwecke."
    "Die Wirksamkeit der Einwilligung nach Art. 7 ist nicht modelliert; sie ist Eingabe." consentProcessing,
  demo "art6-no-basis" "Für die Verarbeitung liegen keine festgestellten Bedingungen des Art. 6 Abs. 1 vor."
    "Ob eine Bedingung des Art. 6 Abs. 1 erfüllt ist, ist Eingabe; eine Abwägung erfolgt nicht." noBasisProcessing,
  demo "art6-legal-obligation-basis" "Der Arbeitgeber verarbeitet Lohndaten zur Erfüllung einer festgestellten rechtlichen Verpflichtung."
    "Die konkrete Verpflichtung und ihre Rechtsgrundlage nach Art. 6 Abs. 3 sind nicht modelliert; sie sind Eingabe." legalObligationProcessing,
  demo "art6-vital-interests-basis" "Das Krankenhaus verarbeitet Daten, um lebenswichtige Interessen einer anderen Person zu schützen."
    "Die Notlage und die Erforderlichkeit sind Eingaben; Art. 9 Abs. 2 lit. c ist nicht modelliert." vitalProcessing,
  demo "art6-public-task-basis" "Die Behörde verarbeitet Daten zur Wahrnehmung einer ihr übertragenen Aufgabe im öffentlichen Interesse."
    "Die übertragene Aufgabe und Art. 6 Abs. 3 sind nicht modelliert; der Behördenausschluss betrifft nur lit. f." publicTaskProcessing,
  demo "art6-legitimate-interests-balanced" "Die Hausverwaltung verarbeitet Daten zur Wahrung berechtigter Interessen; ein Überwiegen ist nicht festgestellt."
    "Die Abwägung der Interessen ist ein Evidence-Eingabefeld und wird nicht hergeleitet." legitimateBalancedProcessing,
  demo "art6-legitimate-interests-overridden" "Die Hausverwaltung beruft sich auf berechtigte Interessen, die Interessen der betroffenen Person überwiegen aber."
    "Die Abwägung der Interessen ist ein Evidence-Eingabefeld und wird nicht hergeleitet." legitimateOverriddenProcessing,
  demo "art6-authority-legitimate-excluded" "Eine Behörde beruft sich für ihre Aufgabenerfüllung auf berechtigte Interessen nach lit. f."
    "Der Behördenausschluss für lit. f ist modelliert; andere Rechtsgrundlagen wie lit. e werden hier nicht geprüft." authorityLegitimateProcessing,
  demo "art5-accountability-not-demonstrable" "Die Händlerin kann die Einhaltung der Grundsätze des Art. 5 Abs. 1 nicht nachweisen."
    "Welche Nachweise genügen, ist nicht modelliert und bleibt Eingabe; die Verantwortlicheneigenschaft nach Art. 4 Nr. 7 ist nicht modelliert."
    { contractProcessing with canDemonstrateCompliance := .no },
  demo "art6-purpose-change-compatible" "Der Versandhändler verarbeitet die Daten zu einem anderen Zweck weiter; alle Faktoren des Art. 6 Abs. 4 sind festgestellt."
    "Die Faktoren des Art. 6 Abs. 4 sind wegen unter anderem nicht abschließend; Gewichtung und Schwelle der Vereinbarkeit sind nicht modelliert." compatibleProcessing,
  demo "art6-purpose-change-incompatible" "Der Versandhändler verarbeitet die Daten zu einem anderen Zweck weiter; schwerwiegende Folgen für die betroffenen Personen sind festgestellt."
    "Die Faktoren des Art. 6 Abs. 4 sind wegen unter anderem nicht abschließend; Gewichtung und Schwelle der Vereinbarkeit sind nicht modelliert." incompatibleProcessing
]

end Examples

def package : Package := ⟨"principles-lawfulness", "Grundsätze für die Verarbeitung personenbezogener Daten und Rechtmäßigkeit der Verarbeitung nach Art. 5 und 6 DSGVO", Examples.cases⟩

end GermanLegalLean.DSGVO.PrinciplesAndLawfulness
