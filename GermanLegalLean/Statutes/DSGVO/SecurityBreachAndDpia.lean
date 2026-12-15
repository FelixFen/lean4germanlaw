import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.DSGVO.SecurityBreachAndDpia

open BGB

abbrev art25ByDesignSource := "dsgvo.art25.1.data-protection-by-design"
abbrev art25ByDefaultSource := "dsgvo.art25.2.by-default-required"
abbrev art25ByDefaultScopeSource := "dsgvo.art25.2.by-default-scope"
abbrev art32IntroSource := "dsgvo.art32.1.adequate-protection"
abbrev art32aSource := "dsgvo.art32.1.a-pseudonymisation-encryption"
abbrev art32bSource := "dsgvo.art32.1.b-confidentiality-integrity-availability-resilience"
abbrev art32cSource := "dsgvo.art32.1.c-restore-availability"
abbrev art32dSource := "dsgvo.art32.1.d-regular-review"
abbrev art32Abs4Source := "dsgvo.art32.4.instructed-persons-only"
abbrev art33NotificationSource := "dsgvo.art33.1.notification-within-72h"
abbrev art33NoRiskSource := "dsgvo.art33.1.no-risk-exception"
abbrev art33LateSource := "dsgvo.art33.1.late-justification"
abbrev art33ProcessorSource := "dsgvo.art33.2.processor-notification"
abbrev art33aSource := "dsgvo.art33.3.a-breach-description"
abbrev art33cSource := "dsgvo.art33.3.c-likely-consequences"
abbrev art34MainSource := "dsgvo.art34.1.subject-notification-high-risk"
abbrev art34aSource := "dsgvo.art34.3.a-encryption-exception"
abbrev art34bSource := "dsgvo.art34.3.b-subsequent-measures-exception"
abbrev art34cSource := "dsgvo.art34.3.c-disproportionate-effort-exception"
abbrev art35MainSource := "dsgvo.art35.1.dpia-before-high-risk"
abbrev art35aSource := "dsgvo.art35.3.a-systematic-automated-evaluation"
abbrev art35bSource := "dsgvo.art35.3.b-large-scale-special-categories"
abbrev art35cSource := "dsgvo.art35.3.c-large-scale-public-monitoring"
abbrev art35NecessitySource := "dsgvo.art35.7.b-necessity-proportionality"
abbrev art35RisksSource := "dsgvo.art35.7.c-risk-assessment"

structure Breach where
  actor : String
  knownAt : Tick := 100
  reportedAt : Tick := 172
  lateJustificationAttached : Bool := false
  riskLikely : Evidence := .yes
  noRiskLikely : Evidence := .no
  highRiskLikely : Evidence := .no
  processorKnown : Evidence := .no
  breachDescriptionProvided : Evidence := .yes
  likelyConsequencesProvided : Evidence := .yes
  encryptedDataInaccessible : Evidence := .no
  subsequentMeasuresRemoveHighRisk : Evidence := .no
  disproportionateEffort : Evidence := .no
  deriving Repr

structure SecurityFacts where
  technicalOrganisationalMeasures : Evidence := .yes
  stateOfArtConsidered : Evidence := .yes
  implementationCostsConsidered : Evidence := .yes
  natureScopePurposesConsidered : Evidence := .yes
  riskProbabilitySeverityConsidered : Evidence := .yes
  byDefaultMinimised : Evidence := .yes
  byDefaultScopeConsidered : Evidence := .yes
  protectionLevelAdequate : Evidence := .yes
  pseudonymisedOrEncrypted : Evidence := .yes
  confidentialityEnsured : Evidence := .yes
  restoreCapable : Evidence := .yes
  reviewProcedure : Evidence := .yes
  instructedPersonsOnly : Evidence := .yes
  deriving Repr

structure DpiaFacts where
  likelyHighRisk : Evidence := .no
  triggerA : Evidence := .no
  triggerB : Evidence := .no
  triggerC : Evidence := .no
  necessityAssessed : Evidence := .no
  risksAssessed : Evidence := .no
  deriving Repr

def Breach.authorityNotificationTimely (b : Breach) : Guard := .all [
  .fact "Verletzung führt voraussichtlich zu einem Risiko (Art. 33 Abs. 1 Satz 1)" b.riskLikely [art33NotificationSource],
  .deny (.fact "Verletzung führt voraussichtlich nicht zu einem Risiko (Ausnahme Art. 33 Abs. 1)" b.noRiskLikely [art33NoRiskSource]),
  .check "Meldung binnen 72 Stunden" (b.reportedAt ≤ b.knownAt + 72)]

def Breach.lateNotificationJustified (b : Breach) : Guard := .all [
  .check "Meldung nicht binnen 72 Stunden" (b.knownAt + 72 < b.reportedAt),
  .check "Begründung für die Verzögerung beigefügt" b.lateJustificationAttached,
  .fact "Begründung für die Verzögerung beizufügen (Art. 33 Abs. 1 Satz 2)"
    (if b.lateJustificationAttached then Evidence.yes else Evidence.no) [art33LateSource]]

def Breach.processorNotificationDue (b : Breach) : Guard :=
  .fact "Auftragsverarbeiter meldet Verletzung unverzüglich an Verantwortlichen (Art. 33 Abs. 2)"
    b.processorKnown [art33ProcessorSource]

def Breach.authorityNotificationContent (b : Breach) : Guard := .all [
  .fact "Beschreibung der Art der Verletzung (Art. 33 Abs. 3 lit. a)" b.breachDescriptionProvided [art33aSource],
  .fact "Beschreibung der wahrscheinlichen Folgen (Art. 33 Abs. 3 lit. c)" b.likelyConsequencesProvided [art33cSource]]

def Breach.subjectNotificationDue (b : Breach) : Guard := .all [
  .fact "Hohes Risiko für betroffene Personen (Art. 34 Abs. 1)" b.highRiskLikely [art34MainSource],
  .deny (.any [
    .fact "Daten durch Sicherheitsvorkehrungen für Unbefugte unzugänglich (Art. 34 Abs. 3 lit. a)" b.encryptedDataInaccessible [art34aSource],
    .fact "Nachfolgende Maßnahmen beseitigen hohes Risiko (Art. 34 Abs. 3 lit. b)" b.subsequentMeasuresRemoveHighRisk [art34bSource],
    .fact "Unverhältnismäßiger Aufwand für Benachrichtigung (Art. 34 Abs. 3 lit. c)" b.disproportionateEffort [art34cSource]])]

def Breach.findings (b : Breach) : List (Branch String) :=
  [⟨"art33-timely-notification", [art33NotificationSource, art33NoRiskSource], b.actor,
     "Meldung an die Aufsichtsbehörde binnen 72 Stunden", b.authorityNotificationTimely, none⟩,
   ⟨"art33-late-justified", [art33LateSource], b.actor,
     "Verspätete Meldung mit Begründung für die Verzögerung", b.lateNotificationJustified, none⟩,
   ⟨"art33-processor-notification", [art33ProcessorSource], b.actor,
     "Unverzügliche Meldung des Auftragsverarbeiters an den Verantwortlichen", b.processorNotificationDue, none⟩,
   ⟨"art33-notification-content", [art33aSource, art33cSource], b.actor,
     "Meldung mit Beschreibung der Art und der wahrscheinlichen Folgen", b.authorityNotificationContent, none⟩,
   ⟨"art34-subject-notification", [art34MainSource, art34aSource, art34bSource, art34cSource], b.actor,
     "Unverzügliche Benachrichtigung der betroffenen Person", b.subjectNotificationDue, none⟩]

def SecurityFacts.byDesign (s : SecurityFacts) : Guard := .all [
  .fact "Stand der Technik berücksichtigt (Art. 25 Abs. 1)" s.stateOfArtConsidered [art25ByDesignSource],
  .fact "Implementierungskosten berücksichtigt (Art. 25 Abs. 1)" s.implementationCostsConsidered [art25ByDesignSource],
  .fact "Art, Umfang, Umstände und Zwecke berücksichtigt (Art. 25 Abs. 1)" s.natureScopePurposesConsidered [art25ByDesignSource],
  .fact "Eintrittswahrscheinlichkeit und Schwere der Risiken berücksichtigt (Art. 25 Abs. 1)" s.riskProbabilitySeverityConsidered [art25ByDesignSource],
  .fact "Geeignete technische und organisatorische Maßnahmen (Art. 25 Abs. 1)" s.technicalOrganisationalMeasures [art25ByDesignSource]]

def SecurityFacts.byDefault (s : SecurityFacts) : Guard := .all [
  .fact "Durch Voreinstellung nur erforderliche Daten (Art. 25 Abs. 2 Satz 1)" s.byDefaultMinimised [art25ByDefaultSource],
  .fact "Menge, Umfang, Speicherfrist und Zugänglichkeit voreingestellt begrenzt (Art. 25 Abs. 2 Satz 2)" s.byDefaultScopeConsidered [art25ByDefaultScopeSource]]

def SecurityFacts.securityMeasuresPresent (s : SecurityFacts) : Guard := .all [
  .fact "Dem Risiko angemessenes Schutzniveau (Art. 32 Abs. 1)" s.protectionLevelAdequate [art32IntroSource],
  .fact "Pseudonymisierung und Verschlüsselung (Art. 32 Abs. 1 lit. a)" s.pseudonymisedOrEncrypted [art32aSource],
  .fact "Vertraulichkeit, Integrität, Verfügbarkeit und Belastbarkeit auf Dauer (Art. 32 Abs. 1 lit. b)" s.confidentialityEnsured [art32bSource],
  .fact "Rasche Wiederherstellung von Verfügbarkeit und Zugang (Art. 32 Abs. 1 lit. c)" s.restoreCapable [art32cSource],
  .fact "Regelmäßige Überprüfung, Bewertung und Evaluierung (Art. 32 Abs. 1 lit. d)" s.reviewProcedure [art32dSource]]

def SecurityFacts.instructedOnly (s : SecurityFacts) : Guard :=
  .fact "Zugangsberechtigte Personen verarbeiten nur auf Anweisung (Art. 32 Abs. 4)"
    s.instructedPersonsOnly [art32Abs4Source]

def SecurityFacts.findings (actor : String) (s : SecurityFacts) : List (Branch String) :=
  [⟨"art25-by-design", [art25ByDesignSource], actor,
     "Geeignete technische und organisatorische Maßnahmen nach Art. 25 Abs. 1", s.byDesign, none⟩,
   ⟨"art25-by-default", [art25ByDefaultSource, art25ByDefaultScopeSource], actor,
     "Datenschutzfreundliche Voreinstellungen nach Art. 25 Abs. 2", s.byDefault, none⟩,
   ⟨"art32-security-measures", [art32IntroSource, art32aSource, art32bSource, art32cSource, art32dSource], actor,
     "Angemessenes Schutzniveau mit Maßnahmen nach Art. 32 Abs. 1", s.securityMeasuresPresent, none⟩,
   ⟨"art32-instructed-only", [art32Abs4Source], actor,
     "Verarbeitung nur auf Anweisung nach Art. 32 Abs. 4", s.instructedOnly, none⟩]

def DpiaFacts.dpiaRequired (d : DpiaFacts) : Guard := .any [
  .fact "Voraussichtlich hohes Risiko (Art. 35 Abs. 1)" d.likelyHighRisk [art35MainSource],
  .fact "Systematische umfassende automatisierte Bewertung (Art. 35 Abs. 3 lit. a)" d.triggerA [art35aSource],
  .fact "Umfangreiche Verarbeitung besonderer Kategorien oder Strafdaten (Art. 35 Abs. 3 lit. b)" d.triggerB [art35bSource],
  .fact "Systematische umfangreiche Überwachung öffentlich zugänglicher Bereiche (Art. 35 Abs. 3 lit. c)" d.triggerC [art35cSource]]

def DpiaFacts.dpiaContentAssessed (d : DpiaFacts) : Guard := .all [
  .fact "Notwendigkeit und Verhältnismäßigkeit bewertet (Art. 35 Abs. 7 lit. b)" d.necessityAssessed [art35NecessitySource],
  .fact "Risiken für betroffene Personen bewertet (Art. 35 Abs. 7 lit. c)" d.risksAssessed [art35RisksSource]]

def DpiaFacts.findings (actor : String) (d : DpiaFacts) : List (Branch String) :=
  [⟨"art35-dpia-required", [art35MainSource, art35aSource, art35bSource, art35cSource], actor,
     "Datenschutz-Folgenabschätzung erforderlich", d.dpiaRequired, none⟩,
   ⟨"art35-dpia-content", [art35NecessitySource, art35RisksSource], actor,
     "Notwendigkeit, Verhältnismäßigkeit und Risiken der Folgenabschätzung bewertet", d.dpiaContentAssessed, none⟩]

namespace Examples

def timelyBreach : Breach := { actor := "Verantwortlicher V", knownAt := 100, reportedAt := 172 }
def lateJustifiedBreach : Breach := { timelyBreach with reportedAt := 173, lateJustificationAttached := true }
def lateUnjustifiedBreach : Breach := { timelyBreach with reportedAt := 173 }
def noRiskBreach : Breach := { timelyBreach with riskLikely := .no, noRiskLikely := .yes }
def processorBreach : Breach := { timelyBreach with actor := "Auftragsverarbeiter AV", processorKnown := .yes }
def highRiskBreach : Breach := { timelyBreach with highRiskLikely := .yes }
def encryptedBreach : Breach := { timelyBreach with highRiskLikely := .yes, encryptedDataInaccessible := .yes }
def subsequentMeasuresBreach : Breach :=
  { timelyBreach with highRiskLikely := .yes, subsequentMeasuresRemoveHighRisk := .yes }
def disproportionateBreach : Breach :=
  { timelyBreach with highRiskLikely := .yes, disproportionateEffort := .yes }

def completeSecurity : SecurityFacts := { technicalOrganisationalMeasures := .yes }
def incompleteSecurity : SecurityFacts :=
  { completeSecurity with restoreCapable := .no, reviewProcedure := .no }

def lowRiskDpia : DpiaFacts := { likelyHighRisk := .no }
def healthDataDpia : DpiaFacts :=
  { triggerB := .yes, necessityAssessed := .yes, risksAssessed := .yes }
def monitoringDpia : DpiaFacts :=
  { triggerC := .yes, necessityAssessed := .yes, risksAssessed := .yes }
def profilingDpia : DpiaFacts :=
  { triggerA := .yes, necessityAssessed := .yes, risksAssessed := .yes }

theorem timely_and_late_notification :
    timelyBreach.authorityNotificationTimely.established ∧
    timelyBreach.lateNotificationJustified.established false ∧
    lateJustifiedBreach.authorityNotificationTimely.established false ∧
    lateJustifiedBreach.lateNotificationJustified.established ∧
    lateUnjustifiedBreach.lateNotificationJustified.established false ∧
    lateUnjustifiedBreach.authorityNotificationTimely.established false := by decide

theorem no_risk_no_timely_notification_duty :
    noRiskBreach.authorityNotificationTimely.established false ∧
    ({ timelyBreach with riskLikely := .no } : Breach).authorityNotificationTimely.established false := by decide

theorem processor_notification_due :
    processorBreach.processorNotificationDue.established ∧
    timelyBreach.processorNotificationDue.established false := by decide

theorem notification_content :
    timelyBreach.authorityNotificationContent.established ∧
    ({ timelyBreach with breachDescriptionProvided := .no } : Breach).authorityNotificationContent.established false ∧
    ({ timelyBreach with likelyConsequencesProvided := .no } : Breach).authorityNotificationContent.established false := by decide

theorem subject_notification_and_exceptions :
    highRiskBreach.subjectNotificationDue.established ∧
    encryptedBreach.subjectNotificationDue.established false ∧
    subsequentMeasuresBreach.subjectNotificationDue.established false ∧
    disproportionateBreach.subjectNotificationDue.established false ∧
    timelyBreach.subjectNotificationDue.established false := by decide

theorem security_measures_complete_and_incomplete :
    completeSecurity.securityMeasuresPresent.established ∧
    completeSecurity.byDesign.established ∧
    completeSecurity.byDefault.established ∧
    completeSecurity.instructedOnly.established ∧
    incompleteSecurity.securityMeasuresPresent.established false ∧
    ({ completeSecurity with pseudonymisedOrEncrypted := .no } : SecurityFacts).securityMeasuresPresent.established false ∧
    ({ completeSecurity with byDefaultMinimised := .no } : SecurityFacts).byDefault.established false ∧
    ({ completeSecurity with instructedPersonsOnly := .no } : SecurityFacts).instructedOnly.established false ∧
    ({ completeSecurity with technicalOrganisationalMeasures := .no } : SecurityFacts).byDesign.established false := by decide

theorem dpia_triggers_and_content :
    healthDataDpia.dpiaRequired.established ∧
    monitoringDpia.dpiaRequired.established ∧
    profilingDpia.dpiaRequired.established ∧
    lowRiskDpia.dpiaRequired.established false ∧
    healthDataDpia.dpiaContentAssessed.established ∧
    ({ healthDataDpia with necessityAssessed := .no } : DpiaFacts).dpiaContentAssessed.established false ∧
    ({ monitoringDpia with risksAssessed := .no } : DpiaFacts).dpiaContentAssessed.established false := by decide

private def demo (id description : String) (b : Breach) (s : SecurityFacts) (d : DpiaFacts) : PackageCase :=
  ⟨"security-breach-" ++ id, description, b.findings ++ s.findings b.actor ++ d.findings b.actor, none, [],
    ["Risiko-, TOM- und Triggerfeststellungen sind eingegebene Evidence; ihre tatsächliche Feststellung und die Angemessenheit der Maßnahmen sind nicht bewertet.",
     "Die 72-Stunden-Frist wird in abstrakten Tick-Einheiten ab Kenntnis gerechnet; Zeiträume und die einzelfallbezogene Unverzüglichkeit sind nicht operationalisiert."]⟩

def cases : List PackageCase := [
  demo "33-72h-timely" "Verletzung wird in Stunde 72 an die Aufsichtsbehörde gemeldet; ein Risiko ist wahrscheinlich." timelyBreach completeSecurity lowRiskDpia,
  demo "33-73h-justified" "Verletzung wird erst in Stunde 73 gemeldet, die Verzögerung ist begründet." lateJustifiedBreach completeSecurity lowRiskDpia,
  demo "33-73h-unjustified" "Verletzung wird erst in Stunde 73 ohne Begründung gemeldet." lateUnjustifiedBreach completeSecurity lowRiskDpia,
  demo "33-no-risk" "Die Verletzung führt voraussichtlich nicht zu einem Risiko; keine Meldung an die Aufsichtsbehörde." noRiskBreach completeSecurity lowRiskDpia,
  demo "33-processor-immediate" "Der Auftragsverarbeiter erkennt eine Verletzung und meldet sie unverzüglich dem Verantwortlichen." processorBreach completeSecurity lowRiskDpia,
  demo "34-encrypted-exception" "Hohes Risiko, aber die betroffenen Daten sind für Unbefugte unzugänglich verschlüsselt." encryptedBreach completeSecurity lowRiskDpia,
  demo "34-high-risk-due" "Die Verletzung hat voraussichtlich ein hohes Risiko; betroffene Personen sind unverzüglich zu benachrichtigen." highRiskBreach completeSecurity lowRiskDpia,
  demo "34-subsequent-measures" "Nachfolgende Maßnahmen haben das hohe Risiko beseitigt." subsequentMeasuresBreach completeSecurity lowRiskDpia,
  demo "34-disproportionate-effort" "Benachrichtigung wäre mit unverhältnismäßigem Aufwand verbunden." disproportionateBreach completeSecurity lowRiskDpia,
  demo "32-measures-complete" "Alle Sicherheitsebenen zu Pseudonymisierung, Vertraulichkeit, Wiederherstellung und Überprüfung sind vorhanden." timelyBreach completeSecurity lowRiskDpia,
  demo "32-measures-incomplete" "Wiederherstellungsfähigkeit und regelmäßige Überprüfung fehlen." timelyBreach incompleteSecurity lowRiskDpia,
  demo "35-health-data" "Umfangreiche Verarbeitung von Gesundheitsdaten erfordert eine Folgenabschätzung mit Bedarfs- und Risikobewertung." timelyBreach completeSecurity healthDataDpia,
  demo "35-public-monitoring" "Systematische umfangreiche Überwachung öffentlich zugänglicher Bereiche erfordert eine Folgenabschätzung." timelyBreach completeSecurity monitoringDpia,
  demo "35-automated-evaluation" "Systematische umfassende automatisierte Bewertung mit Rechtswirkung erfordert eine Folgenabschätzung." timelyBreach completeSecurity profilingDpia,
  demo "35-low-risk-no-dpia" "Kein voraussichtlich hohes Risiko und kein Trigger; keine Folgenabschätzung erforderlich." timelyBreach completeSecurity lowRiskDpia
]

end Examples

def package : Package := ⟨"security-breach-dpia", "Sicherheit der Verarbeitung, Meldung und Benachrichtigung bei Verletzungen sowie Datenschutz-Folgenabschätzung nach Art. 25 und Art. 32 bis 35 DSGVO", Examples.cases⟩

end GermanLegalLean.DSGVO.SecurityBreachAndDpia
