import GermanLegalLean.Statutes.BGB.TreatmentDocumentation
import GermanLegalLean.Statutes.BGB.TreatmentDisclosure

namespace GermanLegalLean.BGB.TreatmentEvidence

open TreatmentContracts
open TreatmentConsent (Intervention)
open TreatmentDocumentation (FileKey TreatmentFile Retention RecordLoss)
open KinshipAndParentage (Event)

abbrev riskSource := "bgb.630h.1.1.error-presumed-for-realized-fully-controllable-risk"
abbrev burdenSource := "bgb.630h.2.1.provider-proves-consent-and-disclosure"
abbrev hypotheticalSource := "bgb.630h.2.2.hypothetical-consent-on-inadequate-disclosure"
abbrev recordSource := "bgb.630h.3.1.undocumented-or-unpreserved-essential-measure-presumed-omitted"
abbrev proficiencySource := "bgb.630h.4.1.lack-of-proficiency-presumed-causal"
abbrev grossSource := "bgb.630h.5.1.gross-error-capable-of-causing-actual-injury"
abbrev findingSource := "bgb.630h.5.2.missing-required-finding-and-gross-hypothetical-inaction"

inductive InjuryKind where
  | life | body | health | financialOnly | other | unknown | disputed
  deriving Repr

def InjuryKind.covered (k : InjuryKind) (source : String) : Guard :=
  fact source "Betroffen ist Leben, Körper oder Gesundheit des Patienten"
    (match k with
     | .life | .body | .health => .yes
     | .financialOnly | .other => .no | .unknown => .unknown | .disputed => .disputed)

structure LiabilityCase where
  measure : Intervention
  proceeding : String
  undertaking : TreatmentEvent
  performer : String
  performanceAttributableToProvider : Evidence := .unknown
  concernsLiabilityForThisTreatment : Evidence := .unknown
  deriving Repr

def LiabilityCase.context (l : LiabilityCase) (c : TreatmentContract) (source : String) : Guard := .all [
  l.measure.inCase c source,
  .check "Das konkrete Beweisverfahren ist bezeichnet" !l.proceeding.isEmpty,
  .check "Bezeichneter Behandlungsvorgang und Patient sind dem Verfahren zugeordnet"
    (!l.undertaking.id.isEmpty && l.undertaking.ref == c.ref && l.undertaking.topic == l.measure.position.measure &&
      l.undertaking.recipient == c.ref.patient),
  fact source "Im konkreten Beweisverfahren geht es um die Haftung aus der beurteilten Behandlung"
    l.concernsLiabilityForThisTreatment]

def LiabilityCase.scope (l : LiabilityCase) (c : TreatmentContract) (source : String) : Guard := .all [
  l.context c source,
  l.undertaking.by c.ref source "Die medizinische Maßnahme ist tatsächlich ausgeführt worden"
    l.measure.position.measure l.performer c.ref.patient c.asOf,
  (match l.undertaking.event.time with
   | some t =>
     if t == l.measure.boundary then .top
     else fact source "Angaben zum Durchführungszeitpunkt derselben Maßnahme widersprechen einander" .disputed
   | none => gap source "Tatsächliche Maßnahme ist dem beurteilten Durchführungszeitpunkt zugeordnet"),
  fact source "Die Behandlung durch diese Person ist dem Behandelnden zuzurechnen" l.performanceAttributableToProvider]

structure Injury where
  position : MeasureRef
  id : String
  kind : InjuryKind
  affectedPatient : String
  event : Event
  deriving Repr

def Injury.established (i : Injury) (l : LiabilityCase) (c : TreatmentContract) (source : String) : Guard := .all [
  .check "Verletzung betrifft denselben Patienten und dieselbe geprüfte Behandlung"
    (i.position == l.measure.position && !i.id.isEmpty && i.affectedPatient == c.ref.patient),
  i.kind.covered source, i.event.byCutoff source "Konkrete Rechtsgutsverletzung ist eingetreten" c.asOf,
  (match i.event.time with
   | some atTime => .check "Verletzung ist bei oder nach der beurteilten Behandlung eingetreten" (l.measure.boundary ≤ atTime)
   | none => gap source "Verletzung ist der beurteilten Behandlung zeitlich zugeordnet")]

structure ControlledRisk where
  procedure : String
  injury : String
  risk : String
  generalTreatmentRisk : Evidence := .unknown
  fullyControllableByThisProvider : Evidence := .unknown
  actuallyRealized : Evidence := .unknown
  realizedRiskCausedThisInjury : Evidence := .unknown
  deriving Repr

def ControlledRisk.errorPresumed (r : ControlledRisk) (i : Injury) (l : LiabilityCase) (c : TreatmentContract) : Guard := .all [
  l.scope c riskSource, i.established l c riskSource,
  .check "Gefahrenbefund ist genau dieser Maßnahme und Verletzung zugeordnet"
    (!r.risk.isEmpty && r.procedure == l.undertaking.id && r.injury == i.id),
  fact riskSource "Die Gefahr ist ein allgemeines Behandlungsrisiko" r.generalTreatmentRisk,
  fact riskSource "Der Behandelnde konnte gerade dieses Risiko voll beherrschen" r.fullyControllableByThisProvider,
  fact riskSource "Gerade dieses Risiko hat sich tatsächlich verwirklicht" r.actuallyRealized,
  fact riskSource "Die Risikoverwirklichung verursachte gerade diese Rechtsgutsverletzung" r.realizedRiskCausedThisInjury]

structure ConsentProof where
  forProceeding : String
  consent : TreatmentConsent.Review
  disclosure : TreatmentDisclosure.Disclosure
  providerProofAcceptedForTheseFacts : Evidence := .unknown
  deriving Repr

def ConsentProof.burden (p : ConsentProof) (l : LiabilityCase) (c : TreatmentContract) : Guard := .all [
  l.scope c burdenSource,
  .check "Beweis der Einwilligung und Aufklärung betrifft dieses Verfahren und genau diese Maßnahme"
    (p.forProceeding == l.proceeding && p.consent.measure == l.measure && p.disclosure.decision.key.measure == l.measure)]

def ConsentProof.proved (p : ConsentProof) (l : LiabilityCase) (c : TreatmentContract) : Guard :=
  let fromEvidence : TreatmentConsent.Review := {p.consent with
    ordinaryConsent := p.consent.ordinaryConsent.map fun f =>
      {f with disclosure := p.disclosure.forConsent c}}
  .all [p.burden l c,
    p.disclosure.satisfies c,
    .any [fromEvidence.personalConsent c,fromEvidence.representativeConsent c],
    fromEvidence.requirements.satisfied l.measure,
    fromEvidence.directiveCompatible c,
    fact burdenSource "Der Behandelnde hat den Nachweis gerade dieser Einwilligung und Aufklärung im Verfahren geführt"
      p.providerProofAcceptedForTheseFacts]

structure HypotheticalConsent where
  proceeding : String
  measure : Intervention
  assertedByProvider : Evidence := .unknown
  actualAssentApartFromDisclosureEstablished : Evidence := .unknown
  plausibleSeriousDecisionConflict : Evidence := .unknown
  thisPatientWouldHaveConsentedWithProperDisclosure : Evidence := .unknown
  deriving Repr

def HypotheticalConsent.canInvoke (h : HypotheticalConsent) (p : ConsentProof) (l : LiabilityCase)
    (c : TreatmentContract) : Guard := .all [
  p.burden l c,
  .check "Einwand betrifft dieses Verfahren und diese tatsächlich durchgeführte Maßnahme"
    (h.proceeding == l.proceeding && h.measure == l.measure),
  .deny (p.disclosure.satisfies c),
  fact hypotheticalSource "Der Behandelnde beruft sich auf die hypothetische Einwilligung" h.assertedByProvider,
  fact hypotheticalSource "Eine tatsächliche Zustimmung ist unabhängig vom Aufklärungsdefizit festgestellt"
    h.actualAssentApartFromDisclosureEstablished,
  .deny (match p.consent.ordinaryConsent with
    | some consent => consent.recordedRefusal l.measure c
    | none => .bottom)]

def HypotheticalConsent.proved (h : HypotheticalConsent) (p : ConsentProof) (l : LiabilityCase)
    (c : TreatmentContract) : Guard := .all [
  h.canInvoke p l c,
  .deny (fact hypotheticalSource "Patient hat einen ernsthaften Entscheidungskonflikt plausibel dargelegt"
    h.plausibleSeriousDecisionConflict),
  fact hypotheticalSource "Nach dem Beweisergebnis hätte gerade dieser Patient bei vollständiger Aufklärung zugestimmt"
    h.thisPatientWouldHaveConsentedWithProperDisclosure]

inductive DocumentationProblem where
  | missingEntry (record : FileKey) (omissionViolatesSection630fOneOrTwo : Evidence)
  | missingRetention (file : TreatmentFile) (retention : Retention) (loss : RecordLoss)
  | other | unknown | disputed
  deriving Repr

structure DocumentationProof where
  forProceeding : String
  file : FileKey
  requiredMeasure : MeasureRef
  entry : String
  medicalMeasureWasIndicated : Evidence := .unknown
  measureIsClinicallyEssential : Evidence := .unknown
  recordExpectedToContainMeasureAndResult : Evidence := .unknown
  problem : DocumentationProblem
  deriving Repr

def DocumentationProof.measurePresumedOmitted (d : DocumentationProof) (l : LiabilityCase) (c : TreatmentContract) :
    Guard := .all [
  l.context c recordSource,d.file.inCase c recordSource,d.requiredMeasure.identified c recordSource,
  .check "Dokumentationsbeweis und erforderlicher Eintrag sind dem konkreten Verfahren zugeordnet"
    (d.forProceeding == l.proceeding && !d.entry.isEmpty),
  fact recordSource "Die bezeichnete Maßnahme war medizinisch geboten" d.medicalMeasureWasIndicated,
  fact recordSource "Die bezeichnete Maßnahme war wesentlich" d.measureIsClinicallyEssential,
  fact recordSource "Maßnahme und Ergebnis gehören zu der bezeichneten Behandlungsakte"
    d.recordExpectedToContainMeasureAndResult,
  match d.problem with
  | .missingEntry file omitted => .all [
    .check "Pflichtwidrig fehlende Aufzeichnung betrifft genau diese Behandlungsakte" (file == d.file),
    fact recordSource "Für diese Maßnahme und ihr Ergebnis ist eine pflichtwidrig fehlende Aufzeichnung nach § 630f Absatz 1 oder 2 festgestellt"
      omitted]
  | .missingRetention file retention lost =>
    .all [.check "Der Aufbewahrungsverstoß betrifft genau diese Behandlungsakte" (file.key == d.file),
      lost.breachesRetention retention file c]
  | .other => .bottom
  | .unknown => gap recordSource "Ein Dokumentations- oder Aufbewahrungsversäumnis ist zur konkreten Maßnahme geprüft"
  | .disputed => fact recordSource "Dokumentations- oder Aufbewahrungsversäumnis ist streitig" .disputed]

structure Proficiency where
  performedAct : String
  performer : String
  injury : String
  lackedNecessaryProficiency : Evidence := .unknown
  treatmentBroughtAboutTheInjury : Evidence := .unknown
  deriving Repr

def Proficiency.causationPresumed (p : Proficiency) (i : Injury) (l : LiabilityCase) (c : TreatmentContract) :
    Guard := .all [l.scope c proficiencySource,i.established l c proficiencySource,
  .check "Befähigungsbewertung betrifft die handelnde Person und dieselbe Maßnahme und Verletzung"
    (p.performedAct == l.undertaking.id && p.performer == l.performer && p.injury == i.id),
  fact proficiencySource "Durchführender war für diese Behandlung nicht hinreichend befähigt" p.lackedNecessaryProficiency,
  fact proficiencySource "Die konkrete Verletzung ist durch diese Behandlung eingetreten"
    p.treatmentBroughtAboutTheInjury]

structure GrossError where
  procedure : String
  injury : String
  errorId : String
  grossTreatmentErrorEstablished : Evidence := .unknown
  fundamentallyCapableOfCausingThisKindOfInjury : Evidence := .unknown
  deriving Repr

def GrossError.causationPresumed (g : GrossError) (i : Injury) (l : LiabilityCase) (c : TreatmentContract) : Guard :=
  .all [l.context c grossSource,i.established l c grossSource,
    .check "Grober Fehler, Behandlung und konkrete Verletzung sind zugeordnet"
      (!g.errorId.isEmpty && g.procedure == l.undertaking.id && g.injury == i.id),
    fact grossSource "Ein dem Behandelnden zuzurechnender grober Behandlungsfehler ist festgestellt" g.grossTreatmentErrorEstablished,
    fact grossSource "Der Fehler ist grundsätzlich geeignet, eine Verletzung der tatsächlich eingetretenen Art zu verursachen"
      g.fundamentallyCapableOfCausingThisKindOfInjury]

inductive OmittedFindingKind where
  | obtaining | securing
  deriving Repr

structure FindingOmission where
  procedure : String
  injury : String
  finding : String
  kind : OmittedFindingKind
  medicallyIndicated : Evidence := .unknown
  notTimelyDone : Evidence := .unknown
  reactiveResultSufficientlyProbable : Evidence := .unknown
  resultWouldCallForAdditionalAction : Evidence := .unknown
  omittingSuchActionWouldBeGrosslyWrong : Evidence := .unknown
  fundamentallyCapableOfCausingThisKindOfInjury : Evidence := .unknown
  deriving Repr

def FindingOmission.causationPresumed (f : FindingOmission) (i : Injury) (l : LiabilityCase) (c : TreatmentContract) :
    Guard := .all [l.context c findingSource,i.established l c findingSource,
  .check "Befund, Behandlung und konkrete Verletzung sind zugeordnet"
    (!f.finding.isEmpty && f.procedure == l.undertaking.id && f.injury == i.id),
  fact findingSource
    (match f.kind with
     | .obtaining => "Die Befunderhebung war medizinisch geboten"
     | .securing => "Die Befundsicherung war medizinisch geboten") f.medicallyIndicated,
  fact findingSource
    (match f.kind with
     | .obtaining => "Der Befund wurde nicht rechtzeitig erhoben"
     | .securing => "Der Befund wurde nicht rechtzeitig gesichert") f.notTimelyDone,
  fact findingSource "Ein reaktionspflichtiges Ergebnis wäre hinreichend wahrscheinlich gewesen"
    f.reactiveResultSufficientlyProbable,
  fact findingSource "Das zu erwartende Ergebnis hätte Anlass zu weiteren Maßnahmen gegeben"
    f.resultWouldCallForAdditionalAction,
  fact findingSource "Das Unterlassen gerade dieser weiteren Maßnahmen wäre grob fehlerhaft gewesen"
    f.omittingSuchActionWouldBeGrosslyWrong,
  fact findingSource "Der in dieser Weise beurteilte Fehler ist zur Verursachung dieser Art der Verletzung grundsätzlich geeignet"
    f.fundamentallyCapableOfCausingThisKindOfInjury]

inductive PresumptionEffect where
  | treatmentError (risk : String)
  | essentialMeasureOmitted (file : FileKey) (entry : String)
  | inadequateProficiencyCausal (performer injury : String)
  | grossTreatmentErrorCausal (error injury : String)
  | findingOmissionCausal (finding injury : String)
  deriving BEq, Repr

structure ContraryProof where
  proceeding : String
  intervention : Intervention
  effect : PresumptionEffect
  judiciallyEstablishedContraryProof : Evidence := .unknown
  deriving Repr

def ContraryProof.rebutted (p : ContraryProof) (l : LiabilityCase) (target : PresumptionEffect) (source : String) :
    Guard :=
  if p.proceeding != l.proceeding || p.intervention != l.measure || p.effect != target then
    gap source "Gegenbeweis betrifft genau dieselbe Vermutung im selben Verfahren"
  else fact source "Der nach § 292 ZPO erhebliche Gegenbeweis ist für diese Vermutung geführt"
    p.judiciallyEstablishedContraryProof

namespace Examples

open TreatmentContracts.Examples (ref contract measure)
open TreatmentConsent.Examples (intervention review)

def t : LiabilityCase := ⟨intervention,"Verfahren F72",
  ⟨ref,"M-33",measure.measure,"Dr. Landa",ref.patient,.known 19⟩,"Dr. Landa",.yes,.yes⟩
def injury : Injury := ⟨measure,"Verletzung Z-91",.health,ref.patient,.known 21⟩
def risk : ControlledRisk := ⟨t.undertaking.id,injury.id,"Geräterisiko R3",.yes,.yes,.yes,.yes⟩
def c : ConsentProof := ⟨t.proceeding,review,TreatmentDisclosure.Examples.full,.yes⟩
def inadequate : ConsentProof := {c with disclosure := TreatmentDisclosure.Examples.insufficientRisks}
def revoked : ConsentProof := {inadequate with consent := TreatmentConsent.Examples.revocationCase}
def hypothetical : HypotheticalConsent := ⟨t.proceeding,intervention,.yes,.yes,.no,.yes⟩
def file : FileKey := ⟨ref,"Akte B-61"⟩
def undocumented : DocumentationProof :=
  ⟨t.proceeding,file,⟨ref,"gebotene Kontrolluntersuchung"⟩,"Eintrag B-13",.yes,.yes,.yes,.missingEntry file .yes⟩
def historicalCase : LiabilityCase :=
  let treatmentAt := TreatmentDocumentation.Examples.tick (TreatmentDocumentation.Examples.date 2029 5 10)
  {t with
   measure.boundary := treatmentAt
   undertaking.event := .known treatmentAt}
def prematurelyLost : DocumentationProof :=
  let actualFile := TreatmentDocumentation.Examples.file
  {undocumented with
   file := actualFile.key
   problem := .missingRetention actualFile TreatmentDocumentation.Examples.retention TreatmentDocumentation.Examples.earlyLoss}
def retentionExpired : DocumentationProof :=
  let actualFile := TreatmentDocumentation.Examples.file
  {prematurelyLost with
    problem := .missingRetention actualFile TreatmentDocumentation.Examples.otherRetention TreatmentDocumentation.Examples.earlyLoss}
def novice : Proficiency := ⟨t.undertaking.id,t.performer,injury.id,.yes,.yes⟩
def gross : GrossError := ⟨t.undertaking.id,injury.id,"Fehler Q7",.yes,.yes⟩
def missingFinding : FindingOmission :=
  ⟨t.undertaking.id,injury.id,"Prüfbefund K1",.obtaining,.yes,.yes,.yes,.yes,.yes,.yes⟩
def onlyOmission : LiabilityCase := {t with undertaking.event := {occurred := .no}}
def contrary : ContraryProof :=
  ⟨t.proceeding,intervention,.grossTreatmentErrorCausal gross.errorId injury.id,.yes⟩

theorem only_a_realized_and_fully_controllable_risk_causing_the_injury_triggers_error_presumption :
    (risk.errorPresumed injury t contract).established = true ∧
      (({risk with fullyControllableByThisProvider := .no}).errorPresumed injury t contract).established false = true ∧
      (({risk with realizedRiskCausedThisInjury := .no}).errorPresumed injury t contract).established false = true ∧
      (({risk with fullyControllableByThisProvider := .unknown}).errorPresumed injury t contract).established = false ∧
      (({risk with injury := "Andere Primärverletzung"}).errorPresumed injury t contract).established false = true := by decide

theorem positive_proof_of_concrete_consent_and_disclosure_and_individual_hypothetical_choice :
    (c.burden t contract).established = true ∧ (c.proved t contract).established = true ∧
      (({c with providerProofAcceptedForTheseFacts := .unknown}).proved t contract).established = false ∧
      (inadequate.proved t contract).established false = true ∧
      (hypothetical.proved inadequate t contract).established = true ∧
      (({hypothetical with plausibleSeriousDecisionConflict := .yes}).proved inadequate t contract).established false = true ∧
      (({hypothetical with actualAssentApartFromDisclosureEstablished := .no}).canInvoke inadequate
        t contract).established false = true ∧
      (hypothetical.canInvoke revoked t contract).established false = true ∧
      (hypothetical.proved revoked t contract).established false = true := by decide

theorem documentation_failure_is_tied_to_the_specific_indicated_essential_measure :
    (undocumented.measurePresumedOmitted t contract).established = true ∧
      (({undocumented with measureIsClinicallyEssential := .no}).measurePresumedOmitted t contract).established false = true ∧
      (({undocumented with problem := .missingEntry file .unknown}).measurePresumedOmitted t contract).established = false ∧
      (({undocumented with problem := .missingEntry {file with id := "Fremde Akte"} .yes}).measurePresumedOmitted
        t contract).established false = true ∧
      (prematurelyLost.measurePresumedOmitted historicalCase TreatmentDocumentation.Examples.contract).established = true ∧
      (retentionExpired.measurePresumedOmitted historicalCase TreatmentDocumentation.Examples.contract).established false = true := by decide

theorem lack_of_proficiency_and_gross_error_attach_to_distinct_causal_findings :
    (novice.causationPresumed injury t contract).established = true ∧
      (({novice with performer := "Nicht Durchführender"}).causationPresumed injury t contract).established false = true ∧
      (gross.causationPresumed injury t contract).established = true ∧
      (({gross with fundamentallyCapableOfCausingThisKindOfInjury := .no}).causationPresumed
        injury t contract).established false = true ∧
      (contrary.rebutted t (.grossTreatmentErrorCausal gross.errorId injury.id) grossSource).established = true ∧
      (contrary.rebutted t (.treatmentError risk.risk) riskSource).established = false := by decide

theorem missed_collection_or_preservation_uses_the_entire_hypothetical_chain :
    (missingFinding.causationPresumed injury t contract).established = true ∧
      (({missingFinding with kind := .securing}).causationPresumed injury t contract).established = true ∧
      (({missingFinding with reactiveResultSufficientlyProbable := .no}).causationPresumed injury t contract).established false = true ∧
      (({missingFinding with omittingSuchActionWouldBeGrosslyWrong := .no}).causationPresumed
        injury t contract).established false = true ∧
      (({missingFinding with notTimelyDone := .unknown}).causationPresumed injury t contract).established = false := by decide

theorem omitted_first_measure_supports_evidence_presumptions_without_actual_treatment :
    let required := {undocumented with requiredMeasure := intervention.position}
    (required.measurePresumedOmitted onlyOmission contract).established = true ∧
      (missingFinding.causationPresumed injury onlyOmission contract).established = true ∧
      (gross.causationPresumed injury onlyOmission contract).established = true ∧
      (({required with forProceeding := "Fremdes Verfahren"}).measurePresumedOmitted onlyOmission contract).established false = true ∧
      (novice.causationPresumed injury onlyOmission contract).established false = true ∧
      (c.burden onlyOmission contract).established false = true := by decide

private def presumptionCase (id title source outcome : String) (guard : Guard) : PackageCase :=
  caseFor id title contract [finding ref id [source] outcome guard]

private def consentCase (id title : String) (p : ConsentProof) (h : HypotheticalConsent) : PackageCase :=
  caseFor id title contract [
    finding ref "consent-and-disclosure-burden" [burdenSource] "Beweislast für Einwilligung und Aufklärung liegt beim Behandelnden"
      (p.burden t contract),
    finding ref "consent-and-disclosure-proved" [burdenSource] "Konkrete Einwilligung und Aufklärung vom Behandelnden bewiesen"
      (p.proved t contract),
    finding ref "hypothetical-consent-invoked" [hypotheticalSource] "Behandelnder kann die hypothetische Einwilligung einwenden"
      (h.canInvoke p t contract),
    finding ref "hypothetical-consent-proved" [hypotheticalSource] "Hypothetische Einwilligung des konkreten Patienten nachgewiesen"
      (h.proved p t contract)]

def cases : List PackageCase := [
  presumptionCase "TH-BEHERRSCHBARES-RISIKO" "Voll beherrschbares Risiko verwirklicht sich und verursacht die Verletzung"
    riskSource "Ein Behandlungsfehler wird vermutet" (risk.errorPresumed injury t contract),
  presumptionCase "TH-RISIKO-NICHT-BEHERRSCHBAR" "Vollständige Beherrschbarkeit ist widerlegt"
    riskSource "Ein Behandlungsfehler wird vermutet" (({risk with fullyControllableByThisProvider := .no}).errorPresumed injury t contract),
  consentCase "TH-EINWILLIGUNG-BEWIESEN" "Behandelnder beweist die rechtzeitige Einwilligung und Aufklärung" c hypothetical,
  consentCase "TH-HYPOTHETISCHE-EINWILLIGUNG" "Konkreter Patient hätte trotz Aufklärungsdefizit ordnungsgemäß aufgeklärt zugestimmt"
    inadequate hypothetical,
  consentCase "TH-ENTSCHEIDUNGSKONFLIKT" "Patient legt plausibel einen ernsthaften Entscheidungskonflikt dar"
    inadequate {hypothetical with plausibleSeriousDecisionConflict := .yes},
  consentCase "TH-EINWILLIGUNG-WIDERRUFEN" "Patient widerrief seine Zustimmung zur konkreten Maßnahme vor deren Durchführung"
    revoked hypothetical,
  presumptionCase "TH-DOKUMENTATION-FEHLT" "Eine medizinisch gebotene wesentliche Maßnahme fehlt pflichtwidrig in der Akte"
    recordSource "Unterbleiben genau dieser Maßnahme wird vermutet" (undocumented.measurePresumedOmitted t contract),
  presumptionCase "TH-DOKUMENTATION-OFFEN" "Fehlen pflichtgemäßer Aufzeichnung ist ungeklärt"
    recordSource "Unterbleiben genau dieser Maßnahme wird vermutet"
    (({undocumented with problem := .missingEntry file .unknown}).measurePresumedOmitted t contract),
  caseFor "TH-AKTE-VOR-FRISTABLAUF-VERLOREN" "Dieselbe Akte geht während der maßgeblichen Aufbewahrungspflicht verloren"
    TreatmentDocumentation.Examples.contract [
      finding ref "documentation-premature-loss" [recordSource] "Unterbleiben der konkret medizinisch gebotenen Maßnahme wird vermutet"
        (prematurelyLost.measurePresumedOmitted historicalCase TreatmentDocumentation.Examples.contract)],
  presumptionCase "TH-MANGELNDE-BEFAEHIGUNG" "Durchführende Person war für die konkrete Behandlung nicht hinreichend befähigt"
    proficiencySource "Ursächlichkeit des Befähigungsmangels für die Verletzung wird vermutet"
    (novice.causationPresumed injury t contract),
  caseFor "TH-GROBER-FEHLER" "Grober Fehler mit genereller Eignung und gesondert geprüftem Gegenbeweis" contract [
    finding ref "gross-error-causation-presumed" [grossSource] "Ursächlichkeit des groben Behandlungsfehlers wird vermutet"
      (gross.causationPresumed injury t contract),
    finding ref "gross-error-causation-rebutted" [grossSource] "Gegenbeweis gerade zu dieser Vermutung ist geführt"
      (contrary.rebutted t (.grossTreatmentErrorCausal gross.errorId injury.id) grossSource)],
  presumptionCase "TH-BEFUND-FEHLT" "Nicht erhobener Befund hätte mit hinreichender Wahrscheinlichkeit weiteren Handlungsbedarf ergeben"
    findingSource "Ursächlichkeit im geprüften Befunderhebungsfall wird vermutet"
    (missingFinding.causationPresumed injury t contract),
  caseFor "TH-ERSTE-MASSNAHME-UNTERBLIEBEN" "Die medizinisch gebotene erste Maßnahme und Befunderhebung unterblieben vollständig" contract [
    finding ref "first-measure-presumed-omitted" [recordSource] "Unterbleiben der gebotenen wesentlichen Maßnahme wird vermutet"
      (({undocumented with requiredMeasure := intervention.position}).measurePresumedOmitted onlyOmission contract),
    finding ref "finding-omission-presumed-causal" [findingSource] "Ursächlichkeit des unterlassenen ersten Befunds wird vermutet"
      (missingFinding.causationPresumed injury onlyOmission contract),
    finding ref "gross-omission-presumed-causal" [grossSource] "Ursächlichkeit des grob fehlerhaften Unterlassens wird vermutet"
      (gross.causationPresumed injury onlyOmission contract)],
  presumptionCase "TH-BEFUND-KEIN-GROBER-FOLGEFEHLER" "Unterlassen der weiteren Maßnahmen wäre nicht grob fehlerhaft gewesen"
    findingSource "Ursächlichkeit im geprüften Befundsicherungsfall wird vermutet"
    (({missingFinding with kind := .securing, omittingSuchActionWouldBeGrosslyWrong := .no}).causationPresumed injury t contract)]

end Examples

def package : Package := ⟨"treatment-evidence","Beweislast und Vermutungen bei Behandlungsfehlern nach § 630h BGB",Examples.cases⟩

end GermanLegalLean.BGB.TreatmentEvidence
