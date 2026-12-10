import GermanLegalLean.Statutes.BGB.TreatmentConsent
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.TreatmentDisclosure

open TreatmentContracts
open TreatmentConsent (CapacityReview DisclosureReview Intervention Review)

abbrev materialSource := "bgb.630e.1.1.material-circumstances"
abbrev topicsSource := "bgb.630e.1.2.types-of-material-circumstances"
abbrev alternativesSource := "bgb.630e.1.3.alternatives-with-materially-different-implications"
abbrev oralSource := "bgb.630e.2.1.1.oral-disclosure-by-qualified-person-with-optional-text"
abbrev timelySource := "bgb.630e.2.1.2.time-for-deliberate-choice"
abbrev understandableSource := "bgb.630e.2.1.3.understandable-to-recipient"
abbrev copiesSource := "bgb.630e.2.2.copies-of-signed-documents"
abbrev exceptionSource := "bgb.630e.3.1.exceptional-dispensation-of-disclosure"
abbrev representativeSource := "bgb.630e.4.1.disclosure-to-authorized-decision-maker"
abbrev supportedPatientSource := "bgb.630e.5.1.explanation-to-patient-with-limited-capacity"
abbrev supportedExceptionSource := "bgb.630e.5.2.corresponding-disclosure-exception"

inductive RecipientKind where
  | patient | authorizedRepresentative
  deriving BEq, Repr

structure DecisionKey where
  measure : Intervention
  declaration : String
  atTime : Tick
  receiver : String
  role : RecipientKind
  deriving BEq, Repr

def DecisionKey.inCase (k : DecisionKey) (c : TreatmentContract) (source : String) : Guard := .all [
  k.measure.inCase c source,
  .check "Die konkrete Einwilligungsfrage und ihr Adressat sind bezeichnet"
    (!k.declaration.isEmpty && !k.receiver.isEmpty),
  before source "Die beurteilte Entscheidung liegt vor der medizinischen Maßnahme"
    (some k.atTime) (some k.measure.boundary)]

structure Decision where
  key : DecisionKey
  capacityAtChoice : CapacityReview
  representativeReview : Option Review := none
  deriving Repr

def Decision.representationRequired (d : Decision) (c : TreatmentContract) (src : String) : Guard :=
  match d.representativeReview with
  | some r =>
    if r.measure == d.key.measure then r.representativeConsentOwed c
    else gap src "Die Ersatzentscheidung ist für genau diese Maßnahme und Lebenssituation geprüft"
  | none => gap src "Das Erfordernis einer Vertreterentscheidung nach § 630d Absatz 1 Satz 2 ist geprüft"

def Decision.properRecipient (d : Decision) (c : TreatmentContract) : Guard :=
  match d.key.role with
  | .patient => .all [d.key.inCase c materialSource,
    .check "Die Aufklärung ist an den Patienten selbst gerichtet" (d.key.receiver == c.ref.patient),
    d.capacityAtChoice.capable d.key.measure d.key.atTime materialSource]
  | .authorizedRepresentative => .all [
    d.key.inCase c representativeSource, d.representationRequired c representativeSource,
    .deny (d.capacityAtChoice.capable d.key.measure d.key.atTime representativeSource),
    match d.representativeReview with
    | some r => r.representative.authorized d.key.measure d.key.receiver d.key.atTime
    | none => gap representativeSource "Für diese Maßnahme und Entscheidung ist ein Berechtigter bestimmt"]

inductive Topic where
  | nature | extent | procedure | consequences | risks | necessity | urgency | suitability | prospects
  deriving BEq, Repr

def Topic.label : Topic → String
  | .nature => "Art der Maßnahme"
  | .extent => "Umfang der Maßnahme"
  | .procedure => "Durchführung"
  | .consequences => "zu erwartende Folgen"
  | .risks => "Risiken"
  | .necessity => "Notwendigkeit"
  | .urgency => "Dringlichkeit"
  | .suitability => "Eignung im Hinblick auf Diagnose oder Therapie"
  | .prospects => "Erfolgsaussichten im Hinblick auf Diagnose oder Therapie"

def Topic.all : List Topic :=
  [.nature,.extent,.procedure,.consequences,.risks,.necessity,.urgency,.suitability,.prospects]

inductive Part where
  | whole | circumstance (topic : Topic) | alternatives | patientExplanation
  deriving BEq, Repr

def Part.label : Part → String
  | .whole => "Aufklärung über die Entscheidung"
  | .circumstance topic => topic.label
  | .alternatives => "Aufklärung über Behandlungsalternativen"
  | .patientExplanation => "dem Patienten verständliche Erläuterung bei Vertreterentscheidung"

inductive Exception where
  | urgent (unpostponable : Evidence) (dispensesWithPreciselyThisPart : Evidence)
  | expressWaiver (act : TreatmentEvent) (coversThisPart : Evidence) (legallyEffective : Evidence)
  | other (circumstance : String) (dispensesWithPreciselyThisPart : Evidence)
  deriving Repr

structure ExceptionFinding where
  decision : DecisionKey
  part : Part
  ground : Exception
  deriving Repr

def ExceptionFinding.applies (f : ExceptionFinding) (key : DecisionKey) (part : Part)
    (c : TreatmentContract) : Guard :=
  let source := if part == .patientExplanation then supportedExceptionSource else exceptionSource
  .all [.check "Die Ausnahme gilt für den konkret benannten Aufklärungsteil und Entscheidungsvorgang"
      (f.decision == key && f.part == part),
    match f.ground with
    | .urgent urgent dispenses => .all [
      fact source "Die medizinische Maßnahme ist unaufschiebbar" urgent,
      fact source "Gerade diese Aufklärung ist aufgrund der Dringlichkeit entbehrlich" dispenses]
    | .expressWaiver act covers effective => .all [
      act.by c.ref source "Ausdrücklicher Aufklärungsverzicht ist zum Entscheidungsanlass dokumentiert"
        (key.declaration ++ " · " ++ part.label)
        (if part == .patientExplanation then c.ref.patient else key.receiver) c.ref.provider key.atTime,
      fact source "Der ausdrückliche Verzicht erfasst den geprüften Aufklärungsteil" covers,
      fact source "Der konkret zugeordnete Aufklärungsverzicht ist rechtlich wirksam" effective]
    | .other circumstance dispenses => .all [
      .check "Der besondere Umstand ist bezeichnet" !circumstance.isEmpty,
      fact source "Besondere Umstände machen gerade diesen Aufklärungsteil ausnahmsweise entbehrlich" dispenses]]

structure ExceptionReview where
  decision : DecisionKey
  findings : List ExceptionFinding := []
  assessedParts : List Part := []
  deriving Repr

def ExceptionReview.dispenses (f : ExceptionReview) (key : DecisionKey) (part : Part)
    (c : TreatmentContract) : Guard :=
  let source := if part == .patientExplanation then supportedExceptionSource else exceptionSource
  if f.decision != key then gap source "Ausnahmebeurteilung ist derselben Maßnahme und Entscheidung zugeordnet"
  else .any ((f.findings.filter (·.part == part)).map (·.applies key part c) ++
    [if f.assessedParts.contains part then .bottom
     else gap source s!"Weitere Ausnahmegründe sind für diesen Teil vollständig geprüft: {part.label}"])

structure ContentFinding where
  topic : Topic
  materialForThisDecision : Evidence := .unknown
  explainedForThisDecision : Evidence := .unknown
  deriving Repr

structure Content where
  individual : List ContentFinding := []
  allRemainingMaterialCircumstancesExplained : Evidence := .unknown
  deriving Repr

def Content.covered (e : Content) (topic : Topic) : Guard :=
  match e.individual.filter (·.topic == topic) with
  | [f] => .any [
    .deny (fact topicsSource s!"Dieser Umstand ist für die Einwilligung wesentlich: {topic.label}" f.materialForThisDecision),
    fact topicsSource s!"Der Umstand wurde im maßgeblichen Umfang erläutert: {topic.label}" f.explainedForThisDecision]
  | [] => gap topicsSource s!"Wesentlichkeit und Erläuterung sind festgestellt: {topic.label}"
  | _ => fact topicsSource s!"Mehrere Befunde zum selben Umstand sind zugeordnet: {topic.label}" .disputed

inductive Alternatives where
  | compared (methods : List String) (equallyIndicatedAndUsual : Evidence)
      (materiallyDifferentBurdensRisksOrProspects : Evidence) (discussed : Evidence)
  | noneQualify (established : Evidence)
  | unknown | disputed
  deriving Repr

def Alternatives.required : Alternatives → Guard
  | .compared methods equally different _ =>
    if 2 ≤ methods.eraseDups.length && methods.all (!·.isEmpty) && equally == .yes && different == .yes then
      .all [.check "Mindestens zwei unterschiedliche Behandlungsalternativen sind bezeichnet" true,
        fact alternativesSource "Die Methoden sind medizinisch gleichermaßen indiziert und üblich" equally,
        fact alternativesSource "Belastungen, Risiken oder Heilungschancen unterscheiden sich wesentlich" different]
    else if equally == .disputed || different == .disputed then
      fact alternativesSource "Vergleich der in Betracht kommenden Behandlungsalternativen ist streitig" .disputed
    else gap alternativesSource "Ein unvollständiger oder nicht einschlägiger Vergleich entscheidet nicht über weitere Alternativen"
  | .noneQualify .yes => .bottom
  | .disputed => fact alternativesSource "Aufklärungspflichtige Behandlungsalternativen sind streitig" .disputed
  | _ => gap alternativesSource "Aufklärungspflichtige Behandlungsalternativen sind abschließend geprüft"

def Alternatives.addressed (a : Alternatives) : Guard :=
  let required := a.required
  .any [.deny required,
    match a with
    | .compared _ _ _ discussed =>
      .all [required,fact alternativesSource "Die bezeichneten Behandlungsalternativen wurden erläutert" discussed]
    | _ => gap alternativesSource "Die Erläuterung der einschlägigen Alternativen ist festgestellt"]

inductive Medium where
  | inPerson | remoteOral (qualifiedForThisCase : Evidence) | documentsOnly | unknown | disputed
  deriving Repr

inductive Speaker where
  | treatingParty | trainedPerson (preparedForThisMeasure : Evidence) | unknown | disputed
  deriving Repr

structure Dialogue where
  act : TreatmentEvent
  medium : Medium
  speaker : Speaker
  sufficientTimeForDeliberation : Evidence := .unknown
  understandableToThisRecipient : Evidence := .unknown
  deriving Repr

def Dialogue.speakerQualified (d : Dialogue) (c : TreatmentContract) : Guard := .all [
  .check "Die aufklärende Person ist von der aufzuklärenden Person verschieden"
    (!d.act.actor.isEmpty && !d.act.recipient.isEmpty && d.act.actor != d.act.recipient),
  match d.speaker with
  | .treatingParty =>
    .check "Die mündliche Aufklärung stammt vom Behandelnden" (d.act.actor == c.ref.provider)
  | .trainedPerson trained =>
    fact oralSource "Die aufklärende Person verfügt über die zur Durchführung dieser Maßnahme notwendige Ausbildung" trained
  | .unknown => gap oralSource "Behandelnder oder entsprechend ausgebildete aufklärende Person ist ermittelt"
  | .disputed => fact oralSource "Befugnis und Ausbildung der aufklärenden Person sind streitig" .disputed]

def Dialogue.isOral (d : Dialogue) : Guard :=
  match d.medium with
  | .inPerson => fact oralSource "Die Aufklärung erfolgte im mündlichen Gespräch" .yes
  | .remoteOral qualified =>
    fact oralSource "Das mündliche Gespräch aus der Ferne ist nach den konkreten Umständen angemessen" qualified
  | .documentsOnly => fact oralSource "Die Aufklärung erfolgte ausschließlich durch Unterlagen" .no
  | .unknown => gap oralSource "Mündlichkeit des Aufklärungsvorgangs ist festgestellt"
  | .disputed => fact oralSource "Mündlichkeit des Aufklärungsvorgangs ist streitig" .disputed

def Dialogue.attested (d : Dialogue) (key : DecisionKey) (c : TreatmentContract) : Guard :=
  d.act.by c.ref oralSource "Aufklärung der konkret einwilligenden Person ist dokumentiert"
    key.measure.position.measure d.act.actor key.receiver key.atTime

def Dialogue.timely (d : Dialogue) (key : DecisionKey) : Guard := .all [
  before timelySource "Aufklärung liegt vor der geprüften Einwilligungsentscheidung"
    d.act.event.time (some key.atTime),
  fact timelySource "Der konkret einwilligenden Person blieb Zeit für eine wohlüberlegte Entscheidung"
    d.sufficientTimeForDeliberation]

structure Supplement where
  decision : DecisionKey
  act : TreatmentEvent
  text : TextDocument
  dialogueReferredToDocument : Evidence := .unknown
  deriving Repr

def Supplement.provided (s : Supplement) (d : Dialogue) (key : DecisionKey) (c : TreatmentContract) : Guard := .all [
  .check "Unterlage ist genau dieser Eingriffsaufklärung und Empfängerperson zugeordnet" (s.decision == key),
  d.attested key c, d.isOral, d.speakerQualified c,
  s.act.by c.ref oralSource "Ergänzende Unterlage ist dem Aufklärungsempfänger zugegangen"
    key.measure.position.measure s.act.actor key.receiver key.atTime,
  s.text.formOf s.act c oralSource,
  fact oralSource "Im mündlichen Gespräch wurde ergänzend auf genau diese Unterlage Bezug genommen"
    s.dialogueReferredToDocument]

structure Disclosure where
  decision : Decision
  dialogue : Dialogue
  content : Content
  alternatives : Alternatives
  exceptions : ExceptionReview
  deriving Repr

def Disclosure.owed (d : Disclosure) (c : TreatmentContract) : Guard := .all [
  d.decision.properRecipient c, .deny (d.exceptions.dispenses d.decision.key .whole c)]

def Disclosure.contentComplete (d : Disclosure) (c : TreatmentContract) : Guard := .all [
  .all (Topic.all.map fun topic => .any [d.content.covered topic,
    d.exceptions.dispenses d.decision.key (.circumstance topic) c]),
  fact materialSource "Auch alle weiteren wesentlichen Umstände der Einwilligung sind erläutert"
    d.content.allRemainingMaterialCircumstancesExplained,
  .any [d.alternatives.addressed, d.exceptions.dispenses d.decision.key .alternatives c]]

def Disclosure.performed (d : Disclosure) (c : TreatmentContract) : Guard := .all [
  d.decision.properRecipient c, d.dialogue.attested d.decision.key c,
  d.dialogue.isOral, d.dialogue.speakerQualified c, d.dialogue.timely d.decision.key,
  fact understandableSource "Aufklärung war für die einwilligende Person verständlich"
    d.dialogue.understandableToThisRecipient,
  d.contentComplete c]

def Disclosure.satisfies (d : Disclosure) (c : TreatmentContract) : Guard := .all [
  d.decision.properRecipient c, .any [d.performed c,d.exceptions.dispenses d.decision.key .whole c]]

private def evidenceOf (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if (g.gaps).any (·.evidence == .disputed) then .disputed else .unknown

def Disclosure.forConsent (d : Disclosure) (c : TreatmentContract) : DisclosureReview :=
  let k := d.decision.key
  let relieved := Guard.all [d.decision.properRecipient c,d.exceptions.dispenses k .whole c]
  let basis := if relieved.established then
    TreatmentConsent.DisclosureBasis.excused "Geprüfte Ausnahme nach § 630e Absatz 3" .yes
  else .explained d.dialogue.act (evidenceOf (d.dialogue.speakerQualified c)) (evidenceOf (d.satisfies c))
  ⟨k.measure,k.declaration,k.receiver,k.atTime,basis⟩

structure SignedCopy where
  decision : DecisionKey
  document : String
  signature : TreatmentEvent
  signedInConnectionWithConsentOrDisclosure : Evidence := .unknown
  release : TreatmentEvent
  copyOfThisSignedDocument : Evidence := .unknown
  deriving Repr

def SignedCopy.owed (s : SignedCopy) (d : Decision) (c : TreatmentContract) : Guard := .all [
  d.key.inCase c copiesSource,
  (match d.key.role with
   | .patient => .check "Die Abschrift betrifft den als Unterzeichner bezeichneten Patienten" (d.key.receiver == c.ref.patient)
   | .authorizedRepresentative => d.properRecipient c),
  .check "Abschrift und Unterschrift betreffen denselben bezeichneten Einwilligungsvorgang"
    (s.decision == d.key && !s.document.isEmpty),
  s.signature.by c.ref copiesSource "Empfänger hat die konkrete Unterlage unterschrieben"
    s.document d.key.receiver c.ref.provider c.asOf,
  fact copiesSource "Die Unterschrift erfolgte im Zusammenhang mit Aufklärung oder Einwilligung"
    s.signedInConnectionWithConsentOrDisclosure]

def SignedCopy.provided (s : SignedCopy) (d : Decision) (c : TreatmentContract) : Guard := .all [
  s.owed d c,
  s.release.by c.ref copiesSource "Abschrift der unterschriebenen Unterlage wurde ausgehändigt"
    s.document c.ref.provider d.key.receiver c.asOf,
  (match s.signature.event.time,s.release.event.time with
   | some signed,some delivered => .check "Aushändigung erfolgte bei oder nach Unterzeichnung" (signed ≤ delivered)
   | _,_ => gap copiesSource "Unterzeichnung und Aushändigung sind zeitlich festgestellt"),
  fact copiesSource "Die ausgehändigte Unterlage gibt die konkret unterzeichnete Unterlage wieder" s.copyOfThisSignedDocument]

structure PatientExplanation where
  decision : Decision
  abilityToReceiveInViewOfDevelopmentAndComprehension : Evidence := .unknown
  consistentWithPatientWelfare : Evidence := .unknown
  act : TreatmentEvent
  attributableToProvider : Evidence := .unknown
  materialCircumstancesAtLevelOfUnderstanding : Evidence := .unknown
  exceptions : ExceptionReview
  deriving Repr

def PatientExplanation.scope (p : PatientExplanation) (c : TreatmentContract) : Guard := .all [
  p.decision.key.inCase c supportedPatientSource,
  .check "Der konkrete Anlass betrifft eine Vertreterentscheidung"
    (p.decision.key.role == .authorizedRepresentative),
  p.decision.representationRequired c supportedPatientSource,
  .deny (p.decision.capacityAtChoice.capable p.decision.key.measure p.decision.key.atTime supportedPatientSource),
  fact supportedPatientSource "Der Patient kann die Erläuterung nach Entwicklungsstand und Verständnis aufnehmen"
    p.abilityToReceiveInViewOfDevelopmentAndComprehension,
  fact supportedPatientSource "Die Erläuterung widerspricht dem Wohl des Patienten nicht" p.consistentWithPatientWelfare]

def PatientExplanation.excused (p : PatientExplanation) (c : TreatmentContract) : Guard := .all [
  p.scope c,p.exceptions.dispenses p.decision.key .patientExplanation c]

def PatientExplanation.owed (p : PatientExplanation) (c : TreatmentContract) : Guard := .all [
  p.scope c,.deny (p.excused c)]

def PatientExplanation.provided (p : PatientExplanation) (c : TreatmentContract) : Guard := .all [
  p.scope c,
  p.act.by c.ref supportedPatientSource "Die wesentlichen Umstände wurden dem Patienten persönlich erläutert"
    p.decision.key.measure.position.measure p.act.actor c.ref.patient c.asOf,
  before supportedPatientSource "Erläuterung erfolgte vor der Maßnahme"
    p.act.event.time (some p.decision.key.measure.boundary),
  fact supportedPatientSource "Die Erläuterung ist dem Behandelnden zuzurechnen" p.attributableToProvider,
  fact supportedPatientSource "Wesentliche Umstände sind entsprechend dem Verständnis des Patienten erläutert"
    p.materialCircumstancesAtLevelOfUnderstanding]

namespace Examples

open TreatmentContracts.Examples (ref contract measure)
open TreatmentConsent.Examples (intervention cannotDecide authorityFile personal)

def key : DecisionKey := ⟨intervention,"E-1",15,ref.patient,.patient⟩
def decision : Decision := ⟨key,⟨intervention,15,.yes⟩,none⟩
def coveredTopics : Content := ⟨Topic.all.map (⟨·,.yes,.yes⟩),.yes⟩
def options : Alternatives := .compared ["Verfahren 1","Verfahren 2"] .yes .yes .yes
def dialogue : Dialogue := ⟨⟨ref,"A-12",measure.measure,"Dr. Landa",ref.patient,.known 12⟩,.inPerson,
  .trainedPerson .yes,.yes,.yes⟩
def reviewed (k : DecisionKey) : ExceptionReview :=
  ⟨k,[],[.whole,.alternatives,.patientExplanation] ++ Topic.all.map Part.circumstance⟩
def full : Disclosure := ⟨decision,dialogue,coveredTopics,options,reviewed key⟩
def tooLate : Disclosure := {full with dialogue.act.event := .known 16}
def areaWaiver : ExceptionFinding := ⟨key,.circumstance .risks,
  .expressWaiver ⟨ref,"W-13","E-1 · Risiken",ref.patient,ref.provider,.known 11⟩ .yes .yes⟩
def insufficientRisks : Disclosure := {full with
  content.individual := [{ topic := .risks, materialForThisDecision := .yes, explainedForThisDecision := .no }] ++
    (coveredTopics.individual.filter (·.topic != .risks))}
def partialWaiver : Disclosure := {insufficientRisks with exceptions.findings := [areaWaiver]}
def urgent : Disclosure := {tooLate with exceptions.findings := [⟨key,.whole,.urgent .yes .yes⟩]}
def supplementaryTransmission : TreatmentEvent := ⟨ref,"M-54",measure.measure,"Dr. Landa",ref.patient,.known 12⟩
def supportingText : Supplement := ⟨key,supplementaryTransmission,⟨supplementaryTransmission,
  {readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes, personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes}⟩,.yes⟩
def copy : SignedCopy := ⟨key,"Unterlage U-13",⟨ref,"S-90","Unterlage U-13",ref.patient,ref.provider,.known 14⟩,
  .yes,⟨ref,"K-91","Unterlage U-13",ref.provider,ref.patient,.known 16⟩,.yes⟩
def representativeCase : Review := {cannotDecide with representative := .otherAuthority authorityFile}
def representativeKey : DecisionKey := ⟨intervention,"Vertreterentscheidung E-4",15,"Dana",.authorizedRepresentative⟩
def representativeDecision : Decision := ⟨representativeKey,⟨intervention,15,.no⟩,some representativeCase⟩
def representativeDisclosure : Disclosure := {full with
  decision := representativeDecision
  dialogue.act.recipient := representativeKey.receiver
  exceptions := reviewed representativeKey}
def patientAlso : PatientExplanation := ⟨representativeDecision,.yes,.yes,
  ⟨ref,"A-13",measure.measure,"Dr. Landa",ref.patient,.known 14⟩,.yes,.yes,reviewed representativeKey⟩
def urgentPatient : PatientExplanation := {patientAlso with
  exceptions.findings := [⟨representativeKey,.patientExplanation,.urgent .yes .yes⟩]}

theorem essential_topics_and_material_alternatives_are_required_for_this_decision :
    let incomplete := {full with alternatives := .compared ["Ein Verfahren"] .yes .yes .no}
    (full.performed contract).established = true ∧
      (insufficientRisks.performed contract).established false = true ∧
      (({full with alternatives := .compared ["Methode A","Methode B"] .yes .yes .no}).performed
        contract).established false = true ∧
      (({full with alternatives := .noneQualify .yes}).performed contract).established = true ∧
      (incomplete.performed contract).established = false ∧
      (incomplete.performed contract).established false = false := by decide

theorem qualified_oral_timely_comprehensible_discussion_and_optional_text_are_distinct :
    (supportingText.provided dialogue key contract).established = true ∧
      (supportingText.provided {dialogue with medium := .documentsOnly} key contract).established false = true ∧
      (({supportingText with text.transmission.id := "Andere Unterlage"}).provided dialogue key
        contract).established = false ∧
      (({full with dialogue.speaker := .trainedPerson .no}).performed contract).established false = true ∧
      (({full with dialogue.act.actor := ref.patient}).performed contract).established false = true ∧
      (tooLate.performed contract).established false = true ∧
      (({full with dialogue.understandableToThisRecipient := .no}).performed contract).established false = true := by decide

theorem scope_of_waiver_and_handover_after_the_signed_document :
    (partialWaiver.performed contract).established = true ∧ (urgent.satisfies contract).established = true ∧
      (urgent.owed contract).established false = true ∧
      (copy.owed decision contract).established = true ∧ (copy.provided decision contract).established = true ∧
      (({copy with release.event := .known 10}).provided decision contract).established false = true ∧
      (({personal with disclosure := full.forConsent contract}).personal intervention contract).established = true := by decide

theorem representative_receives_disclosure_and_patient_receives_adapted_explanation :
    (representativeDisclosure.performed contract).established = true ∧
      (({representativeDisclosure with dialogue.act.recipient := ref.patient}).performed contract).established false = true ∧
      (patientAlso.owed contract).established = true ∧ (patientAlso.provided contract).established = true ∧
      (({patientAlso with decision.capacityAtChoice.ableToConsent := .yes}).owed contract).established false = true ∧
      (({patientAlso with consistentWithPatientWelfare := .no}).owed contract).established false = true ∧
      (urgentPatient.excused contract).established = true := by decide

private def showDisclosure (id description : String) (d : Disclosure) : PackageCase := caseFor id description contract [
  finding ref "disclosure-owed" [materialSource] "Aufklärung über alle für die Einwilligung wesentlichen Umstände geschuldet"
    (d.owed contract),
  finding ref "disclosure-statutory-topics" [topicsSource] "Wesentliche Einzelumstände wurden hinreichend behandelt"
    (d.contentComplete contract),
  finding ref "disclosure-alternatives" [alternativesSource] "Konkrete Behandlungsalternativen sind aufklärungspflichtig"
    (d.alternatives.required),
  finding ref "disclosure-qualified-and-oral" [oralSource] "Befugte Person erteilt die mündliche Aufklärung"
    (.all [d.dialogue.attested d.decision.key contract,d.dialogue.isOral,d.dialogue.speakerQualified contract]),
  finding ref "disclosure-timely" [timelySource] "Aufklärung liegt vor der Einwilligung und erlaubt eine wohlüberlegte Entscheidung"
    (.all [d.dialogue.attested d.decision.key contract,d.dialogue.timely d.decision.key]),
  finding ref "disclosure-understood" [understandableSource] "Aufklärung war für den richtigen Empfänger verständlich"
    (.all [d.dialogue.attested d.decision.key contract,
      fact understandableSource "Aufklärung ist verständlich" d.dialogue.understandableToThisRecipient]),
  finding ref "disclosure-exception" [exceptionSource] "Aufklärung ist insgesamt ausnahmsweise entbehrlich"
    (d.exceptions.dispenses d.decision.key .whole contract),
  finding ref "disclosure-to-representative" [representativeSource] "Der konkret zur Einwilligung Berechtigte ist aufzuklären"
    (if d.decision.key.role == .authorizedRepresentative then d.owed contract else .bottom),
  finding ref "disclosure-provided-or-dispensed" [materialSource,exceptionSource] "Aufklärung erfüllt oder wirksam entbehrlich"
    (d.satisfies contract)]

private def showPatient (id description : String) (p : PatientExplanation) : PackageCase :=
  caseFor id description contract [
    finding ref "patient-explanation-owed" [supportedPatientSource] "Verständnisgerechte Erläuterung gegenüber dem Patienten geschuldet"
      (p.owed contract),
    finding ref "patient-explanation-provided" [supportedPatientSource] "Verständnisgerechte Erläuterung gegenüber dem Patienten belegt"
      (p.provided contract),
    finding ref "patient-explanation-excused" [supportedExceptionSource] "Der Ausnahmegrund erfasst die konkrete Erläuterung"
      (p.excused contract)]

def cases : List PackageCase := [
  showDisclosure "TD-MUENDLICH" "Aufklärung über Maßnahme, Risiken und Behandlungsalternativen" full,
  showDisclosure "TD-ALTERNATIVEN-FEHLEN" "Wesentlich unterschiedliche Behandlungsalternativen wurden übergangen"
    {full with alternatives := .compared ["Methode A","Methode B"] .yes .yes .no},
  showDisclosure "TD-ALTERNATIVEN-UNVOLLSTAENDIG" "Nur eine von mehreren behaupteten Alternativen ist bezeichnet"
    {full with alternatives := .compared ["Methode A"] .yes .yes .no},
  showDisclosure "TD-UNTERLAGEN-ALLEIN" "Aufklärung ausschließlich durch Unterlagen"
    {full with dialogue.medium := .documentsOnly},
  showDisclosure "TD-SELBSTAUFKLAERUNG" "Der Patient spricht ausschließlich mit sich selbst"
    {full with dialogue.act.actor := ref.patient},
  showDisclosure "TD-SPAET" "Aufklärung ging der Einwilligung zeitlich nicht voraus" tooLate,
  showDisclosure "TD-TEILVERZICHT" "Wirksamer Verzicht auf die konkret bezeichnete Risikoaufklärung" partialWaiver,
  showDisclosure "TD-AUSNAHME" "Nachgewiesene Unaufschiebbarkeit macht die Aufklärung im konkreten Fall entbehrlich" urgent,
  showDisclosure "TD-VERTRETUNG" "Die einwilligungsberechtigte Vertreterin ist aufgeklärt" representativeDisclosure,
  caseFor "TD-TEXT-ERGAENZUNG" "Die in Textform erhaltene Unterlage ergänzt das mündliche Gespräch" contract [
    finding ref "supplementary-documents" [oralSource] "Unterlage ergänzt das mündliche Aufklärungsgespräch"
      (supportingText.provided dialogue key contract)],
  caseFor "TD-ABSCHRIFT" "Abschrift der konkret unterzeichneten Unterlage wird ausgehändigt" contract [
    finding ref "copy-of-signed-document" [copiesSource] "Geschuldete Abschrift der unterzeichneten Unterlage ist ausgehändigt"
      (copy.provided decision contract)],
  showPatient "TD-PATIENT-ZUSAETZLICH" "Zusätzliche Erläuterung bei ausreichendem Verständnis des Patienten" patientAlso,
  showPatient "TD-PATIENT-WOHL" "Erläuterung würde dem Wohl des Patienten zuwiderlaufen"
    {patientAlso with consistentWithPatientWelfare := .no},
  showPatient "TD-PATIENT-AUSNAHME" "Die konkret geprüfte Ausnahmesituation betrifft die Erläuterung des Patienten" urgentPatient]

end Examples

def package : Package := ⟨"treatment-disclosure", "Aufklärung vor der Einwilligung nach § 630e BGB", Examples.cases⟩

end GermanLegalLean.BGB.TreatmentDisclosure
