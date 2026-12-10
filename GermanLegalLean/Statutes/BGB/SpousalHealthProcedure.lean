import GermanLegalLean.Statutes.BGB.SpousalHealthAuthority

namespace GermanLegalLean.BGB.SpousalHealthProcedure

open SpousalHealthAuthority
open KinshipAndParentage (Event)

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject outcome : String) (sources : List String) (test : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,test,if test.established then time else none⟩

structure PhysicianInvocation where
  episode : EpisodeId
  id : String
  matter : String
  doctor : String
  spouse : String
  exercise : Event
  physicianResponsibleForThisInvocation : Evidence := .unknown
  spouseInvokedTheStatutoryAuthority : Evidence := .unknown
  initialDocumentationForThisEpisode : Evidence := .unknown
  healthConditionsExistedAtInvocation : Evidence := .unknown
  deriving Repr

def PhysicianInvocation.bound (f : PhysicianInvocation) (r : Review) (source : String) : Guard := .all [
  r.episode.identified r.item source,
  .check "Bezeichneter Vorgang betrifft den behandelnden Patienten, die Angelegenheit, diesen Ehegatten und einen Arzt"
    (f.episode == r.episode.id && f.matter == r.item.matter && f.spouse == r.episode.id.spouse &&
      !f.id.isEmpty && !f.doctor.isEmpty),
  f.exercise.byCutoff source "Der Ehegatte beruft sich gegenüber dem bezeichneten Arzt auf dieses Vertretungsrecht" r.item.atTime,
  fact source "Die bezeichnete Person ist der Arzt, gegenüber dem das konkrete Notvertretungsrecht ausgeübt wird"
    f.physicianResponsibleForThisInvocation,
  fact source "Der Ehegatte macht die gesetzliche Vertretung gerade wegen dieses Krankheitsvorgangs geltend"
    f.spouseInvokedTheStatutoryAuthority,
  fact source "Geprüft wird die Dokumentation der erstmaligen Inanspruchnahme für genau diesen Vorgang"
    f.initialDocumentationForThisEpisode,
  fact source "Die medizinisch bedingte rechtliche Unfähigkeit nach Absatz 1 lag zum Zeitpunkt dieser Ausübung vor"
    f.healthConditionsExistedAtInvocation,
  r.item.request.covered r.episode.id source,
  match r.episode.initialExercise with
  | some first => .all [first.bound r.episode source,
    .check "Die ärztliche Dokumentationspflicht betrifft die verzeichnete erste Inanspruchnahme dieses Krankheitsvorgangs"
      (first.invocation == f.id && first.doctor == f.doctor && first.exercised.time == f.exercise.time)]
  | none => gap source "Die tatsächliche erste Inanspruchnahme für denselben Krankheitsvorgang ist zugeordnet"]

def PhysicianInvocation.dutyRules (f : PhysicianInvocation) (r : Review) : List (Branch String) :=
  let duty := fun id source label => emit id f.doctor label [source] (f.bound r source) f.exercise.time
  [duty "physician-owes-written-certification" certifySource
    "Der Arzt hat das Vorliegen der Voraussetzungen und den Zeitpunkt, zu dem sie spätestens eingetreten sind, schriftlich zu bestätigen.",
   duty "physician-owes-presentation-of-certificate-and-declaration" presentSource
    "Der Arzt hat dem vertretenden Ehegatten seine Bestätigung mit einer schriftlichen Erklärung über die Voraussetzungen und das Nichtvorliegen der Ausschlussgründe vorzulegen.",
   duty "physician-must-obtain-written-assurance-of-no-prior-exercise" earlierAssuranceSource
    "Der Arzt hat sich vom vertretenden Ehegatten schriftlich versichern zu lassen, dass er wegen dieses Krankheitsvorgangs das Vertretungsrecht bisher nicht ausgeübt hat.",
   duty "physician-must-obtain-written-assurance-of-no-exclusion" noExclusionAssuranceSource
    "Der Arzt hat sich vom Ehegatten schriftlich versichern zu lassen, dass kein Ausschlussgrund vorliegt.",
   duty "physician-owes-delivery-of-certificate-and-assurances" handoverSource
    "Der Arzt hat dem vertretenden Ehegatten das Dokument mit Bestätigung und Versicherungen für die weitere Ausübung auszuhändigen."]

structure WrittenCertificate where
  invocation : String
  record : String
  issuer : String
  writtenAt : Event
  latestOnset : Option Tick
  confirmsConditionsForThisEpisode : Evidence := .unknown
  statesLatestOnsetForThisEpisode : Evidence := .unknown
  deriving Repr

def WrittenCertificate.completed (c : WrittenCertificate) (f : PhysicianInvocation) (r : Review)
    (source : String) : Guard := .all [
  f.bound r source,
  .check "Schriftliche ärztliche Bestätigung gehört zu diesem Vorgang"
    (c.invocation == f.id && c.issuer == f.doctor && !c.record.isEmpty),
  c.writtenAt.byCutoff source "Die Bestätigung wurde schriftlich erstellt" r.item.atTime,
  fact source "Die schriftliche Bestätigung erfasst die Voraussetzungen dieses Krankheitsvorgangs" c.confirmsConditionsForThisEpisode,
  fact source "Die Bestätigung nennt den spätestens ärztlich festgestellten Eintritt der Voraussetzungen"
    c.statesLatestOnsetForThisEpisode,
  match c.latestOnset,c.writtenAt.time,f.exercise.time with
  | some onset,some written,some invocation =>
    .all [.check "Spätester Eintritt und Zeitpunkt der schriftlichen Bestätigung sind zeitlich verbunden"
      (onset ≤ written && onset ≤ invocation && invocation ≤ written),
      match r.episode.initialExercise with
      | some first => first.certificateMatches c.record written onset r.episode source
      | none => gap source "Die Bestätigung ist der ersten Inanspruchnahme zugeordnet"]
  | _,_,_ => gap source "Zeitliche Zuordnung des bestätigten Eintritts und der Ausübung ist belegt"]

structure Presentation where
  invocation : String
  certificate : String
  person : String
  presented : Event
  separateWrittenDeclarationAboutConditionsAndExclusions : Evidence := .unknown
  deriving Repr

def Presentation.completed (p : Presentation) (c : WrittenCertificate) (f : PhysicianInvocation)
    (r : Review) : Guard :=
  let source := presentSource
  .all [c.completed f r source,
    .check "Bestätigung, schriftliche Erklärung und Adressat sind diesem Vertretungsvorgang zugeordnet"
      (p.invocation == f.id && p.certificate == c.record && p.person == f.spouse),
    p.presented.byCutoff source "Bestätigung und Erklärung werden dem Ehegatten vorgelegt" r.item.atTime,
    fact source "Eine schriftliche Erklärung zu den Voraussetzungen und zum Fehlen von Ausschlussgründen wurde zugleich vorgelegt"
      p.separateWrittenDeclarationAboutConditionsAndExclusions,
    match c.writtenAt.time,p.presented.time with
    | some written,some shown => .check "Vorlage erfolgt beim Vorliegen der schriftlichen Bestätigung" (written ≤ shown)
    | _,_ => gap source "Zeitpunkt der Vorlage ist der Bestätigung zugeordnet"]

structure WrittenAssurance where
  invocation : String
  episode : EpisodeId
  record : String
  author : String
  doctor : String
  received : Event
  writtenNoEarlierExerciseForThisEpisode : Evidence := .unknown
  writtenNoStatutoryExclusion : Evidence := .unknown
  deriving Repr

def WrittenAssurance.bound (a : WrittenAssurance) (f : PhysicianInvocation) (r : Review)
    (source : String) : Guard := .all [
  f.bound r source,
  .check "Versicherung betrifft denselben Ehegatten, Arzt, Krankheitsvorgang und Antrag"
    (a.invocation == f.id && a.episode == f.episode && a.author == f.spouse && a.doctor == f.doctor && !a.record.isEmpty),
  a.received.byCutoff source "Schriftliche Versicherung ist dem Arzt zugegangen" r.item.atTime,
  match f.exercise.time,a.received.time with
  | some invoked,some received => .check "Schriftliche Versicherung gehört zur zeitlich zugeordneten Ausübung" (invoked ≤ received)
  | _,_ => gap source "Zeitpunkte der Inanspruchnahme und des Zugangs sind festgestellt"]

def WrittenAssurance.noEarlierExerciseStated (a : WrittenAssurance) (f : PhysicianInvocation) (r : Review) : Guard :=
  .all [a.bound f r earlierAssuranceSource,
    fact earlierAssuranceSource "Der Ehegatte versichert schriftlich die bisherige Nichtausübung wegen dieses Krankheitsvorgangs"
      a.writtenNoEarlierExerciseForThisEpisode]

def WrittenAssurance.noExclusionStated (a : WrittenAssurance) (f : PhysicianInvocation) (r : Review) : Guard :=
  .all [a.bound f r noExclusionAssuranceSource,
    fact noExclusionAssuranceSource "Der Ehegatte versichert schriftlich das Fehlen eines Ausschlussgrunds"
      a.writtenNoStatutoryExclusion]

structure DocumentHandover where
  invocation : String
  certificate : String
  assurance : String
  person : String
  handedOver : Event
  deriving Repr

def DocumentHandover.completed (h : DocumentHandover) (c : WrittenCertificate) (a : WrittenAssurance)
    (f : PhysicianInvocation) (r : Review) : Guard :=
  let source := handoverSource
  .all [c.completed f r source,a.noEarlierExerciseStated f r,a.noExclusionStated f r,
    .check "Dasselbe Dokument mit Bestätigung und Versicherungen wird dem vertretenden Ehegatten ausgehändigt"
      (h.invocation == f.id && h.certificate == c.record && h.assurance == a.record && h.person == f.spouse),
    h.handedOver.byCutoff source "Dem Ehegatten wird das vollständige Dokument ausgehändigt" r.item.atTime,
    match c.writtenAt.time,a.received.time,h.handedOver.time with
    | some confirmed,some assured,some handed =>
      .check "Aushändigung folgt der Bestätigung und der Versicherung" (confirmed ≤ handed && assured ≤ handed)
    | _,_,_ => gap source "Bestätigung, Versicherung und Aushändigung sind zeitlich zugeordnet"]

structure ProceduralFile where
  invocation : PhysicianInvocation
  certificate : Option WrittenCertificate := none
  presentation : Option Presentation := none
  assurances : Option WrittenAssurance := none
  handover : Option DocumentHandover := none
  deriving Repr

def ProceduralFile.rules (f : ProceduralFile) (r : Review) : List (Branch String) :=
  let act := f.invocation
  let confirmed := match f.certificate with
    | some c => c.completed act r certifySource
    | none => gap certifySource "Schriftliche ärztliche Bestätigung für diesen Vorgang ist erfasst"
  let shown := match f.certificate,f.presentation with
    | some c,some p => p.completed c act r
    | _,_ => gap presentSource "Vorlage der Bestätigung mit schriftlicher Erklärung ist für diesen Vorgang erfasst"
  let earlier := match f.assurances with
    | some a => a.noEarlierExerciseStated act r
    | none => gap earlierAssuranceSource "Schriftliche Versicherung über die bisherige Nichtausübung ist erfasst"
  let excluded := match f.assurances with
    | some a => a.noExclusionStated act r
    | none => gap noExclusionAssuranceSource "Schriftliche Versicherung zum Fehlen der Ausschlüsse ist erfasst"
  let delivered := match f.certificate,f.assurances,f.handover with
    | some c,some a,some h => h.completed c a act r
    | _,_,_ => gap handoverSource "Ausgehändigtes vollständiges Dokument ist für diesen Vorgang erfasst"
  act.dutyRules r ++
  [emit "physician-confirmed-conditions-and-latest-onset-in-writing" act.id
    "Die zugeordnete ärztliche Bestätigung wurde schriftlich erteilt." [certifySource] confirmed (f.certificate.bind (·.writtenAt.time)),
   emit "physician-presented-certificate-and-written-declaration" act.id
    "Der Arzt hat Bestätigung und schriftliche Erklärung dem Ehegatten vorgelegt." [presentSource] shown (f.presentation.bind (·.presented.time)),
   emit "physician-received-written-assurance-on-no-earlier-use" act.id
    "Der Ehegatte hat schriftlich versichert, dieses Recht wegen des konkreten Krankheitsvorgangs bisher nicht ausgeübt zu haben."
    [earlierAssuranceSource] earlier (f.assurances.bind (·.received.time)),
   emit "physician-received-written-assurance-on-no-exclusion" act.id
    "Der Ehegatte hat das Fehlen der Ausschlussgründe schriftlich versichert."
    [noExclusionAssuranceSource] excluded (f.assurances.bind (·.received.time)),
   emit "physician-handed-over-document-containing-certificate-and-assurances" act.id
    "Das Dokument mit ärztlicher Bestätigung und Versicherungen wurde ausgehändigt."
    [handoverSource] delivered (f.handover.bind (·.handedOver.time))]

inductive CorrespondingRule where
  | wishes | patientDirective | discussion | medicalApproval | institutionalApproval
  deriving BEq, Repr

def CorrespondingRule.source : CorrespondingRule → String
  | .wishes => wishesSource
  | .patientDirective => directiveSource
  | .discussion => discussionSource
  | .medicalApproval => medicalApprovalSource
  | .institutionalApproval => libertyApprovalSource

def CorrespondingRule.regulates (rule : CorrespondingRule) (s : SpousalHealthAuthority.Subject) : Guard :=
  match rule,s with
  | .wishes,_ => .top
  | .patientDirective,.medical _ .consent _ | .patientDirective,.medical _ .prohibit _ => .top
  | .discussion,.medical _ .consent _ | .discussion,.medical _ .prohibit _ => .top
  | .medicalApproval,.medical _ .consent _ | .medicalApproval,.medical _ .prohibit _ => .top
  | .institutionalApproval,.institutional .. => .top
  | _,_ => .bottom

def CorrespondingRule.applies (rule : CorrespondingRule) (r : Review) : Guard :=
  .all [r.standing rule.source,rule.regulates r.item.request]

def CorrespondingRule.branch (rule : CorrespondingRule) (r : Review) : Branch String :=
  let (id,label) := match rule with
    | .wishes => ("corresponding-patient-wishes","§ 1821 Absätze 2 bis 4 gelten für Feststellung, Berücksichtigung und Umsetzung der Wünsche in dieser Angelegenheit entsprechend.")
    | .patientDirective => ("corresponding-treatment-will","§ 1827 Absätze 1 bis 3 gelten entsprechend für Patientenverfügung, Behandlungswünsche und mutmaßlichen Willen in dieser Entscheidung.")
    | .discussion => ("corresponding-patient-will-discussion","§ 1828 Absätze 1 und 2 gelten entsprechend für das Gespräch zur Feststellung des Patientenwillens und die Beteiligung weiterer Personen.")
    | .medicalApproval => ("corresponding-approval-medical-high-risk","§ 1829 Absätze 1 bis 4 gelten entsprechend für die gerichtliche Genehmigung, Voraussetzungen und Ausnahmen der konkreten medizinischen Entscheidung.")
    | .institutionalApproval => ("corresponding-approval-liberty-measure","§ 1831 Absatz 4 in Verbindung mit Absatz 2 gilt entsprechend für die konkrete freiheitsentziehende Maßnahme.")
  emit id r.item.matter label [rule.source] (rule.applies r) (some r.item.atTime)

def correspondingRules (r : Review) : List (Branch String) :=
  ([.wishes,.patientDirective,.discussion,.medicalApproval,.institutionalApproval] : List CorrespondingRule).map
    (·.branch r)

end GermanLegalLean.BGB.SpousalHealthProcedure
