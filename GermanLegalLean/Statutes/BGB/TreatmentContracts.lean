import GermanLegalLean.Statutes.BGB.KinshipAndParentage
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.TreatmentContracts

open KinshipAndParentage (Event)

abbrev treatmentSource := "bgb.630a.1.1.promised-treatment"
abbrev feeSource := "bgb.630a.1.1.agreed-fee-uncovered-by-third-party"
abbrev standardSource := "bgb.630a.2.1.standards-at-treatment-unless-agreed-otherwise"
abbrev serviceSource := "bgb.630b.1.supplementary-non-employment-service-law"

def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def gap (source label : String) : Guard := fact source label .unknown

def before (source label : String) (first second : Option Tick) : Guard :=
  match first, second with
  | some a, some b =>
    if a == b then gap source (label ++ " · Reihenfolge an gleicher Zeitmarke ist geklärt")
    else .check label (a < b)
  | _, _ => gap source (label ++ " · Beide Zeitpunkte liegen vor")

structure TreatmentRef where
  contract : String
  provider : String
  patient : String
  course : String
  deriving BEq, Repr

def TreatmentRef.identified (r : TreatmentRef) : Guard :=
  .check "Behandlungsvertrag, Zusagender, Patient und Behandlung sind eindeutig bezeichnet"
    (!r.contract.isEmpty && !r.provider.isEmpty && !r.patient.isEmpty && !r.course.isEmpty &&
      r.provider != r.patient)

structure TreatmentContract where
  ref : TreatmentRef
  asOf : Tick
  conclusion : Event := {}
  agreedBetweenTheseParties : Evidence := .unknown
  medicalTreatmentOfHumanPatient : Evidence := .unknown
  pinnedSectionsApply : Evidence := .unknown
  deriving Repr

def TreatmentContract.scope (c : TreatmentContract) (source : String) : Guard := .all [
  c.ref.identified,
  c.conclusion.byCutoff source "Bezeichneter Behandlungsvertrag wurde geschlossen" c.asOf,
  fact source "Der Vertrag verbindet genau den Behandelnden und diesen Patienten" c.agreedBetweenTheseParties,
  fact source "Der vereinbarte Gegenstand ist medizinische Behandlung dieses menschlichen Patienten"
    c.medicalTreatmentOfHumanPatient,
  fact source "Der gepinnte Normenstand gilt für diesen Behandlungsvertrag" c.pinnedSectionsApply]

def TreatmentContract.inCase (c : TreatmentContract) (r : TreatmentRef) (source : String) : Guard := .all [
  c.scope source, .check "Befund gehört zu derselben Behandlung zwischen denselben Vertragsparteien" (r == c.ref)]

def TreatmentContract.duringContract (c : TreatmentContract) (atTime : Option Tick) (source : String) : Guard :=
  match c.conclusion.time,atTime with
  | some concluded,some t =>
    .check "Vertrag war bei dem konkret beurteilten Behandlungsvorgang geschlossen" (concluded ≤ t && t ≤ c.asOf)
  | _,_ => gap source "Vertragsschluss und Behandlungsvorgang sind zeitlich zugeordnet"

structure MeasureRef where
  treatment : TreatmentRef
  measure : String
  deriving BEq, Repr

def MeasureRef.identified (r : MeasureRef) (c : TreatmentContract) (source : String) : Guard := .all [
  c.inCase r.treatment source, .check "Konkrete Maßnahme oder Behandlungsposition ist bezeichnet" !r.measure.isEmpty]

structure TreatmentEvent where
  ref : TreatmentRef
  id : String
  topic : String
  actor : String
  recipient : String
  event : Event
  deriving Repr

def TreatmentEvent.by (e : TreatmentEvent) (r : TreatmentRef) (source label topic actor recipient : String)
    (cutoff : Tick) : Guard := .all [
  .check "Der Vorgang betrifft genau diese Behandlung und den bezeichneten Gegenstand"
    (e.ref == r && !topic.isEmpty && e.topic == topic),
  .check "Handelnde und empfangende Person stimmen mit dem geprüften Vorgang überein"
    (!actor.isEmpty && !recipient.isEmpty && e.actor == actor && e.recipient == recipient),
  .check "Der Vorgang ist eigenständig bezeichnet" !e.id.isEmpty,
  e.event.byCutoff source label cutoff]

structure TextDocument where
  transmission : TreatmentEvent
  declaration : Form.DeclarationFacts
  deriving Repr

def TextDocument.formOf (b : TextDocument) (e : TreatmentEvent) (c : TreatmentContract) (source : String) : Guard :=
  let a := b.transmission
  if a.ref != c.ref || e.ref != c.ref || a.id != e.id || a.topic != e.topic ||
      a.actor != e.actor || a.recipient != e.recipient then
    gap source "Textformbefund ist genau dieser Erklärung und ihrer tatsächlichen Übermittlung zugeordnet"
  else match a.event.time,e.event.time with
  | some checked,some received =>
    if checked != received then
      fact source "Zeitangaben zur Textform und zum Zugang derselben Erklärung widersprechen einander" .disputed
    else .all [
      a.by c.ref source "Der Datenträgerbefund gehört zur konkret übermittelten Erklärung"
        e.topic e.actor e.recipient c.asOf,
      Form.textForm {declarations := .single b.declaration}]
  | _,_ => gap source "Datenträger und Übermittlung sind demselben Zeitpunkt zugeordnet"

structure Promise where
  position : MeasureRef
  specificallyPromised : Evidence := .unknown
  deriving Repr

def Promise.owed (p : Promise) (c : TreatmentContract) : Guard := .all [
  p.position.identified c treatmentSource,
  fact treatmentSource "Die Vertragspartei hat dem Patienten genau diese medizinische Behandlung zugesagt"
    p.specificallyPromised]

inductive ThirdPartyAllocation where
  | determined (coveredCents : Nat) (obliged : List String) (examinedLegalDuties : Evidence)
  | unknown | disputed
  deriving Repr

structure AgreedFee where
  position : MeasureRef
  agreedCents : Option Nat
  agreementEffective : Evidence := .unknown
  allocation : ThirdPartyAllocation := .unknown
  deriving Repr

def AgreedFee.base (f : AgreedFee) (c : TreatmentContract) : Guard := .all [
  f.position.identified c feeSource,
  fact feeSource "Eine wirksame Vergütungsvereinbarung über diese Behandlungsposition ist festgestellt"
    f.agreementEffective]

def AgreedFee.allocationKnown (f : AgreedFee) (c : TreatmentContract) : Guard := .all [
  f.base c,
  match f.agreedCents, f.allocation with
  | some agreed, .determined covered parties reviewed => .all [
    fact feeSource "Die rechtlich geschuldete Drittdeckung dieser Vergütungsposition wurde vollständig geprüft"
      (if reviewed == .no then .unknown else reviewed),
    .check "Der zugeordnete Anteil liegt in der vereinbarten Vergütung"
      (covered ≤ agreed),
    .check "Zahlungspflichtige Dritte sind von Patient und Behandelndem verschieden und bei Deckung benannt"
      ((covered == 0 || !parties.isEmpty) &&
        parties.all (fun person => !person.isEmpty && person != c.ref.patient && person != c.ref.provider))]
  | _, .disputed => fact feeSource "Zahlungspflicht Dritter für die vereinbarte Vergütung ist streitig" .disputed
  | _, _ => gap feeSource "Vereinbarter Betrag und Umfang einer rechtlichen Drittzahlungspflicht sind festgestellt"]

def AgreedFee.patientCents (f : AgreedFee) (c : TreatmentContract) : Option Nat :=
  if f.allocationKnown c |>.established then
    match f.agreedCents, f.allocation with
    | some agreed, .determined covered .. => some (agreed - covered)
    | _, _ => none
  else none

def AgreedFee.patientOwes (f : AgreedFee) (c : TreatmentContract) : Guard := .all [
  f.allocationKnown c,
  match f.patientCents c with
  | some cents => .check s!"Vom Patienten zu tragender Anteil beträgt {cents} Cent und ist größer als null" (0 < cents)
  | none => gap feeSource "Vom Patienten zu tragender Anteil ist beziffert"]

inductive StandardAgreement where
  | statutory (noEffectiveDeparture : Evidence)
  | agreed (term : String) (validForThisPosition : Evidence) (metByPerformance : Evidence)
  | unknown | disputed
  deriving Repr

structure StandardReview where
  position : MeasureRef
  performance : TreatmentEvent
  performer : String
  attributableToProvider : Evidence := .unknown
  professionalStandardAtPerformance : Option Tick := none
  generallyRecognizedForThisTreatment : Evidence := .unknown
  performanceMeetsRecognizedStandard : Evidence := .unknown
  agreement : StandardAgreement := .unknown
  deriving Repr

def StandardReview.performed (s : StandardReview) (c : TreatmentContract) : Guard := .all [
  s.position.identified c standardSource,
  s.performance.by c.ref standardSource "Konkrete Behandlung wurde tatsächlich durchgeführt"
    s.position.measure s.performer c.ref.patient c.asOf,
  c.duringContract s.performance.event.time standardSource,
  fact standardSource "Die Behandlung durch diese Person ist der zusagenden Vertragspartei zuzurechnen"
    s.attributableToProvider]

def StandardReview.statutoryApplies (s : StandardReview) (c : TreatmentContract) : Guard := .all [
  s.performed c,
  match s.agreement with
  | .statutory noDeparture =>
    fact standardSource "Für die konkrete Behandlung gilt keine wirksame abweichende Vereinbarung" noDeparture
  | .agreed _ effective _ =>
    .deny (fact standardSource "Für diese Behandlung gilt eine wirksame abweichende Vereinbarung" effective)
  | .unknown => gap standardSource "Abweichende Vereinbarung ist in Bezug auf diese Behandlung geklärt"
  | .disputed => fact standardSource "Wirksame abweichende Vereinbarung ist streitig" .disputed]

def StandardReview.statutoryMet (s : StandardReview) (c : TreatmentContract) : Guard := .all [
  s.statutoryApplies c,
  match s.professionalStandardAtPerformance, s.performance.event.time with
  | some standard, some performance =>
    if standard != performance then
      gap standardSource "Standardbefund bezieht sich auf den Zeitpunkt der bezeichneten Behandlung"
    else .all [
      fact standardSource "Der Standard ist für diese Behandlungsart und Behandlungsgruppe allgemein anerkannt"
        s.generallyRecognizedForThisTreatment,
      fact standardSource "Die konkrete Behandlung entspricht diesem Standard" s.performanceMeetsRecognizedStandard]
  | _, _ => gap standardSource "Der fachliche Standard wurde zum Zeitpunkt dieser Behandlung festgestellt"]

def StandardReview.agreedMet (s : StandardReview) (c : TreatmentContract) : Guard := .all [
  s.performed c,
  match s.agreement with
  | .agreed term effective met => .all [
    .check "Die abweichende Vereinbarung ist bezeichnet" !term.isEmpty,
    fact standardSource "Vereinbarung über einen abweichenden Standard ist hierfür wirksam" effective,
    fact standardSource "Die Behandlung entspricht dem wirksam vereinbarten Standard" met]
  | .statutory noDeparture =>
    .deny (fact standardSource "Für die konkrete Behandlung gilt keine wirksame abweichende Vereinbarung" noDeparture)
  | .unknown => gap standardSource "Wirksamkeit und Inhalt der abweichenden Vereinbarung sind geprüft"
  | .disputed => fact standardSource "Wirksame abweichende Vereinbarung ist streitig" .disputed]

inductive ServiceRuleKind where
  | nonEmploymentService | employmentWithin622 | other | unknown | disputed
  deriving Repr

structure SupplementaryReview where
  ref : TreatmentRef
  question : String
  provision : String
  kind : ServiceRuleKind
  noControllingTreatmentRule : Evidence := .unknown
  deriving Repr

def SupplementaryReview.applies (s : SupplementaryReview) (c : TreatmentContract) : Guard := .all [
  c.inCase s.ref serviceSource,
  .check "Konkrete Rechtsfrage und geprüfte Dienstvertragsvorschrift sind bezeichnet"
    (!s.question.isEmpty && !s.provision.isEmpty),
  fact serviceSource "Die Vorschrift betrifft das Dienstverhältnis außerhalb eines Arbeitsverhältnisses nach § 622"
    (match s.kind with
     | .nonEmploymentService => .yes
     | .employmentWithin622 | .other => .no
     | .unknown => .unknown
     | .disputed => .disputed),
  fact serviceSource "Für die bezeichnete Rechtsfrage bestimmt der Untertitel zum Behandlungsvertrag nichts anderes"
    s.noControllingTreatmentRule]

def finding (ref : TreatmentRef) (key : String) (sources : List String) (outcome : String) (guard : Guard) :
    Branch String :=
  ⟨key, sources, ref.contract ++ " · " ++ ref.course, outcome, guard, none⟩

def caseFor (id title : String) (c : TreatmentContract) (findings : List (Branch String)) : PackageCase :=
  { id := id, description := title, findings := findings, asOf := some c.asOf }

namespace Examples

def ref : TreatmentRef := ⟨"Vertrag H-210", "Klinik Nord", "Riva", "ambulante Behandlung"⟩
def contract : TreatmentContract := ⟨ref, 30, .known 2, .yes, .yes, .yes⟩
def measure : MeasureRef := ⟨ref, "erste Maßnahme"⟩
def promise : Promise := ⟨measure, .yes⟩
def fee : AgreedFee := ⟨measure, some 15000, .yes, .determined 9000 ["Kasse S"] .yes⟩
def paidByThirdParty : AgreedFee := {fee with allocation := .determined 15000 ["Kasse S"] .yes}
def pendingCoverage : AgreedFee := {fee with allocation := .unknown}
def performance : TreatmentEvent := ⟨ref, "T1", measure.measure, "Dr. Landa", ref.patient, .known 15⟩
def examined : StandardReview := ⟨measure, performance, "Dr. Landa", .yes, some 15, .yes, .yes, .statutory .yes⟩
def laterStandard : StandardReview := {examined with professionalStandardAtPerformance := some 24}
def failedStandard : StandardReview := {examined with performanceMeetsRecognizedStandard := .no}
def alternate : StandardReview := {examined with agreement := .agreed "Zusatz A" .yes .yes}
def supplementary : SupplementaryReview :=
  ⟨ref, "Vergütungshöhe blieb offen", "§ 612 Absatz 2 BGB", .nonEmploymentService, .yes⟩

theorem treatment_and_partial_fee_are_distinct :
    (promise.owed contract).established = true ∧ fee.patientCents contract = some 6000 ∧
      paidByThirdParty.patientCents contract = some 0 ∧
      (paidByThirdParty.patientOwes contract).established false = true ∧
      pendingCoverage.patientCents contract = none ∧ (pendingCoverage.patientOwes contract).established false = false := by
  decide

theorem treatment_time_and_effective_alternative :
    (examined.statutoryMet contract).established = true ∧
      (laterStandard.statutoryMet contract).established = false ∧
      (laterStandard.statutoryMet contract).established false = false ∧
      (failedStandard.statutoryMet contract).established false = true ∧
      (({examined with performance.event := .known 1, professionalStandardAtPerformance := some 1}).statutoryMet
        contract).established false = true ∧
      (alternate.statutoryApplies contract).established false = true ∧
      (alternate.agreedMet contract).established = true := by decide

theorem supplementary_service_rule_yields_to_special_law :
    (supplementary.applies contract).established = true ∧
      (({supplementary with kind := .employmentWithin622}).applies contract).established false = true ∧
      (({supplementary with noControllingTreatmentRule := .no}).applies contract).established false = true := by decide

private def contractCase (id title : String) (p : Promise) (f : AgreedFee) (c : TreatmentContract := contract) :
    PackageCase := caseFor id title c [
  finding ref "treatment-promise" [treatmentSource] "Zugesagte medizinische Behandlung geschuldet" (p.owed c),
  finding ref "patient-fee" [feeSource] "Patient schuldet den ungedeckten Teil der vereinbarten Vergütung" (f.patientOwes c)]

private def standardCase (id title : String) (s : StandardReview) : PackageCase := caseFor id title contract [
  finding ref "treatment-statutory-standard" [standardSource] "Gesetzlicher Standard gilt" (s.statutoryApplies contract),
  finding ref "treatment-standard-met" [standardSource] "Standards im Behandlungszeitpunkt eingehalten" (s.statutoryMet contract),
  finding ref "treatment-agreed-standard" [standardSource] "Wirksam abweichend vereinbarter Standard eingehalten" (s.agreedMet contract)]

private def serviceCase (id title : String) (s : SupplementaryReview) : PackageCase := caseFor id title contract [
  finding ref "supplementary-service-law" [serviceSource] "Bezeichnete Dienstvertragsregel ist ergänzend anwendbar"
    (s.applies contract)]

def cases : List PackageCase := [
  contractCase "TC-ZUSAGE-ANTEIL" "Klinik schuldet Behandlung, Kasse trägt einen bezifferten Teil" promise fee,
  contractCase "TC-DRITTDECKUNG" "Dritter ist für den gesamten vereinbarten Betrag zahlungspflichtig" promise paidByThirdParty,
  contractCase "TC-DECKUNG-OFFEN" "Rechtliche Zahlungspflicht eines Dritten ist offen" promise pendingCoverage,
  contractCase "TC-KEINE-HUMANBEHANDLUNG" "Nicht am Menschen erbrachte Leistung liegt außerhalb der Behandlungsnorm"
    promise fee {contract with medicalTreatmentOfHumanPatient := .no},
  standardCase "TC-STANDARD" "Zurechenbare Behandlung nach dem damals allgemein anerkannten fachlichen Standard" examined,
  standardCase "TC-SPAETERER-STANDARD" "Fachbefund gehört zu einem späteren Zeitpunkt" laterStandard,
  standardCase "TC-VOR-VERTRAG" "Geprüfter Behandlungsvorgang liegt vor dem Vertragsschluss"
    {examined with performance.event := .known 1, professionalStandardAtPerformance := some 1},
  standardCase "TC-STANDARD-VERFEHLT" "Die konkrete Maßnahme verfehlt den damals geltenden fachlichen Standard" failedStandard,
  standardCase "TC-ANDERE-ABREDE" "Wirksam vereinbarter anderer Standard wird eingehalten" alternate,
  serviceCase "TC-DIENSTRECHT" "Allgemeines Dienstrecht ergänzt eine offene Rechtsfrage" supplementary,
  serviceCase "TC-ARBEITSRECHT" "Arbeitsrechtliche Vorschrift wird nicht über § 630b angewendet"
    {supplementary with kind := .employmentWithin622},
  serviceCase "TC-SPEZIALREGEL" "Spezielle Regel des Behandlungsvertrags entscheidet die Frage"
    {supplementary with noControllingTreatmentRule := .no}]

end Examples

def package : Package := ⟨"treatment-contracts",
  "Behandlung, Vergütung, fachlicher Standard und Dienstvertragsrecht nach §§ 630a, 630b BGB", Examples.cases⟩

end GermanLegalLean.BGB.TreatmentContracts
