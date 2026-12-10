import GermanLegalLean.Statutes.BGB.ConstructionMortgageClaim
import GermanLegalLean.Statutes.BGB.WorkTermination
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ConstructionTerminationForm

open AvoidanceGrounds (Moment Observation)
open ConstructionMortgageClaim (ConstructionBasis)
open WorkContracts (Review WorkRef caseFor fact finding gap)
open WorkTermination (Notice)

abbrev writtenSource := "bgb.650h.1.construction-termination-requires-written-form"

structure Document where
  contract : WorkRef
  notice : String
  issuer : String
  recipient : String
  issued : Observation
  form : Form.Facts
  documentIdentifiesThisTermination : Evidence := .unknown
  deriving Repr

def Document.required (d : Document) (b : ConstructionBasis) (r : Review) : Guard := .all [
  b.applies r,r.inCase d.contract writtenSource,
  .check "Kündigende und empfangende Partei sowie die konkrete Kündigung sind bezeichnet"
    (!d.notice.isEmpty &&
      ((d.issuer == r.ref.customer && d.recipient == r.ref.contractor) ||
       (d.issuer == r.ref.contractor && d.recipient == r.ref.customer))),
  d.issued.seen r.asOf "Die bezeichnete Kündigungserklärung liegt vor" [writtenSource],
  r.onOrAfterConclusion d.issued writtenSource,
  fact writtenSource "Dokument und Abgabe sind dieser einseitigen Kündigung des Bauvertrags zugeordnet"
    d.documentIdentifiesThisTermination]

def Document.conforms (d : Document) (b : ConstructionBasis) (r : Review) : Guard := .all [
  d.required b r,
  .check "Die Formakte enthält die einseitige Kündigungserklärung" !d.form.declarations.isContract,
  Form.writtenForm d.form]

def Document.formDefect (d : Document) (b : ConstructionBasis) (r : Review) : Guard := .all [
  d.required b r,
  if d.form.declarations.isContract then gap writtenSource "Zugeordnete Formakte zur einseitigen Kündigung fehlt"
  else .deny (Form.writtenForm d.form)]

def Document.forNotice (d : Document) (n : Notice) (b : ConstructionBasis) (r : Review) : Guard := .all [
  d.conforms b r,
  .check "Die geprüfte Urkunde betrifft genau den ausgeübten Kündigungsvorgang"
    (d.contract == n.key.contract && d.notice == n.id && d.issuer == n.sender && d.recipient == n.recipient),
  match d.issued.when?,n.issued.when? with
  | some original,some recorded =>
    if original.noLaterThan recorded && recorded.noLaterThan original then .top
    else fact writtenSource "Formakte und Ausübung der Kündigung datieren die Abgabe widersprüchlich" .disputed
  | _,_ => gap writtenSource "Abgabe ist zwischen Formakte und genutzter Kündigung zeitlich verknüpft"]

namespace Examples

open Std.Time
open WorkContracts.Examples (day)

def date (n : Day.Ordinal) : Moment := day 2031 8 n
def project : WorkRef := ⟨"Bauvertrag K290","Bauunternehmen Andres","Yara Seifert","Ersatzbau der Halle U15"⟩
def review : Review := ⟨project,date 25,.occurred (date 3),.yes,.yes,.yes⟩
def work : ConstructionContractScope.WorkScope :=
  ⟨project,⟨"Halle U15",.main .buildingOrStructure,.yes⟩,.creation,.yes⟩
def importance : ConstructionContractScope.UpkeepImportance := ⟨project,work.target.id,work.target.id,.no,.no,.no⟩
def construction : ConstructionBasis := .building work importance
def written : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
def electronic : Form.Facts := {
  declarations := .single {
    actualDocument := .no
    actualElectronicDocument := .yes
    addedName := .yes
    ownQualifiedSignature := .yes
    certifiedQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no}
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  judicialSettlement := .no}
def simpleEmail : Form.Facts := {
  declarations := .single {
    actualDocument := .no
    actualElectronicDocument := .yes
    declarantNamed := .yes
    addedName := .yes
    ownQualifiedSignature := .no
    certifiedQualifiedSignature := .no
    certifiedHandwrittenElectronicSignature := .no
    certifiedHandwrittenElectronicMark := .no
    readable := .yes}
  electronicReplacementExcluded := .no
  jointNotarialRecording := .no
  judicialSettlement := .no}
def letter : Document := ⟨project,"Kündigung F101",project.contractor,project.customer,.occurred (date 12),written,.yes⟩

set_option maxHeartbeats 12000000

theorem legal_writing_can_follow_from_paper_or_qualified_electronic_form_for_this_notice :
    (letter.conforms construction review).established ∧
    ({letter with form := electronic}.conforms construction review).established ∧
    ({letter with form := simpleEmail}.formDefect construction review).established ∧
    ({letter with form := {}}.required construction review).established ∧
    !({letter with form := {}}.formDefect construction review).established ∧
    ({letter with form := {electronic with electronicReplacementExcluded := .yes}}.conforms
      construction review).established = false := by decide

private def demo (id description : String) (d : Document) (b : ConstructionBasis := construction) : PackageCase :=
  caseFor id description review [
    finding review "construction-termination-written-form-required" [writtenSource]
      "Für die bezeichnete Kündigung ist gesetzliche Schriftform vorgeschrieben." (d.required b review),
    finding review "construction-termination-written-form-satisfied" [writtenSource]
      "Die Kündigung erfüllt die gesetzliche Schriftform oder einen zugelassenen Ersatz." (d.conforms b review),
    finding review "construction-termination-written-form-defect" [writtenSource]
      "Ein Formmangel der bezeichneten Kündigung ist festgestellt." (d.formDefect b review)]

def cases : List PackageCase := [
  demo "650h-EIGENHAENDIG" "Die Kündigung ist eigenhändig unterschrieben." letter,
  demo "650h-QUALIFIZIERT-ELEKTRONISCH" "Die elektronische Kündigung nennt die erklärende Person und ist qualifiziert signiert."
    {letter with form := electronic},
  demo "650h-NUR-EINFACHE-EMAIL" "Die einfache E-Mail ist eindeutig zugeordnet. Eine eigenhändige oder qualifizierte elektronische Signatur fehlt."
    {letter with form := simpleEmail},
  demo "650h-FORMNACHWEIS-OFFEN" "Die Kündigung ist bezeichnet. Die Formakte ist noch unvollständig."
    {letter with form := {}},
  demo "650h-ARCHITEKT-ENTSPRECHEND" "Die Schriftformregel gilt im festgestellten Architektenvertrag entsprechend."
    letter (.architecture project work.target.id .yes .yes)
]

end Examples

def package : Package := ⟨"construction-termination-form","Schriftform der Bauvertragskündigung nach § 650h BGB",Examples.cases⟩

end GermanLegalLean.BGB.ConstructionTerminationForm
