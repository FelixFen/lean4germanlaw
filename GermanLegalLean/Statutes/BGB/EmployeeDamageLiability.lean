import GermanLegalLean.Statutes.BGB.EmploymentContracts
import GermanLegalLean.Statutes.BGB.ServiceIllnessCare

namespace GermanLegalLean.BGB.EmployeeDamageLiability

open AvoidanceGrounds (Moment Observation)
open ServiceContracts (ServiceRef)
open ServiceIllnessCare (fact gap compareDates checkedEvent sameMoment)
open EmploymentContracts (EmploymentAssessment)

abbrev burdenSource := "bgb.619a.1.employee-responsibility-needs-proof-by-employer"

structure LiabilityRef where
  employment : ServiceRef
  duty : String
  loss : String
  deriving Repr, BEq

structure EmployeeLoss where
  employment : EmploymentAssessment
  key : LiabilityRef
  employer : String
  employee : String
  breach : Observation
  loss : Observation
  employmentDutyWasBreached : Evidence := .unknown
  lossCausedByTheSpecificBreach : Evidence := .unknown
  deriving Repr

def EmployeeLoss.scope (r : EmployeeLoss) : Guard :=
  let a := r.employment.review.agreement
  a.inCase r.key.employment burdenSource (.all [
    r.employment.employee,
    .check "Arbeitgeber, Arbeitnehmer, konkrete Pflicht und konkreter Schadensposten sind bezeichnet"
      (r.employer == a.ref.recipient && r.employee == a.ref.provider && !r.key.duty.isEmpty && !r.key.loss.isEmpty)])

def EmployeeLoss.objectiveElements (r : EmployeeLoss) : Guard :=
  let a := r.employment.review.agreement
  .all [r.scope,
    checkedEvent a r.breach burdenSource "Die konkret bezeichnete Verletzung einer Pflicht aus dem Arbeitsverhältnis",
    checkedEvent a r.loss burdenSource "Der bezeichnete konkrete Schaden des Arbeitgebers",
    compareDates r.breach r.loss Moment.noLaterThan burdenSource "Schaden trat seit der konkret bezeichneten Pflichtverletzung ein",
    fact burdenSource "Gerade der Arbeitnehmer hat die bezeichnete Pflicht aus genau diesem Arbeitsverhältnis verletzt"
      r.employmentDutyWasBreached,
    fact burdenSource "Der geltend gemachte Arbeitgeberschaden ist gerade aus dieser Pflichtverletzung entstanden"
      r.lossCausedByTheSpecificBreach]

inductive ResponsibilityGround where
  | intent | negligence | otherLegallyAssignedResponsibility
  deriving Repr

def ResponsibilityGround.description : ResponsibilityGround → String
  | .intent => "Vorsatz"
  | .negligence => "Fahrlässigkeit"
  | .otherLegallyAssignedResponsibility => "eine anderweitige rechtlich einschlägige Verantwortlichkeit"

inductive ProofStatus where
  | established (reason : ResponsibilityGround) (item : String) (persuasionAccordingToGoverningStandard : Evidence)
  | ruledOut (lackOfResponsibilityProved : Evidence)
  | employerFailedToProve (evidenceConcluded : Evidence)
  | unknown | disputed
  deriving Repr

structure EmployerProof where
  key : LiabilityRef
  employer : String
  employee : String
  assessedAt : Moment
  status : ProofStatus
  deriving Repr

def EmployerProof.aligned (p : EmployerProof) (r : EmployeeLoss) : Guard :=
  let a := r.employment.review.agreement
  if p.key != r.key || p.employer != r.employer || p.employee != r.employee ||
      !sameMoment p.assessedAt a.asOf then
    gap burdenSource "Beweisprüfung betrifft genau diese Pflichtverletzung, diesen Schaden, dieselben Arbeitsparteien und den Bewertungszeitpunkt"
  else r.scope

def EmployerProof.disclosedFailure (p : EmployerProof) (r : EmployeeLoss) : Guard := .all [p.aligned r,
  match p.status with
  | .employerFailedToProve closed => fact burdenSource "Dem Arbeitgeber ist nach abgeschlossener Prüfung der Beweis des Vertretenmüssens nicht gelungen" closed
  | .unknown => gap burdenSource "Ausgang der Beweisprüfung zum Vertretenmüssen"
  | .disputed => fact burdenSource "Ausgang der Beweisprüfung zum Vertretenmüssen ist streitig" .disputed
  | _ => .bottom]

def EmployerProof.responsibilityProven (p : EmployerProof) (r : EmployeeLoss) : Guard :=
  let assigned := p.aligned r
  if !assigned.established then assigned
  else .all [assigned,
    match p.status with
    | .established ground item proved => .all [
      .check "Konkrete Beweisgrundlage zum Vertretenmüssen des Arbeitnehmers ist bezeichnet" !item.isEmpty,
      fact burdenSource (s!"Der Arbeitgeber hat {ground.description} für die konkret geprüfte Pflichtverletzung bewiesen") proved]
    | .ruledOut .yes => fact burdenSource "Der Arbeitnehmer hat die Pflichtverletzung zu vertreten" .no
    | .employerFailedToProve .yes => fact burdenSource "Der Arbeitgeber hat den Beweis des Vertretenmüssens nach abgeschlossener Prüfung geführt" .no
    | .ruledOut .disputed | .employerFailedToProve .disputed | .disputed =>
      fact burdenSource "Vertretenmüssen bei der konkret bezeichneten Pflichtverletzung ist streitig" .disputed
    | _ => gap burdenSource "Positiver Nachweis des Vertretenmüssens des Arbeitnehmers durch den Arbeitgeber"]

def EmployeeLoss.compensation (r : EmployeeLoss) (p : EmployerProof) : Guard :=
  .all [r.objectiveElements,p.responsibilityProven r]

def liabilityFindings (r : EmployeeLoss) (p : EmployerProof) : List (Branch String) :=
  let ref := r.key.employment.subject ++ " · " ++ r.key.loss
  let emit := fun id label guard => Branch.mk ("employee-damage-" ++ id) [burdenSource] ref label guard
    (if guard.established then r.loss.when?.bind (·.tick?) else none)
  [emit "burden-of-proof" "Für diesen Ersatzanspruch gegen den Arbeitnehmer trägt der Arbeitgeber die Beweislast für dessen Vertretenmüssen." r.scope,
   emit "employer-proved-responsibility" "Der Arbeitgeber hat das Vertretenmüssen des Arbeitnehmers für diese Pflichtverletzung nachgewiesen."
     (p.responsibilityProven r),
   emit "employer-did-not-meet-burden" "Der Arbeitgeber hat den ihm obliegenden Beweis nach abgeschlossener Prüfung nicht erbracht."
     (p.disclosedFailure r),
   emit "employee-compensates" "Der Arbeitnehmer haftet dem Arbeitgeber für den konkreten Schaden wegen der nachweislich zu vertretenden Pflichtverletzung."
     (r.compensation p)]

namespace Examples

open ServiceIllnessCare.Examples (contract day ref)
open EmploymentContracts (WorkReview DependenceAssessment OverallAssessment)

private def w : WorkReview := ⟨contract,"Arbeitsakte D23",
  .observedWork "Tatsächliche Schichtpflicht und Aufgabenverteilung" (.occurred (day 1 19)) .yes,
  "Betreuungsaufgaben",.yes,.yes,.no,.no⟩
private def d : DependenceAssessment := ⟨ref,w.file,"Hausbetreuung","Eingliederung in vorgegebenen Dienstplan",.yes,.yes⟩
private def actual : OverallAssessment := ⟨ref,w.file,["Verbindliche Schichtzeiten","Arbeitsmittel der Arbeitgeberin","Tatsächliche Weisungsbindung"],.yes,.yes⟩
private def employment : EmploymentAssessment := ⟨w,d,actual⟩
private def key : LiabilityRef := ⟨ref,"Aufsicht über die bezeichnete Haustechnik","Schadensposten S9"⟩
private def loss : EmployeeLoss := ⟨employment,key,ref.recipient,ref.provider,.occurred (day 1 28),.occurred (day 1 29),.yes,.yes⟩
private def proved : EmployerProof := ⟨key,ref.recipient,ref.provider,contract.asOf,
  .established .negligence "Unterrichtung und verifizierter Bedienungsverlauf" .yes⟩
private def undecided := {proved with status := .unknown}
private def failed := {proved with status := .employerFailedToProve .yes}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 12500000
set_option maxRecDepth 8192

theorem employer_bears_the_burden_without_presuming_worker_responsibility :
    loss.scope.established = true ∧
    (loss.compensation proved).established = true ∧
    openBy (loss.compensation undecided) = true ∧
    openBy ({undecided with status := .employerFailedToProve .unknown}.responsibilityProven loss) = true ∧
    (failed.disclosedFailure loss).established = true ∧
    (loss.compensation failed).established false = true ∧
    (loss.compensation {proved with status := .ruledOut .yes}).established false = true := by decide

theorem only_the_employment_loss_actually_covered_by_the_proof_is_decided :
    (loss.compensation {proved with employer := "Andere Firma"}).established = false ∧
    openBy (loss.compensation {proved with key := {key with duty := "Fremde Pflicht"}}) = true ∧
    openBy (loss.compensation {proved with assessedAt := day 3 19}) = true ∧
    ({loss with lossCausedByTheSpecificBreach := .no}.compensation proved).established false = true ∧
    {loss with employment := {employment with personal := {d with personIsSubordinatedToThisOrganisation := .no}}}.scope.established false = true ∧
    openBy {loss with employment := {employment with overall := {actual with allRelevantCircumstancesTakenTogether := .unknown}}}.scope =
      true := by decide

private def row (id description : String) (r : EmployeeLoss) (p : EmployerProof) : PackageCase :=
  ⟨"EDL-" ++ id,description,liabilityFindings r p,contract.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  row "ARBEITGEBERBEWEIS" "Die Arbeitgeberin beweist die zu vertretende Verletzung der konkret bezeichneten Aufsichtspflicht. Der daraus entstandene Schaden ist festgestellt." loss proved,
  row "VERTRETENMUESSEN-OFFEN" "Die Pflichtverletzung und der Schaden stehen fest. Die Beweisaufnahme zum Vertretenmüssen ist noch offen." loss undecided,
  row "BEWEISAUFNAHME-ERGEBNISLOS" "Die Beweisprüfung ist abgeschlossen. Der Arbeitgeberin ist der Nachweis des Vertretenmüssens nicht gelungen." loss failed,
  row "VERANTWORTLICHKEIT-WIDERLEGT" "Die Beweisaufnahme ergibt, dass der Arbeitnehmer die Pflichtverletzung nicht zu vertreten hat." loss {proved with status := .ruledOut .yes},
  row "BEWEIS-FUER-ANDERE-PFLICHT" "Die rechtlich anerkannte Beweisgrundlage betrifft eine andere arbeitsvertragliche Pflicht."
    loss {proved with key := {key with duty := "Fremde Pflicht"}},
  row "KEIN-KAUSALER-SCHADEN" "Der nachgewiesene Pflichtverstoß war für den geltend gemachten Schadensposten nicht ursächlich."
    {loss with lossCausedByTheSpecificBreach := .no} proved,
  row "SELBSTAENDIGER-DIENST" "Eine persönliche Eingliederung in die fremde Arbeitsorganisation ist nach rechtlicher Beurteilung ausgeschlossen."
    {loss with employment := {employment with personal := {d with personIsSubordinatedToThisOrganisation := .no}}} proved]

end Examples

def package : Package := ⟨"employee-damage-liability","Arbeitnehmerhaftung und Beweislast nach § 619a BGB",Examples.cases⟩

end GermanLegalLean.BGB.EmployeeDamageLiability
