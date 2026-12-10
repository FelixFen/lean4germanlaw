import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment

namespace GermanLegalLean.Independent2317Fixtures

open GermanLegalLean GermanLegalLean.BGB
open ClaimReleaseAndAssignment
open PerformanceBreach (Occurrence)

def occurred (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩

abbrev creditor := "Pflichtteilsberechtigte aus erstem Nachlass S11"
abbrev debtor := "Erbe und Pflichtteilsschuldner S12"
abbrev laterHolder := "Erwerber der konkret bezeichneten Forderung S13"
abbrev firstDeath : Tick := 188
abbrev transferAt : Tick := 351
abbrev assessed : Tick := 606

def claimRef : ClaimRef := ⟨"Forderung F72","Pflichtteil im Nachlass der Person S14 bei t188",debtor,creditor⟩
def part : PartRef := ⟨claimRef,.whole⟩
def frame : ClaimFrame := ⟨part,assessed,.yes,.yes⟩
def provedCreation := occurred "Eintritt des ersten Erbfalls E85" firstDeath

def contract : Agreement :=
  ⟨"Abtretungsvertrag AQ16",creditor,laterHolder,part,occurred "Abtretung als Verfügung E86" transferAt,.yes,.yes⟩

def disposes : CreditorPosition := ⟨part,creditor,transferAt,.yes⟩
def comparison : ContentComparison := ⟨part,laterHolder,creditor,transferAt,.no⟩

def factJudicialProtectionChecked : AttachmentFinding :=
  ⟨part,contract.id,transferAt,.conditionalProtection,.yes⟩

def assigned : Assignment := ⟨frame,contract,disposes,.existing provedCreation .yes,.none .yes,
  some comparison,.ruledOut .yes,⟨none,.yes⟩,⟨none,.yes⟩,.unknown,some factJudicialProtectionChecked⟩

def distinctFrame : ClaimFrame :=
  {frame with portion.claim := {claimRef with id := "Eigenständige Verbindlichkeit F73"}}

set_option maxRecDepth 16000
set_option maxHeartbeats 55000000

theorem the_connected_assignment_check_distinguishes_existing_target_date_and_lack_of_proved_barrier :
    assigned.effective.established ∧
    ({assigned with agreement.target := distinctFrame.portion}.effective).established false ∧
    ({assigned with life := .existing (occurred "Rechtsgrundlage entsteht erst später E87" 430) .yes}.effective).established false ∧
    !({assigned with attachment := none}.effective).established ∧
    !({assigned with attachment := none}.effective).established false := by decide +kernel

#print axioms the_connected_assignment_check_distinguishes_existing_target_date_and_lack_of_proved_barrier

end GermanLegalLean.Independent2317Fixtures
