import GermanLegalLean.Statutes.BGB.CompulsoryShareInformation

namespace GermanLegalLean.Verification.IndependentCompulsoryInventoryAliases

open GermanLegalLean GermanLegalLean.BGB
open CompulsoryShareInformation
open AccountingAndSwornStatements (DocumentEvent)
open PerformanceBreach (Record)
open CompulsoryShareBasics.Examples (anna heir)

private def matter : Matter := ⟨anna,heir,"Informationsakte X910","Scharf abgegrenzte Nachlassliste X911",.yes,.no,.yes⟩
private def demand : Request := ⟨anna.key,matter.dutyKey,.information,⟨"Erklärung G912",201,.yes⟩,
  ⟨"Zugang Verlangen G913",245,.yes⟩,.yes,.yes⟩
private def response : DocumentEvent := ⟨matter.dutyKey,"Liste X914",heir.person,anna.beneficiary.id,
  ⟨"Unabhängige Erfüllung G915",274,.yes⟩,.yes,.yes,.yes,.unknown⟩
private def present (e : DocumentEvent) : Record DocumentEvent := ⟨some e,.yes⟩

set_option maxRecDepth 12000

theorem an_ordinary_list_with_either_event_identity_reused_is_disputed :
    let declaredAlias := {response with communicated.name := demand.declared.name}
    let accessAlias := {response with communicated.name := demand.received.name}
    demand.declared.atTime ≠ declaredAlias.communicated.atTime ∧
    (matter.submittedInventory demand response.document (present response)).established ∧
    !(matter.submittedInventory demand response.document (present declaredAlias)).established ∧
    (matter.submittedInventory demand response.document (present declaredAlias)).gaps.any (·.evidence == .disputed) ∧
    !(matter.submittedInventory demand response.document (present accessAlias)).established ∧
    (matter.submittedInventory demand response.document (present accessAlias)).gaps.any (·.evidence == .disputed) := by decide +kernel

#print axioms an_ordinary_list_with_either_event_identity_reused_is_disputed

end GermanLegalLean.Verification.IndependentCompulsoryInventoryAliases
