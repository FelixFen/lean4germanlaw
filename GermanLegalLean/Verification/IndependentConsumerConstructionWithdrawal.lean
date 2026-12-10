import GermanLegalLean.Statutes.BGB.ConsumerConstructionWithdrawal

namespace GermanLegalLean.BGB.ConstructionWithdrawalRevision
open ConsumerBuildingDescription (ConsumerDeclaration)
open ConsumerConstructionWithdrawal

set_option maxRecDepth 40000
set_option maxHeartbeats 30000000

def contract : ConsumerContractScope.Contract :=
  ⟨"Neubau am Elbufer Nr. 22","P. Stern","Elbwerk GmbH",100,.yes,.yes,.given .yes,.given .yes,.yes⟩
def context : ConsumerConstructionContracts.Context :=
  ⟨contract,140,⟨"Wohnhaus Elbufer Nr.22",.main .buildingOrStructure,.yes⟩,"Schlüsselfertiges Wohnhaus",
    .newBuilding .yes,.yes,.workOnly⟩
def consumerAt (name : String) (atTime : Tick) : ConsumerDeclaration :=
  ⟨contract.id,contract.customer,⟨name,atTime,.yes⟩,.yes⟩
def consumer : ConsumerDeclaration := consumerAt "Vertragserklärung Stern E22" 85
def before (status : Evidence) : NotarialFile :=
  ⟨contract.id,contract.business,contract.customer,.proposedCourse consumer.made.name consumer.made.atTime,status⟩
def closed (status : Evidence) : NotarialFile :=
  ⟨contract.id,contract.business,contract.customer,.conclusion contract.atTime,status⟩
def text : Form.DeclarationFacts := {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes }
def freelyWritten : IndividualNotice := {
  clearlyDesigned := .yes, rightsClearInTheSelectedMedium := .yes,
  explainsRightToWithdraw := .yes, explainsStatementToBuilderAndNoReasons := .yes,
  statesAddresseeName := .yes, statesAddressForService := .yes, statesPhoneNumber := .yes,
  fax := ⟨.no,.no⟩,email := ⟨.yes,.yes⟩,
  explainsDurationAndStart := .yes, explainsTimelyDispatch := .yes,
  explainsValueCompensationWhenReturnImpossible := .yes
}
def properOfficial : ModelNotice := ⟨.yes,.yes⟩
def notice (id : String) (received : Tick) (content : NoticeContent) : NoticeFile :=
  ⟨contract.id,id,contract.business,contract.customer,
    some (.assessed ⟨id,contract.customer,⟨49,received,.yes,.yes⟩,.yes⟩),text,content⟩
def modelFile : NoticeFile := notice "Widerrufsbelehrung E22" 60 (.model properOfficial)
def individualFile : NoticeFile := notice modelFile.id 60 (.individual freelyWritten)
def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
def applies (n : NoticeFile) : Guard := n.complies context consumer (before .no)

theorem actual_notarial_exception_requires_identity_role_and_timestamp :
    (rightAttaches context (closed .no)).established ∧
    (notarialException context (closed .yes)).established ∧
    (rightAttaches context (closed .yes)).established false ∧
    openGuard (rightAttaches context (closed .unknown)) ∧
    openGuard (rightAttaches context {closed .yes with occasion := .conclusion 95}) ∧
    openGuard (rightAttaches context {closed .yes with contract := "fremder Bauvertrag E25"}) ∧
    openGuard (rightAttaches context (before .yes)) ∧
    (rightAttaches {context with landComponent := .ownershipTransfer .yes} (closed .no)).established false ∧
    openGuard (rightAttaches {context with landComponent := .unknown} (closed .no)) :=
  by decide

theorem precontractual_and_actual_notarial_findings_do_different_work :
    (noticeOwed context consumer (before .no)).established ∧
    (noticeOwed {context with contract.concluded := .no} consumer (before .no)).established ∧
    (noticeOwed context consumer (before .yes)).established false ∧
    openGuard (noticeOwed context consumer (before .unknown)) ∧
    openGuard (noticeOwed context consumer (closed .yes)) ∧
    (noticeOwed {context with landComponent := .heritableBuildingRight .yes} consumer (before .no)).established false :=
  by decide

theorem actual_delivery_and_text_form_both_have_to_match_the_specific_consumer_act :
    (applies modelFile).established ∧
    (applies individualFile).established ∧
    (applies (notice modelFile.id 89 modelFile.content)).established false ∧
    openGuard (applies (notice modelFile.id 85 modelFile.content)) ∧
    disputed (applies (notice consumer.made.name 60 modelFile.content)) ∧
    (applies {modelFile with communicationForm.readable := .no}).established false ∧
    (applies {modelFile with consumer := "andere Person"}).established false ∧
    openGuard (applies {modelFile with access := none}) :=
  by decide

theorem statutory_contents_and_conditional_contact_details_keep_their_own_statuses :
    let missingValue := {freelyWritten with explainsValueCompensationWhenReturnImpossible := .no}
    (applies individualFile).established ∧
    (applies {individualFile with content := .individual {freelyWritten with statesPhoneNumber := .no}}).established false ∧
    (applies {individualFile with content := .individual {freelyWritten with email.statedCorrectly := .no}}).established false ∧
    openGuard (applies {individualFile with content := .individual {freelyWritten with fax.available := .unknown}}) ∧
    (applies {individualFile with content := .individual {freelyWritten with explainsTimelyDispatch := .no}}).established false ∧
    (applies {individualFile with content := .individual missingValue}).established false :=
  by decide

theorem correctly_filled_statutory_template_is_its_own_route :
    (applies modelFile).established ∧
    (applies {modelFile with content := .model {properOfficial with completedForThisContractAndAddressee := .no}}).established false ∧
    openGuard (applies {modelFile with content := .model {properOfficial with matchesAnnexTen := .unknown}}) ∧
    (applies {modelFile with content := .both freelyWritten {properOfficial with matchesAnnexTen := .no}}).established :=
  by decide

theorem actual_consumer_declaration_temporally_inconsistent_with_the_contract_is_disputed :
    let impossible := consumerAt consumer.made.name 120
    let record := {before .no with occasion := .proposedCourse impossible.made.name impossible.made.atTime}
    disputed (modelFile.complies context impossible record) ∧
    openGuard (modelFile.complies context impossible record) :=
  by decide

def preDeclaration : ConsumerConstructionContracts.Context :=
  {context with asOf := 75,contract.atTime := 50,contract.concluded := .no}
def notYetGiven : ConsumerDeclaration := {consumer with made.established := .no}

theorem nonnotarial_proposal_creates_prospective_duty_before_any_consumer_declaration :
    preDeclaration.proposalForBuilding.established ∧
    (noticeOwed preDeclaration notYetGiven (before .no)).established ∧
    (noticeOwed preDeclaration notYetGiven (before .yes)).established false ∧
    openGuard (noticeOwed preDeclaration notYetGiven (before .unknown)) ∧
    !(modelFile.complies preDeclaration notYetGiven (before .no)).established :=
  by decide

theorem contradictory_assessments_survive_an_independent_sufficient_template :
    let negative := {freelyWritten with explainsRightToWithdraw := .no}
    disputed (applies {modelFile with content := .both negative properOfficial}) ∧
    openGuard (applies {modelFile with content := .both negative properOfficial}) ∧
    (applies {modelFile with content := .both {} properOfficial}).established ∧
    (applies {modelFile with content := .both freelyWritten properOfficial}).established ∧
    disputed (applies {modelFile with content := .both {freelyWritten with email.statedCorrectly := .no} properOfficial}) ∧
    (applies {modelFile with content := .both {freelyWritten with fax.available := .unknown} properOfficial}).established ∧
    (applies {modelFile with content := .individual negative}).established false :=
  by decide

#print axioms actual_notarial_exception_requires_identity_role_and_timestamp
#print axioms precontractual_and_actual_notarial_findings_do_different_work
#print axioms actual_delivery_and_text_form_both_have_to_match_the_specific_consumer_act
#print axioms statutory_contents_and_conditional_contact_details_keep_their_own_statuses
#print axioms correctly_filled_statutory_template_is_its_own_route
#print axioms actual_consumer_declaration_temporally_inconsistent_with_the_contract_is_disputed
#print axioms nonnotarial_proposal_creates_prospective_duty_before_any_consumer_declaration
#print axioms contradictory_assessments_survive_an_independent_sufficient_template

end GermanLegalLean.BGB.ConstructionWithdrawalRevision
