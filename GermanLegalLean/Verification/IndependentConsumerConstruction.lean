import GermanLegalLean.Statutes.BGB.ConsumerConstructionContracts
import GermanLegalLean.Statutes.BGB.ConsumerBuildingDescription

namespace GermanLegalLean.BGB.ConsumerConstructionRevision
open ConsumerConstructionContracts (Context FormFile)
open ConsumerBuildingDescription
open LeaseNoticeEvidence (Access)
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def incoming : ConsumerContractScope.Contract :=
  ⟨"Verbraucherbauprojekt S-17","R. Falk","Bauhaus Elbe GmbH",100,.yes,.yes,.given .yes,.given .yes,.yes⟩
def frame : ConsumerConstructionContracts.Context :=
  ⟨incoming,140,⟨"Einfamilienhaus Hafenstraße",.main .buildingOrStructure,.yes⟩,
    "Schlüsselfertiges neues Wohnhaus in der Hafenstraße",.newBuilding .yes,.yes,.workOnly⟩
def text : Form.DeclarationFacts := {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes }
def completedForm : FormFile := ⟨incoming.id,incoming.business,incoming.customer,frame.asOf,text,text,.yes⟩
def concreteDate (m : Month.Ordinal) (d : Day.Ordinal) : Deadlines.Date := (WorkContracts.Examples.day 2034 m d).day
def contractDay : Deadlines.Date := concreteDate 12 15
def oldQuotedDay : Deadlines.Date := concreteDate 12 5

def gapOnly (g : Guard) : Bool := !g.established && !g.established false
def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def fullFacts : List Entry :=
  let core : List Item :=
    [.overview,.natureAndScope,.buildingData,.roomAreas,.views,.plans,.sections,.mainTrades,.quality]
  let conditional : List Item :=
    [.buildingType,.constructionMethod,.planning,.constructionManagement,.groundwork,.setup,.stage,
     .energy,.fire,.sound,.buildingPhysics,.interior,.equipment,.sanitary,.fittings,.electric,
     .installation,.informationTechnology,.outside]
  core.map (fun item => ⟨item,.yes,.yes⟩) ++ conditional.map (fun item => ⟨item,.no,.no⟩)
def updateItem (description : Description) (id : Item) (applies provided : Evidence) : Description :=
  {description with content := description.content.map fun line =>
    if line.item == id then ⟨id,applies,provided⟩ else line}
def document (label : String) (sent received : Tick) : Description :=
  ⟨incoming.id,label,incoming.business,incoming.customer,
    some (.assessed ⟨label,incoming.customer,⟨sent,received,.yes,.yes⟩,.yes⟩),
    text,.yes,fullFacts,.bindingCompletion oldQuotedDay .yes,.yes⟩
def early : Description := document "Baubeschreibung S-17 v3" 51 55
def sameTime : Description := document early.docId 82 85
def late : Description := document early.docId 86 90
def attachedAtConclusion : Description := document early.docId 96 100
def afterContract : Description := document early.docId 103 105
def consumerAct (identifier : String) (mark : Tick) : ConsumerDeclaration :=
  ⟨incoming.id,incoming.customer,⟨identifier,mark,.yes⟩,.yes⟩
def consumer : ConsumerDeclaration := consumerAct "Vertragserklärung Falk S-17" 85
def noContract : ConsumerConstructionContracts.Context := {frame with contract.concluded := .no}
def architect : EssentialPlanning := .byAgent incoming.id "Planerin T. Linde" incoming.customer .yes .yes
def term : WorkTerm := ⟨incoming.id,early.docId,"Bodenbelag im Treppenhaus",.yes,.yes,.no⟩
def inconsistentDescription : InterpretationReview :=
  ⟨incoming.id,early.docId,term.id,.precontractual,.yes,.no,.yes,.yes,.yes⟩
def ongoingSchedule : ContractSchedule := ⟨incoming.id,.noneAfterReview,.yes⟩

theorem consumer_construction_covers_specific_whole_building_and_substantial_conversion :
    frame.qualifies.established ∧ frame.chapterApplies.established ∧
    ({frame with workKind := .newBuilding .no}.qualifies).established false ∧
    gapOnly ({frame with workKind := .conversion .unknown}.qualifies) ∧
    ({frame with workKind := .conversion .yes}.qualifies).established ∧
    ({frame with project.relation := .main .outdoorFacility}.qualifies).established false ∧
    ({frame with contract.customerStatus := .given .no}.qualifies).established false :=
  by decide

theorem qualification_and_text_form_of_both_declarations_are_distinct :
    frame.textFormRequired.established ∧ (completedForm.textFormMet frame).established ∧
    ({completedForm with madeByConsumer.personallyAddressed := .no}.needsConsequenceCheck frame).established ∧
    ({completedForm with madeByBuilder.declarantNamed := .no}.textFormMet frame).established false ∧
    gapOnly ({completedForm with madeByConsumer.unchangedReproduction := .unknown}.textFormMet frame) ∧
    ({completedForm with assessedAt := 139}.textFormMet frame).established false :=
  by decide

theorem information_duty_and_receipt_precede_consumer_act_even_without_conclusion :
    (mustDisclose noContract (.notByConsumerSide incoming.id)).established ∧
    (early.disclosedOnTime consumer noContract (.notByConsumerSide incoming.id) .yes).established ∧
    (late.disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .yes).established false ∧
    gapOnly (sameTime.disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .yes) ∧
    gapOnly (early.disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .unknown) ∧
    ({early with textForm.sufficientlyAccessibleRetention := .no}.disclosedOnTime consumer
      frame (.notByConsumerSide incoming.id) .yes).established false ∧
    ({early with receiver := "andere Kundin"}.disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .yes).established false :=
  by decide

def verifiedDelivery : Receipt.Case := {
  id := "Zugangsdossier Verbraucherbauunterlage S17"
  description := "Die benannte Verbraucherin erhielt die konkrete Datei."
  declaration := early.docId
  addressee := incoming.customer
  madeAt := 51
  asOf := frame.asOf
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨55,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

def withReceipt (file : Receipt.Case) : Description := {early with access := some (.fromReceipt file)}

theorem direct_receipt_proof_keeps_document_addressee_and_history :
    ((withReceipt verifiedDelivery).disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .yes).established ∧
    gapOnly ((withReceipt {verifiedDelivery with declaration := "Baubeschreibung S-17 v2"}).disclosedOnTime
      consumer frame (.notByConsumerSide incoming.id) .yes) ∧
    gapOnly ((withReceipt {verifiedDelivery with countermandHistoryClosed := .unknown}).disclosedOnTime
      consumer frame (.notByConsumerSide incoming.id) .yes) :=
  by decide

theorem verified_own_or_authorized_planner_with_essential_work_excuses_information :
    ((.byConsumer incoming.id incoming.customer .yes : EssentialPlanning).qualified frame).established ∧
    (architect.qualified frame).established ∧
    (mustDisclose frame architect).established false ∧
    (mustDisclose frame (.byAgent incoming.id "Planerin T. Linde" incoming.customer .no .yes)).established ∧
    gapOnly (mustDisclose frame (.byAgent incoming.id "Planerin T. Linde" incoming.customer .unknown .yes)) ∧
    (mustDisclose frame (.byConsumer incoming.id incoming.customer .no)).established :=
  by decide

theorem mandatory_and_conditional_contents_keep_clear_features_distinct :
    early.complete.established ∧
    ((updateItem early .overview .no .no).complete).established false ∧
    ((updateItem early .mainTrades .yes .no).complete).established false ∧
    ((updateItem early .interior .yes .no).complete).established false ∧
    gapOnly ((updateItem early .interior .unknown .no).complete) ∧
    ((updateItem early .interior .unknown .yes).complete).established ∧
    ({early with essentialFeaturesClear := .no}.complete).established false ∧
    contested ({early with content := early.content ++ [Entry.mk .quality .yes .no]}.complete) :=
  by decide

theorem fallback_for_description_and_for_contract_use_different_time_questions :
    let duration : Schedule := .duration (.months 10) .yes
    (duration.disclosureTime .no).established ∧
    (duration.disclosureTime .yes).established false ∧
    gapOnly (duration.disclosureTime .unknown) ∧
    ({ongoingSchedule with declared := duration}.fulfilled frame).established false ∧
    ({ongoingSchedule with declared := duration,completionDateCouldBeSpecifiedAtConclusion := .no}.fulfilled frame).established ∧
    gapOnly ({ongoingSchedule with declared := duration,completionDateCouldBeSpecifiedAtConclusion := .unknown}.fulfilled frame) ∧
    ((Schedule.duration (.months 0) .yes).disclosureTime .no).established false :=
  by decide

theorem only_precontract_substantive_term_enters_contract_absent_express_change :
    (term.incorporated early frame).established ∧
    (term.incorporated late frame).established ∧
    (term.incorporated afterContract frame).established false ∧
    (term.incorporated early noContract).established false ∧
    ({term with expressOtherAgreement := .yes}.incorporated early frame).established false ∧
    gapOnly ({term with expressOtherAgreement := .unknown}.incorporated early frame) ∧
    ({term with description := "Baubeschreibung S-17 v2"}.incorporated early frame).established false ∧
    ({term with relatesToExecution := .no}.incorporated early frame).established false :=
  by decide

theorem existing_incomplete_document_with_residual_doubt_and_attached_agreement :
    (inconsistentDescription.required early frame).established ∧
    (inconsistentDescription.doubtAgainstContractor early frame).established ∧
    ({inconsistentDescription with basis := .contractual .yes}.doubtAgainstContractor attachedAtConclusion frame).established ∧
    ({inconsistentDescription with basis := .contractual .no}.required attachedAtConclusion frame).established false ∧
    ({inconsistentDescription with comfortAndQualityInOtherSpecificationsConsidered := .no}.doubtAgainstContractor
      early frame).established false ∧
    ({inconsistentDescription with doubtAboutContractorsPerformanceRemains := .no}.doubtAgainstContractor
      early frame).established false ∧
    gapOnly ({inconsistentDescription with allAccompanyingCircumstancesConsidered := .unknown}.doubtAgainstContractor
      early frame) :=
  by decide

theorem prior_bound_schedule_fills_real_absence_and_respects_project :
    (ongoingSchedule.fromDescription frame early).established ∧
    ({ongoingSchedule with declared := .bindingCompletion contractDay .yes}.fromDescription frame early).established false ∧
    (ongoingSchedule.fromDescription frame {early with schedule := .noneAfterReview}).established false ∧
    (ongoingSchedule.fromDescription frame afterContract).established false ∧
    gapOnly ({ongoingSchedule with declared := .unknown}.fromDescription frame early) :=
  by decide

theorem developer_scope_excludes_incorporation_of_work_term_only :
    let ownership := {frame with landComponent := .ownershipTransfer .yes}
    let buildingRight := {frame with landComponent := .heritableBuildingRight .yes}
    let separate := {frame with landComponent := .ownershipTransfer .no}
    let unknown := {frame with landComponent := .unknown}
    (term.incorporated early ownership).established false ∧
    (term.incorporated early buildingRight).established false ∧
    (term.incorporated early separate).established ∧
    gapOnly (term.incorporated early unknown) ∧
    (mustDisclose ownership (.notByConsumerSide incoming.id)).established ∧
    (inconsistentDescription.doubtAgainstContractor early ownership).established ∧
    (ongoingSchedule.fromDescription ownership early).established :=
  by decide

theorem earlier_document_and_later_consumer_declaration_need_distinct_compatible_ids :
    (early.disclosedOnTime consumer frame (.notByConsumerSide incoming.id) .yes).established ∧
    contested (early.disclosedOnTime (consumerAct early.docId 85) frame (.notByConsumerSide incoming.id) .yes) ∧
    gapOnly (early.disclosedOnTime (consumerAct early.docId 85) frame (.notByConsumerSide incoming.id) .yes) :=
  by decide

theorem chronology_of_declaration_after_conclusion_is_disputed_but_no_conclusion_is_separate :
    let eventually := consumerAct consumer.made.name 120
    contested (late.disclosedOnTime eventually frame (.notByConsumerSide incoming.id) .yes) ∧
    gapOnly (late.disclosedOnTime eventually frame (.notByConsumerSide incoming.id) .yes) ∧
    (late.disclosedOnTime eventually noContract (.notByConsumerSide incoming.id) .yes).established ∧
    (late.disclosedOnTime (consumerAct consumer.made.name 100) frame (.notByConsumerSide incoming.id) .yes).established :=
  by decide

theorem planning_for_some_other_consumer_is_neither_proof_nor_disproof_for_this_project :
    gapOnly (mustDisclose frame (.byAgent incoming.id "Planerin T. Linde" "absolut fremde Kundin" .yes .yes)) ∧
    gapOnly (mustDisclose frame (.byConsumer incoming.id "absolut fremde Kundin" .yes)) ∧
    gapOnly (mustDisclose frame (.byAgent "Freizeitbadvertrag S-21" "Planerin T. Linde" incoming.customer .yes .yes)) ∧
    gapOnly (mustDisclose frame (.notByConsumerSide "Freizeitbadvertrag S-21")) ∧
    (mustDisclose frame (.notByConsumerSide incoming.id)).established :=
  by decide

theorem otherwise_ineffective_transaction_does_not_acquire_enforceable_incorporated_terms :
    let ineffective := {frame with contract.otherwiseEffective := .no}
    let uncertain := {frame with contract.otherwiseEffective := .unknown}
    (term.incorporated early ineffective).established false ∧
    (ongoingSchedule.fromDescription ineffective early).established false ∧
    gapOnly (term.incorporated early uncertain) ∧
    gapOnly (ongoingSchedule.fromDescription uncertain early) ∧
    ineffective.textFormRequired.established ∧
    (mustDisclose ineffective (.notByConsumerSide incoming.id)).established :=
  by decide

#print axioms consumer_construction_covers_specific_whole_building_and_substantial_conversion
#print axioms qualification_and_text_form_of_both_declarations_are_distinct
#print axioms information_duty_and_receipt_precede_consumer_act_even_without_conclusion
#print axioms direct_receipt_proof_keeps_document_addressee_and_history
#print axioms verified_own_or_authorized_planner_with_essential_work_excuses_information
#print axioms mandatory_and_conditional_contents_keep_clear_features_distinct
#print axioms fallback_for_description_and_for_contract_use_different_time_questions
#print axioms only_precontract_substantive_term_enters_contract_absent_express_change
#print axioms existing_incomplete_document_with_residual_doubt_and_attached_agreement
#print axioms prior_bound_schedule_fills_real_absence_and_respects_project
#print axioms developer_scope_excludes_incorporation_of_work_term_only
#print axioms earlier_document_and_later_consumer_declaration_need_distinct_compatible_ids
#print axioms chronology_of_declaration_after_conclusion_is_disputed_but_no_conclusion_is_separate
#print axioms planning_for_some_other_consumer_is_neither_proof_nor_disproof_for_this_project
#print axioms otherwise_ineffective_transaction_does_not_acquire_enforceable_incorporated_terms

end GermanLegalLean.BGB.ConsumerConstructionRevision
