import GermanLegalLean.Verification.IndependentInheritanceWaiverFormation

namespace GermanLegalLean.Verification.IndependentInheritanceWaiverCourt

open GermanLegalLean.BGB

open InheritanceWaiverFormation
open GermanLegalLean.Verification.IndependentInheritanceWaiverFormation (context other leftEvent normal ev capacity lackOfCapacity reviewed)
open AdultCareAppointment (Area CaseRef CaseEvent)
open AdultCareApprovalProcedure (CaretakerAtEvent CourtDecision DecisionDelivery ProcedureDeal)
open AdultCarePropertyAndEstateApprovals (SuccessionReview)
open AdultCareDutiesAndWishes (Matter)
open KinshipAndParentage (Event)

set_option maxRecDepth 23000
set_option maxHeartbeats 95000000

def court := "Betreuungsgericht West"
def guardian := "Ruth R."
def assignment : Area := .ordinary "Rechtliche Erbschaftsangelegenheiten"
def caretakerContext : CaseRef := ⟨"Betreuung im Verfahren BV10",context.testator,100⟩
def event (id actor recipient subject : String) (t : Tick) : CaseEvent :=
  ⟨caretakerContext.docket,context.testator,id,actor,recipient,subject,Event.known t,.yes⟩

def office : AdultCareAppointment.Scope.Facts :=
  let order : AdultCareAppointment.CourtOrder := {
    context := caretakerContext
    court := court
    holder := guardian
    reference := "Bestellung B82"
    issued := event "Erste Bestellung BA2" court "Gerichtsakte" "Bestellung B82" 11
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (event "Zugang Bestellung B20" court guardian "Bestellung B82" 19)}
  {order := order
   assignments := [⟨assignment,.yes,.no⟩]
   completeAssignmentList := .yes
   effectBasis := .ordinary ⟨{caretakerContext with asOf := 11},court,order.reference,order.issued.eventId,some 56,.yes⟩
   stillOperativeInThisCase := .yes}

def matter : Matter := ⟨office,assignment,"Zugeordneter Erbverzicht V31",other,.yes⟩
def deal : ProcedureDeal :=
  let performed : AdultCareAssetNotices.ActionOccurrence := ⟨event leftEvent guardian other matter.question 100,normal.contract.document⟩
  ⟨matter,⟨normal.contract.document,.performed performed,.yes⟩,leftEvent,other,.contract,context.asOf⟩
def classified (instrument : String := normal.contract.interest.label) : SuccessionReview :=
  ⟨matter,deal.transaction,instrument,.heirWaiverContract .statutoryInheritance .make .yes,.yes⟩
def role (t : Tick) : CaretakerAtEvent := ⟨deal.reference,guardian,some t,.yes⟩
def decision (pronounced notified final : Tick) : CourtDecision :=
  let id := "Genehmigung in genau diesem Geschäft Beschluss G99"
  {reference := deal.reference
   order := id
   direction := .approves
   issued := event "Erlass G14" court "Verfahrensakte" id pronounced
   declared := event "Bekanntgabe G62" court guardian id notified
   addressee := role notified
   becameFinal := event "Rechtskraft G86" court "Gerichtsakte" id final
   directionCertified := .yes}
def notice (j : CourtDecision) (t : Tick) : DecisionDelivery :=
  ⟨deal.reference,j.order,j.direction,event "Rechtlich zugeordnete Mitteilung M44" guardian other deal.transaction.id t,role t⟩
def approved (j : CourtDecision) (byTime : Tick) : AdultCareApprovalProcedure.ContractHistory :=
  {deal := deal
   requirement := .assessed deal.reference .inheritance .yes
   court := .documented j .yes
   delivery := .documented (notice j byTime) .yes
   demand := .absentAfterReview
   ended := .absentAfterReview
   personal := .absentAfterReview
   assertion := .absentAfterReview
   counterpartyKnewAtConclusion := .no
   retroactivityUnder184Abs1 := .yes}
def assembled (s : SuccessionReview) (h : AdultCareApprovalProcedure.ContractHistory) : Review :=
  let representative := Appearance.represented (.caretaker guardian s (.subsequent h))
  let base := normal.contract
  reviewed {base with
    testator.declaration.appearance := representative
    testator.declaration.capacity := capacity guardian 100 40
    testator.principal := lackOfCapacity context.testator 100}
def afterConclusion := approved (decision 185 190 205) 225

theorem the_1851_and_1856_bridge_accepts_exact_later_approval_and_requires_actual_communication :
    let r := assembled (classified normal.contract.interest.label) afterConclusion
    let noNotice := {afterConclusion with delivery := .absentAfterReview}
    let prematureNotice := approved (decision 185 190 205) 200
    let wrongRequirement := {afterConclusion with requirement := .assessed deal.reference .landAndVessel .yes}
    (classified normal.contract.interest.label).approvalRequired.established && afterConclusion.laterApproval.established &&
    (r.ordinaryWaiver .statutoryInheritance).established &&
    !(assembled (classified normal.contract.interest.label) noNotice).satisfiesFormAndPartyRequirements.established &&
    !(assembled (classified normal.contract.interest.label) prematureNotice).satisfiesFormAndPartyRequirements.established &&
    !(assembled (classified normal.contract.interest.label) wrongRequirement).satisfiesFormAndPartyRequirements.established := by
  decide +kernel

theorem an_exact_instrument_identifier_carries_the_same_approved_case_without_the_display_label :
    let s := classified normal.contract.document
    let r := assembled s afterConclusion
    s.approvalRequired.established && afterConclusion.laterApproval.established &&
    (r.ordinaryWaiver .statutoryInheritance).established &&
    (assembled (classified normal.contract.interest.label) afterConclusion).satisfiesFormAndPartyRequirements.established := by
  decide +kernel

theorem a_notice_before_conclusion_cannot_support_the_selected_later_approval_path :
    let h := approved (decision 108 112 117) 123
    let c := normal.contract
    let r := assembled (classified c.interest.label) h
    h.laterApproval.established && h.deal.actAt == 100 && c.concluding.atTime == 132 &&
    !(r.ordinaryWaiver .statutoryInheritance).established := by
  decide +kernel

#print axioms the_1851_and_1856_bridge_accepts_exact_later_approval_and_requires_actual_communication
#print axioms an_exact_instrument_identifier_carries_the_same_approved_case_without_the_display_label
#print axioms a_notice_before_conclusion_cannot_support_the_selected_later_approval_path

end GermanLegalLean.Verification.IndependentInheritanceWaiverCourt
