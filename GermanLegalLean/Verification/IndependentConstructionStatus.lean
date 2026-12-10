import GermanLegalLean.Statutes.BGB.ConstructionStatusAssessment
import GermanLegalLean.Statutes.BGB.ConstructionFinalAccounts

open GermanLegalLean GermanLegalLean.BGB
open AvoidanceGrounds (Moment)
open ConstructionContractScope (WorkScope UpkeepImportance)
open ConstructionMortgageClaim (ConstructionBasis)
open ConstructionStatusAssessment
open ConstructionFinalAccounts
open Std.Time
open WorkAcceptance (Key Scope ActualAcceptance)
open WorkContracts (Review WorkRef)
open WorkRemuneration (Fee DownstreamPromise DownstreamEvent Acceleration SecurityRequirement)

namespace GermanLegalLean.Independent.ConstructionStatus

private def date (month : Month.Ordinal) (day : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2034 month day,seconds⟩
private def ref : WorkRef := ⟨"Bauvertrag F42","Havelwerk GmbH","Timur Lenz","Warenlager Nordhafen"⟩
private def review : Review := ⟨ref,date 7 14,.occurred (date 5 8),.yes,.yes,.yes⟩
private def key : Key := ⟨ref,.whole⟩
private def scope : Scope := ⟨review,.whole,.unknown⟩
private def work : WorkScope := ⟨ref,⟨"Warenlager am Nordhafen",.main .buildingOrStructure,.yes⟩,.creation,.yes⟩
private def upkeep : UpkeepImportance := ⟨ref,work.target.id,work.target.id,.no,.no,.no⟩
private def buildContract : ConstructionBasis := .building work upkeep
private def refused : RefusalOfAcceptance :=
  ⟨key,"Abnahmeverweigerung V84",ref.customer,ref.contractor,.occurred (date 5 15),["Schaden an Dachrinne"],.yes⟩
private def requested : Request := ⟨key,"Verlangen B83",refused.id,.occurred (date 5 17),.yes⟩
private def meeting : Appointment :=
  ⟨key,requested.id,"Besichtigungstermin B48",.occurred (date 5 23 28800),
    .setByContractor (.occurred (date 5 18)) .yes .yes,.yes⟩
private def accidental : AbsenceReason :=
  ⟨meeting.id,"Nicht zu vertretende Verhinderung",.no,.yes,.occurred (date 5 23 23500),.yes⟩
private def missing : Nonattendance := ⟨meeting,.yes,.noExcuseAfterReview .yes⟩
private def excused : Nonattendance := {missing with reasons := .examined accidental .yes}
private def oneParty : Assessment := .unilateral missing
private def filed : StatusDocument :=
  ⟨key,requested.id,"Zustand Z92",.occurred (date 5 23 30800),.found (date 5 23).day,.yes,.no,["Schaden an Dachrinne"],.yes⟩
private def joint : StatusDocument := {filed with customerSignature := .yes}
private def delivered : CopyDelivery := ⟨key,filed.id,.occurred (date 5 25),.yes⟩
private def omitted : OmittedDefect :=
  ⟨key,filed.id,"Offenkundige Beschädigung Innenwand",.occurred (date 5 14),.yes,.yes,.no,.no,.no⟩
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 34000000
set_option maxRecDepth 15000

theorem the_demand_for_cooperation_requires_refusal_giving_defects :
    (requested.cooperationOwed refused scope buildContract).established ∧
    (requested.cooperationOwed {refused with statedDefects := []} scope buildContract).established false ∧
    ({requested with refusal := "Fremde Verweigerung"}.cooperationOwed refused scope buildContract).established false ∧
    ({requested with received := .occurred (date 5 12)}.cooperationOwed refused scope buildContract).established false ∧
    undecided ({requested with received := .unknown}.cooperationOwed refused scope buildContract) := by decide

theorem sole_meeting_requires_proper_appointment_and_unexcused_absence :
    (missing.unilateralAllowed requested refused scope buildContract).established ∧
    (excused.unilateralAllowed requested refused scope buildContract).established false ∧
    ({missing with customerWasAbsent := .no}.unilateralAllowed requested refused scope buildContract).established false ∧
    undecided ({missing with reasons := .unknown}.unilateralAllowed requested refused scope buildContract) ∧
    ({missing with appointment.basis := .setByContractor (.occurred (date 5 24)) .yes .yes}.unilateralAllowed
      requested refused scope buildContract).established false ∧
    ({excused with reasons := .examined {accidental with timelyNoticeOfSameReason := .no} .yes}.unilateralAllowed
      requested refused scope buildContract).established := by decide

theorem date_can_be_missing_only_in_joint_document_and_copy_is_exactly_assigned :
    ((Assessment.joint .yes).effective {joint with dated := .unknown} requested refused scope buildContract).established ∧
    ((Assessment.joint .yes).effective filed requested refused scope buildContract).established false ∧
    (oneParty.effective filed requested refused scope buildContract).established ∧
    (oneParty.effective {filed with dated := .found (date 5 22).day} requested refused scope buildContract).established false ∧
    (delivered.provided missing filed requested refused scope buildContract).established ∧
    ({delivered with document := "Fremdes Protokoll"}.provided missing filed requested refused scope buildContract).established false ∧
    ({delivered with received := .occurred (date 5 22)}.provided missing filed requested refused scope buildContract).established false := by decide

theorem obvious_omission_grounds_distinct_rebuttable_presumptions :
    (omitted.presumed (.joint .yes) joint requested refused scope buildContract false).established ∧
    (omitted.presumed (.joint .yes) joint requested refused scope buildContract true).established ∧
    ({omitted with obvious := .no}.presumed (.joint .yes) joint requested refused scope buildContract false).established false ∧
    ({omitted with actuallySuppliedToCustomer := .no}.presumed (.joint .yes) joint requested refused scope buildContract true).established false ∧
    (omitted.presumed (.joint .yes) {joint with recordedDefects := [omitted.id]} requested refused scope
      buildContract false).established false ∧
    ({omitted with natureRulesOutCustomerCause := .yes}.presumed (.joint .yes) joint requested refused scope
      buildContract false).established false ∧
    ({omitted with contraryProofOnResponsibility := .yes}.presumed (.joint .yes) joint requested refused scope
      buildContract true).established false := by decide

-- Abs. 2 Satz 3 and BT-Drs. 18/8486, printed page 60:
-- the requirements for the copy are part of the statutory presumption route.
theorem one_party_presumptions_require_the_identified_copy_to_be_made_available :
    let unavailable := {delivered with received := .absent, madeAvailableToCustomer := .no}
    let later := {delivered with received := .occurred (date 7 15)}
    let foreign := {delivered with document := "Nicht vorgelegter Zustandsbefund"}
    (oneParty.effective filed requested refused scope buildContract).established ∧
    (omitted.presumed oneParty filed requested refused scope buildContract true (some unavailable)).established false ∧
    (omitted.presumed oneParty filed requested refused scope buildContract false (some unavailable)).established false ∧
    (omitted.presumed oneParty filed requested refused scope buildContract true (some later)).established false ∧
    (omitted.presumed oneParty filed requested refused scope buildContract true (some foreign)).established false ∧
    undecided (omitted.presumed oneParty filed requested refused scope buildContract true none) ∧
    (omitted.presumed oneParty filed requested refused scope buildContract true (some delivered)).established ∧
    (omitted.presumed oneParty filed requested refused scope buildContract false (some delivered)).established := by decide

private def fee : Fee := ⟨key,"Einheitspreisvergütung Q6",.yes,.unknown,.yes,.found 780000⟩
private def invoice : Invoice :=
  ⟨key,fee.id,"Schlussrechnung X83",ref.contractor,ref.customer,.occurred (date 6 1 20000),.yes,.yes,.yes⟩
private def calendar : InvoiceCalendar :=
  ⟨invoice.id,"Regensburg",.yes,[⟨(date 7 3).day,"Regensburg",.no⟩]⟩
private def invoiceReview : InvoiceReview := ⟨invoice,calendar,⟨invoice.id,[],.yes⟩⟩
private def unchecked : InvoiceReview := {invoiceReview with invoice.comprehensibleForTheCustomer := .no}
private def timelyObjection : Objection :=
  ⟨key,invoice.id,"Rüge Ladestunden G2",.occurred (date 7 3 86399),.yes,.yes⟩
private def actualAcceptance : ActualAcceptance := ⟨key,"Abnahme J21",ref.customer,.occurred (date 6 17 9217),.yes⟩
private def accepted : FeeGround := .accepted (.actual actualAcceptance)

theorem defined_deadline_and_positive_rebuttal_on_its_last_day :
    (calendar.firstAfterThirtyDays invoice).map (·.day) = some (date 7 4).day ∧
    (unchecked.deemed fee scope).established ∧
    ({unchecked with objections.objections := [timelyObjection]}.deemed fee scope).established false ∧
    ({unchecked with objections.objections := [{timelyObjection with received := .occurred (date 7 4)}]}.deemed fee scope).established ∧
    ({unchecked with objections.objections := [{timelyObjection with legallyRaisedAgainstVerifiability := .no}]}.deemed fee scope).established ∧
    undecided ({unchecked with calendar.holidays := []}.deemed fee scope) ∧
    undecided ({unchecked with objections.allThroughDeadlineEstablished := .unknown}.deemed fee scope) := by decide

theorem foreign_objection_and_uncertain_assignment_are_separate :
    let foreign := {timelyObjection with invoice := "Andere Schlussrechnung X99"}
    let unidentified := {timelyObjection with invoice := ""}
    let conflicting := {timelyObjection with key.part := .identified "Andere Werkleistung"}
    ({unchecked with objections.objections := [foreign]}.deemed fee scope).established ∧
    undecided ({unchecked with objections.objections := [unidentified]}.deemed fee scope) ∧
    undecided ({unchecked with objections.objections := [conflicting]}.deemed fee scope) := by decide

theorem direct_and_deemed_invoice_readiness_keep_separate_effective_dates :
    let directDespiteObjection := {invoiceReview with objections.objections := [timelyObjection]}
    ((constructionMaturity buildContract accepted directDespiteObjection fee scope).payableBy.map (·.day)) = some (date 6 17).day ∧
    ((constructionMaturity buildContract accepted unchecked fee scope).payableBy.map (·.day)) = some (date 7 4).day ∧
    (constructionMaturity buildContract accepted {unchecked with invoice.received := .absent} fee scope).guard.established false ∧
    undecided (constructionMaturity buildContract .unknown invoiceReview fee scope).guard := by decide

private def downstream : DownstreamPromise :=
  ⟨key,"Herstellungsversprechen T22",ref.customer,"Hafen Betriebs AG",.occurred (date 5 12),.yes⟩
private def partialThird : DownstreamEvent := ⟨key,downstream.id,.occurred (date 6 30),.yes,.yes,.yes,.found 180000⟩
private def matchingSecurity : WorkRemuneration.Security :=
  ⟨key,downstream.id,"Distanzauftrag M65","Erwiderte Sicherheit S80",.occurred (date 7 7),.yes,.yes⟩
private def security : SecurityRequirement :=
  ⟨key,downstream.id,.occurred (date 6 30),.found (some "Distanzauftrag M65"),.found (some matchingSecurity)⟩
private def immediate : FeeGround := .downstream downstream (.thirdPaid partialThird) security

theorem without_acceptance_the_subcontractor_gets_only_the_accelerated_portion :
    let withMeeting := constructionMaturity buildContract immediate unchecked fee scope
    let noCounterSecurity : FeeGround :=
      .downstream downstream (.thirdPaid partialThird) {security with equivalent := .found none}
    withMeeting.payableBy.map (·.day) = some (date 7 7).day ∧
    withMeeting.appliesToFeeCents = some 180000 ∧
    (constructionMaturity buildContract noCounterSecurity unchecked fee scope).guard.established false := by decide

#print axioms the_demand_for_cooperation_requires_refusal_giving_defects
#print axioms sole_meeting_requires_proper_appointment_and_unexcused_absence
#print axioms date_can_be_missing_only_in_joint_document_and_copy_is_exactly_assigned
#print axioms obvious_omission_grounds_distinct_rebuttable_presumptions
#print axioms one_party_presumptions_require_the_identified_copy_to_be_made_available
#print axioms defined_deadline_and_positive_rebuttal_on_its_last_day
#print axioms foreign_objection_and_uncertain_assignment_are_separate
#print axioms direct_and_deemed_invoice_readiness_keep_separate_effective_dates
#print axioms without_acceptance_the_subcontractor_gets_only_the_accelerated_portion

end GermanLegalLean.Independent.ConstructionStatus
