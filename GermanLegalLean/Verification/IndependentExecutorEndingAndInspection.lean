import GermanLegalLean.Statutes.BGB.TestamentaryExecutorOfficeEnding
import GermanLegalLean.Statutes.BGB.TestamentaryExecutorCourtSupervision

namespace GermanLegalLean.BGB.IndependentExecutor2225to2228

open TestamentaryExecutorAppointment (Acceptance)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorOfficeEnding TestamentaryExecutorCourtSupervision
open InheritanceAcceptance (Observed)

set_option maxRecDepth 48000
set_option maxHeartbeats 42000000

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def context : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Akte K190","Nachlass Anger",301,.yes⟩,"Verfügung D91","Lutz Anger",Observed.at 8⟩,
   "Nachlass N85","Geschäftsanordnung D7",39,Observed.at 39,.yes,"Nachlassgericht Oker",.yes⟩

private def accepted : Acceptance := ⟨context.key,"Anni Kohl","Testamentsvollstreckung R11",Observed.at 52,.yes⟩
private def active : OfficeState := ⟨context,accepted,251,.yes⟩
private def ended : OfficeState := {active with stillHoldsThisOfficeAtTime := .no}

private def death : AutomaticEnd := ⟨active.ref,accepted.person,⟨"Todesnachweis T32",165,.yes⟩,.yes,.death .yes⟩
private def temporaryCondition : PersonFacts := ⟨some 61,.yes,.yes,.yes,.no,.yes⟩
private def healthy : PersonFacts := ⟨some 61,.no,.no,.no,.no,.no⟩

theorem death_ends_only_the_identified_formerly_effective_appointment :
    (death.uponDeath ended).established ∧
    (death.uponDeath {active with stillHoldsThisOfficeAtTime := .unknown}).established ∧
    opened (death.uponDeath active) ∧ disputed (death.uponDeath active) ∧
    refuted ({death with subject := "Andere Person"}.uponDeath ended) ∧
    refuted ({death with event.atTime := 52-1}.uponDeath ended) ∧
    refuted ({death with event.atTime := 270}.uponDeath ended) ∧
    opened ({death with event.atTime := 52}.uponDeath ended) ∧
    opened ({death with event.established := .unknown}.uponDeath ended) :=
  by decide +kernel

theorem subsequent_financial_care_and_durable_incapacity_are_distinguished_from_a_temporary_condition :
    let eligible := {death with cause := .section2201 healthy .no .yes}
    let incapacitated := {death with cause := .section2201 {temporaryCondition with transientByNature := .no} .no .yes}
    let impairedTemporarily := {death with cause := .section2201 temporaryCondition .no .yes}
    let financialCare := {death with cause := .section2201 healthy .yes .yes}
    let tooEarly := {death with cause := .section2201 healthy .yes .no}
    refuted (eligible.uponImpediment ended) ∧ (incapacitated.uponImpediment ended).established ∧
    refuted (impairedTemporarily.uponImpediment ended) ∧ (financialCare.uponImpediment ended).established ∧
    refuted (tooEarly.uponImpediment ended) ∧
    opened ({death with cause := .section2201 healthy .unknown .yes}.uponImpediment ended) :=
  by decide +kernel

private def power : TerminationPower := ⟨active.ref,accepted.person,121,.yes,.no,.no⟩
private def resignation : Resignation :=
  ⟨power,"Amtskündigung R52",accepted.person,context.probateCourt,⟨118,121,.yes,.yes⟩,.yes⟩

theorem a_resignation_requires_actual_legal_receipt_by_the_competent_probate_court :
    (power.mayTerminate ended).established ∧
    (resignation.ends ended).established ∧
    refuted ({resignation with court := "Erbe statt Nachlassgericht"}.ends ended) ∧
    refuted ({resignation with submitted.access := .no}.ends ended) ∧
    opened ({resignation with submitted.access := .unknown}.ends ended) ∧
    refuted (resignation.ends {ended with atTime := 119}) ∧
    opened (resignation.ends active) ∧ disputed (resignation.ends active) :=
  by decide +kernel

theorem a_resignation_cannot_be_given_before_the_executor_has_taken_office :
    let beforeOffice := {resignation with submitted.madeAt := 49}
    let beforeFall := {resignation with submitted.madeAt := 28}
    accepted.accepted.time = some 52 ∧ beforeOffice.submitted.madeAt < 52 ∧ 52 < beforeOffice.submitted.time ∧
    !(beforeOffice.ends ended).established ∧ !(beforeFall.ends ended).established ∧
    opened ({resignation with submitted.madeAt := 52}.ends ended) ∧
    ({resignation with submitted.madeAt := 53}.ends ended).established := by decide +kernel

private def noCare : ResignationManner := ⟨active.ref,resignation.declaration,121,.no,.no⟩
private def loss : UntimelyDamage :=
  ⟨active.ref,resignation.declaration,⟨context.key,"Aleks Anger",.yes,.unknown⟩,⟨"Kosten K81",154,.yes⟩,.yes,.yes⟩

theorem manner_and_waiver_and_actual_loss_have_separate_roles :
    let waiver := {resignation with power.legallyWaivedOrdinaryTermination := .yes}
    let overrides := {waiver with power.importantGroundOverridesWaiver := .yes}
    let necessaryMoment := {noCare with importantGroundJustifiesThisTiming := .yes}
    (resignation.ends ended).established ∧ (noCare.unjustified resignation ended).established ∧
    (loss.owed resignation noCare ended).established ∧
    refuted ({loss with loss.atTime := 119}.owed resignation noCare ended) ∧
    opened ({loss with harmFromUntimelinessOfThisResignation := .unknown}.owed resignation noCare ended) ∧
    refuted (loss.owed resignation necessaryMoment ended) ∧
    refuted (waiver.ends ended) ∧ (overrides.ends ended).established ∧
    (overrides.power.despiteWaiver ended).established ∧ (necessaryMoment.permissible overrides ended).established :=
  by decide +kernel

private def petition : DismissalPetition :=
  ⟨active.ref,"Entlassungsakte P3",context.probateCourt,"Aleks Anger",⟨"Antrag A37",116,.yes⟩,.yes,.yes⟩
private def review : DismissalReview :=
  ⟨petition,⟨active.ref,petition.proceeding,126,.grossDutyBreach "Belegte grobe Nichtbeachtung der Amtsanordnung" .yes⟩,
    126,.yes⟩
private def order : DismissalOrder :=
  ⟨active.ref,petition.proceeding,context.probateCourt,petition.received.name,
    ⟨"Entlassungsbeschluss B1",126,.yes⟩,⟨"Wirksame Bekanntgabe B8",148,.yes⟩,.yes⟩

theorem the_statutory_grounds_and_request_enable_dismissal_without_showing_a_decision :
    (review.mayDismiss active).established ∧
    ({review with ground.kind := .inability "Zugewiesene Verwaltung" .yes}.mayDismiss active).established ∧
    ({review with ground.kind := .otherImportantGround "Gerichtlich relevanter Interessenkonflikt" .yes}.mayDismiss active).established ∧
    refuted ({review with ground.kind := .noneAfterReview}.mayDismiss active) ∧
    refuted ({review with petition.participatingInThisProceeding := .no}.mayDismiss active) ∧
    opened ({review with ground.kind := .unknown}.mayDismiss active) ∧
    !(review.findings active).any (fun f => f.id == "2227-effective-court-order-ended-this-executors-office" && f.supported) :=
  by decide +kernel

theorem the_office_is_ended_only_by_an_effective_court_order_concerning_the_appointment_and_petition :
    (order.ends review ended).established ∧
    refuted ({order with petition := "Antrag einer anderen Person"}.ends review ended) ∧
    refuted ({order with effective.atTime := 125}.ends review ended) ∧
    refuted ({order with effective.atTime := 271}.ends review ended) ∧
    disputed ({order with effective.name := order.issued.name}.ends review ended) ∧
    opened ({order with operativeOrderDismissesThisExecutor := .unknown}.ends review ended) ∧
    disputed (order.ends review active) :=
  by decide +kernel

theorem the_petition_and_effective_dismissal_have_different_event_identities :
    let repeated := {order with effective.name := petition.received.name}
    petition.received.name = repeated.effective.name ∧ petition.received.atTime < repeated.effective.atTime ∧
    opened (repeated.ends review ended) ∧ disputed (repeated.ends review ended) ∧
    !(review.findings ended (some repeated)).any (fun f =>
      f.id == "2227-effective-court-order-ended-this-executors-office" && f.supported) :=
  by decide +kernel

private def doc (kind : DeclarationKind := .resignationUnder2226) : FiledDeclaration :=
  ⟨context.key,"Amtsakte A14",kind,accepted.person,context.probateCourt,⟨110,114,.yes,.yes⟩,.yes⟩
private def interest : InspectionInterest := ⟨context.key,(doc).document,"Rosa Albrecht",active.atTime,.yes,.yes⟩
private def inspection : InspectionReview := ⟨doc,interest⟩
private def permitted : PermissionEvent := ⟨context.key,(doc).document,interest.applicant,context.probateCourt,
  ⟨"Gestattung G16",156,.yes⟩,.yes⟩

theorem right_of_inspection_is_limited_to_the_filed_catalogue_and_requires_credible_legal_interest :
    let catalogue : List DeclarationKind := [.designationByThirdPartyUnder2198,.appointmentByExecutorUnder2199,
      .acceptanceUnder2202,.refusalUnder2202,.resignationUnder2226]
    catalogue.all (fun kind => ({inspection with declaration := doc kind}.mustPermit ended).established) ∧
    refuted ({inspection with declaration.kind := .differentDocument}.mustPermit ended) ∧
    refuted ({inspection with declaration.filing.access := .no}.mustPermit ended) ∧
    refuted ({inspection with interest.document := "Andere Akte"}.mustPermit ended) ∧
    refuted ({inspection with interest.legallyRelevantInterest := .no}.mustPermit ended) ∧
    opened ({inspection with interest.crediblySubstantiated := .unknown}.mustPermit ended) :=
  by decide +kernel

theorem actual_inspection_permission_is_independent_from_the_substantive_right :
    (inspection.mustPermit ended).established ∧ (permitted.verified inspection ended).established ∧
    (permitted.verified {inspection with interest.legallyRelevantInterest := .no} ended).established ∧
    refuted ({permitted with document := "Anderes Dokument"}.verified inspection ended) ∧
    refuted ({permitted with applicant := "Eine andere Person"}.verified inspection ended) ∧
    refuted ({permitted with granted.atTime := 113}.verified inspection ended) :=
  by decide +kernel

theorem the_actual_permission_requires_an_identified_recipient_without_adding_the_substantive_right :
    let unnamed := {inspection with interest.applicant := ""}
    let undefinedPerson := {permitted with applicant := ""}
    refuted (unnamed.mustPermit ended) ∧
    !(undefinedPerson.verified unnamed ended).established ∧
    !(unnamed.findings ended (some undefinedPerson)).any (fun f =>
      f.id == "2228-the-specific-inspection-has-in-fact-been-permitted" && f.supported) ∧
    (permitted.verified {inspection with interest.crediblySubstantiated := .unknown} ended).established :=
  by decide +kernel

#print axioms death_ends_only_the_identified_formerly_effective_appointment
#print axioms subsequent_financial_care_and_durable_incapacity_are_distinguished_from_a_temporary_condition
#print axioms a_resignation_requires_actual_legal_receipt_by_the_competent_probate_court
#print axioms a_resignation_cannot_be_given_before_the_executor_has_taken_office
#print axioms manner_and_waiver_and_actual_loss_have_separate_roles
#print axioms the_statutory_grounds_and_request_enable_dismissal_without_showing_a_decision
#print axioms the_office_is_ended_only_by_an_effective_court_order_concerning_the_appointment_and_petition
#print axioms the_petition_and_effective_dismissal_have_different_event_identities
#print axioms right_of_inspection_is_limited_to_the_filed_catalogue_and_requires_credible_legal_interest
#print axioms actual_inspection_permission_is_independent_from_the_substantive_right
#print axioms the_actual_permission_requires_an_identified_recipient_without_adding_the_substantive_right

end GermanLegalLean.BGB.IndependentExecutor2225to2228
