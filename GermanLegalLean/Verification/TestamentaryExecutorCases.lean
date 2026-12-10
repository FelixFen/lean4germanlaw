import GermanLegalLean.Statutes.BGB.TestamentaryExecutorAppointment

open GermanLegalLean GermanLegalLean.BGB
open TestamentaryExecutorAppointment
open InheritanceAcceptance (Observed)

namespace GermanLegalLean.Verification.TestamentaryExecutorCases

private def c : TestamentaryExecutorAppointment.Context :=
  ⟨⟨⟨"Fall V12","Unabhängige Zustands- und Zugangsfälle",123,.yes⟩,"Verfügung S22","Julia",Observed.at 9⟩,
    "Nachlass P5","Abschnitt E7",38,Observed.at 38,.yes,"Nachlassgericht B",.yes⟩
private def willNames : DirectAppointment := ⟨c,["Ayla","Emir"],.yes⟩
private def provedAcceptance : Acceptance := ⟨c.key,"Ayla","Amt L17",Observed.at 48,.yes⟩
private def away : ExecutorVacancy := ⟨c.key,"Ayla","Todesfall X3",Observed.at 70,.yes,.afterAcceptance provedAcceptance⟩
private def paper : Form.Facts := {declarations := .single {actualDocument := .yes,certifiedPaperSignature := .yes}}
private def auth : ThirdAuthority := ⟨c,"Gül",.yes⟩
private def atCourt : Declaration :=
  ⟨c.key,"Bestimmung Q3",auth.person,c.probateCourt,["Sirin"],Observed.at 64,Observed.at 80,.yes,.yes,paper⟩
private def courtTerm : ProbateDeadline :=
  ⟨c.key,auth.person,c.probateCourt,"Selin","Fristantrag F9","Beschluss K5",
   Observed.at 42,Observed.at 49,Observed.at 52,.yes,.yes,81⟩
private def delegated : ThirdDetermination := ⟨auth,atCourt,.ordered courtTerm,.yes,.unknown⟩
private def nomination : ExecutorNomination :=
  ⟨c,"Ayla",provedAcceptance,{atCourt with actor := "Ayla"},.successor,.yes,.yes,.yes,
   some ⟨c.key,"Ayla",provedAcceptance.appointment,Observed.at 71,.yes⟩⟩
private def courtOrder : CourtAppointment :=
  ⟨c,["Sirin"],"Beschluss N5",Observed.at 80,.yes,.yes⟩
private def hearings : HearingReview := ⟨c.key,courtOrder.order,["Karla"],.yes,
   [⟨c.key,courtOrder.order,"Karla",Observed.at 71,.yes,"Akte H1"⟩],.no,.no⟩

theorem direct_joint_appointment_and_replacement_after_acceptance :
    willNames.appoints.established = true ∧
    ({willNames with nominees := ["Ayla","Ayla"]}.appoints).established false = true ∧
    (ReplacementAppointment.appoints ⟨willNames,away,"Frieda",.yes⟩).established = true ∧
    (ReplacementAppointment.appoints ⟨willNames,{away with event := Observed.at 46},"Frieda",.yes⟩).established false = true := by decide

theorem valid_receipt_before_but_not_at_an_exclusive_deadline :
    delegated.effective.established = true ∧
    ({delegated with declaration := {atCourt with received := Observed.at 81}}.effective).established false = true ∧
    ({delegated with declaration := {atCourt with court := "Vormundschaftsgericht X"}}.effective).established false = true ∧
    ({delegated with declaration := {atCourt with formConfirmsThisExactDocument := .no}}.effective).established false = true := by decide

theorem award_after_issue_and_posthumous_delivery_are_distinct :
    nomination.effective.established = true ∧
    ({nomination with declaration := {nomination.declaration with made := Observed.at 73}}.effective).established false = true ∧
    ({nomination with declaration := {nomination.declaration with nominees := ["Ayla"]}}.effective).established false = true := by decide

theorem actual_predecision_hearing_is_distinct_from_the_rule_to_hear :
    courtOrder.appointed.established = true ∧
    ({courtOrder with testatorRequestedProbateCourtToAppoint := .no}.mayAppoint).established false = true ∧
    (hearings.shouldHear courtOrder).established = true ∧
    (hearings.heardAllBefore courtOrder).established = true ∧
    ({hearings with disproportionateCostsWouldResult := .yes}.shouldHear courtOrder).established false = true ∧
    (hearings.heardAllBefore {courtOrder with issued := Observed.at 70}).established false = true := by decide

theorem known_ineffective_or_future_end_leaves_past_authority_intact :
    nomination.effective.established = true ∧
    ({nomination with recordedOfficeEnd := some ⟨c.key,"Ayla",provedAcceptance.appointment,
      Observed.at 60,.no⟩}.effective).established = true ∧
    ({nomination with recordedOfficeEnd := some ⟨c.key,"Ayla",provedAcceptance.appointment,
      Observed.at 152,.yes⟩}.effective).established = true := by decide

private def earlySelection : ThirdDetermination := {
  delegated with
  declaration := {atCourt with made := Observed.at 21,received := Observed.at 25}
  deadline := .noneInThisScope .yes
}

private def provedPredeath := {earlySelection with earlyDeclarationLegallyUsableAfterDeath := .yes}
private def isOpen (g : Guard) : Bool := !g.established && !g.established false

theorem predeath_actual_receipt_differs_from_an_operative_appointment :
    isOpen earlySelection.effective = true ∧
    (earlySelection.findings.find?
      (fun x => x.id == "2198-declaration-reached-the-correct-probate-court")).bind (·.eventAt) = some 25 ∧
    provedPredeath.effective.established = true ∧
    (provedPredeath.findings.find?
      (fun x => x.id == "2198-delegated-selection-was-validly-made")).bind (·.eventAt) = some 38 := by decide

private def laterDeadline : ProbateDeadline := {
  courtTerm with
  applied := Observed.at 93
  issued := Observed.at 137
  effectiveNotice := Observed.at 140
  firstExcluded := 165
}
private def noEligibleApplicant := {courtTerm with applicantLegallyInterestedInThisAppointment := .no}

theorem future_or_invalid_order_does_not_bar_valid_earlier_selection :
    ({delegated with deadline := .ordered laterDeadline}.effective).established = true ∧
    ({delegated with deadline := .ordered noEligibleApplicant}.effective).established = true ∧
    isOpen ({delegated with deadline := .incomplete noEligibleApplicant}.effective) = true ∧
    delegated.effective.established = true := by decide

private def secondHearing : Hearing := ⟨c.key,courtOrder.order,"Karla",Observed.at 74,.yes,"Akte H2"⟩
private def withTwoHearings : HearingReview := {hearings with hearings := hearings.hearings ++ [secondHearing]}

theorem separate_timely_hearings_support_the_branch_and_conflicting_files_remain_open :
    (hearings.heardAllBefore courtOrder).established = true ∧
    (withTwoHearings.heardAllBefore courtOrder).established = true ∧
    isOpen ({withTwoHearings with hearings := hearings.hearings ++
      [{secondHearing with record := "Akte H1"}]}.heardAllBefore courtOrder) = true := by decide


end GermanLegalLean.Verification.TestamentaryExecutorCases
