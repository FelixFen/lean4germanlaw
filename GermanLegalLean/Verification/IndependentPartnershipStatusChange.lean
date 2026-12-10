import GermanLegalLean.Statutes.BGB.PartnershipStatusChange

namespace GermanLegalLean.Verification.IndependentPartnershipStatusChange

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat PartnershipRegistration PartnershipStatusChange
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Time

set_option maxRecDepth 15500
set_option maxHeartbeats 95000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Sonnenwinkel Transport OHG", "Rechtsidentischer ursprünglicher Gesellschaftsvertrag X7"⟩
private def other : Ref := ⟨"Sonnenwinkel Transporte GbR", "Rechtlich eigenständige Vereinbarung Y2"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def foundation : Formation :=
  ⟨r,e "Tatsächlich wirksamer Gesellschaftsvertrag" 90,["Herta","Ellen"],"Gemeinsam organisierter Verkehrsbetrieb",250,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Festgestellter gemeinsamer Wille" 94,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨foundation,.found (some will),.found none⟩
private def origin : Office := ⟨.commercial,"Registerabteilung Handelsregister AG West"⟩
private def target : Office := ⟨.society,"Registerabteilung Gesellschaftsregister AG Ost"⟩
private def wrongOffice : Office := ⟨.society,"Rechtlich fremdes AG Süd"⟩
private def receipt : Occurrence := e "Vollständig belegter Eingang des Statuswechselantrags bei Ausgangsgericht" 120
private def entry : Registration :=
  ⟨r,.commercial,origin.court,"HRA 247",e "Tatsächlich rechtmäßig gespeicherte alte Eintragung" 106,.yes,.found 250,.yes,.yes,.unknown⟩
private def filing : Filing := ⟨r,"Fortsetzung derselben OHG als GbR beantragt",origin.court,120,.found (some receipt)⟩
private def matter : Matter := ⟨c,filing,entry,.openCommercial,target,.civil,.yes,.yes,.unknown,.yes,.unknown,.yes⟩
private def staged (m : Matter) (office : Office) (name : String) (atTime : Tick) : Stage := ⟨m.key,office,e name atTime,.yes⟩
private def jan1 : PlainDate := ⟨2026,1,1,by decide⟩
private def jan2 : PlainDate := ⟨2026,1,2,by decide⟩
private def jan4 : PlainDate := ⟨2026,1,4,by decide⟩
private def dated (act : Occurrence) (day : PlainDate) : DatedAct := ⟨act.name,act.atTime,day,.yes⟩
private def markerAct : Stage := staged matter origin "Tatsächlicher Vermerk der vorgesehenen GbR" 140
private def mark : Marker := ⟨markerAct,.civil,.found (dated markerAct.act jan2),.yes,.unknown⟩
private def handed : Handover :=
  ⟨staged matter origin "Rechtswirksame Aktenabgabe an das Zielgericht" 150, markerAct.act.name,target,.yes,.yes,.unknown⟩
private def admission : Registration :=
  ⟨r,.society,target.court,"GsR 813",e "Wirksame Speicherung der in die GbR fortgesetzten Gesellschaft" 166,.yes,.found 250,.yes,.yes,.unknown⟩
private def oldData : OldEntryData := ⟨origin,"Sonnenwinkel Transport OHG",entry.number,.yes⟩
private def newRow : NewEntry :=
  ⟨matter.key,admission,.civil,.found (dated admission.entered jan4),.found (some oldData),.yes,.unknown,.unknown⟩
private def success : Procedure := ⟨matter,.found (some mark),.found (some handed),.found (some newRow),.found none,.found none,.found none⟩

theorem filing_marker_file_handover_and_final_entry_have_distinct_legal_acts_and_the_same_continuing_person :
    matter.filedAtOrigin.established ∧
    ({matter with filing := {filing with court := target.court}}.filedAtOrigin).established false ∧
    ({matter with lawfulFilingByAuthorizedApplicants := .no}.filedAtOrigin).established false ∧
    unresolved ({matter with lawfulFilingByAuthorizedApplicants := .unknown}.filedAtOrigin) ∧
    ({matter with continuationOfSameLegalPerson := .no}.filedAtOrigin).established false ∧
    (success.markerRecorded).established ∧ (success.handedOver).established ∧
    success.completed.established ∧ success.completionTime = some 166 ∧
    ({success with entered := .found (some {newRow with registration := {admission with ref := other}})}.completionTime).isNone :=
  by decide +kernel

private def contemporaneous := {success with entered := .found (some {newRow with day := .found (dated admission.entered jan2)})}
private def invalidDayOrder := {success with entered := .found (some {newRow with day := .found (dated admission.entered jan1)})}
private def unclearDay := {success with entered := .found (some {newRow with day := .unknown})}
private def historian : FollowUps := {postingReading := .dayAlreadyDocumented .yes}
private def textual : FollowUps := {}

theorem a_common_calendar_day_does_not_collapse_actual_sequence_or_the_separate_posting_interpretations :
    contemporaneous.sameDay.established ∧
    contemporaneous.warningOwed.established false ∧
    (textual.mustPostCompletion contemporaneous).established ∧
    (historian.mustPostCompletion contemporaneous).established false ∧
    (success.warningOwed).established ∧ success.warningIncluded.established ∧
    (historian.mustPostCompletion success).established ∧
    disputed invalidDayOrder.warningOwed ∧
    unresolved unclearDay.warningOwed :=
  by decide +kernel

private def negativeStage := staged matter target "Tatsächlicher ablehnender Beschluss des Zielregistergerichts" 167
private def pronouncedFinal := e "Rechtskraft der konkreten Ablehnung" 185
private def noFinal : Rejection := ⟨negativeStage,.found none,.no,.unknown,.unknown,.unknown⟩
private def final : Rejection := ⟨negativeStage,.found (some pronouncedFinal),.yes,.unknown,.unknown,.unknown⟩
private def stillOpen : Procedure := {success with entered := .found none, rejection := .found (some noFinal)}
private def refused : Procedure := {stillOpen with rejection := .found (some final)}
private def withdrawn : Procedure :=
  {success with
    entered := .found none
    withdrawal := .found (some ⟨staged matter origin "Belegt wirksame Rücknahme der eingegangenen Anmeldung" 160,.yes,.unknown⟩)}
private def refusalMessage : PartnershipStatusChange.Communication :=
  ⟨staged matter target "Tatsächliche Mitteilung der rechtskräftigen Ablehnung" 194,origin,pronouncedFinal.name,.yes,.unknown⟩
private def outgoing : FollowUps := {refusalNotice := .found (some refusalMessage)}
private def contradictedState := {success with rejection := .found (some final)}

theorem only_a_final_refusal_or_distinct_valid_withdrawal_opens_their_corresponding_removal_paths :
    stillOpen.removalAfterRejectionOwed.established false ∧
    refused.removalAfterRejectionOwed.established ∧
    withdrawn.removalAfterWithdrawalOwed.established ∧
    withdrawn.removalAfterRejectionOwed.established false ∧
    (outgoing.notifiedRefusal refused).established ∧
    (outgoing.notifiedRefusal stillOpen).established false ∧
    disputed contradictedState.completed :=
  by decide +kernel

private def continuedTrade := {matter with noContinuingTradeWithinSection1Abs2 := .no}
private def tradeUnclassified := {continuedTrade with noContinuingTradeWithinSection1Abs2 := .unknown}
private def refusedForTrade := {refused with matter := continuedTrade}

private def unclassifiedAtOrigin := {tradeUnclassified with noContinuingTradeWhenOriginExamined := .unknown}
private def knownAtOrigin := {continuedTrade with noContinuingTradeWhenOriginExamined := .no}

theorem an_actual_origin_filing_and_handover_remain_effective_for_target_refusal_duties_when_trade_persists :
    continuedTrade.filedAtOrigin.established ∧
    refusedForTrade.markerOwed.established ∧
    refusedForTrade.handedOver.established ∧
    refusedForTrade.removalAfterRejectionOwed.established ∧
    refusedForTrade.mustNotifyRefusal.established ∧
    ({success with matter := tradeUnclassified}.markerOwed).established ∧
    unresolved ({refused with matter := unclassifiedAtOrigin}.markerOwed) ∧
    ({refused with matter := unclassifiedAtOrigin}.mustNotifyRefusal).established ∧
    ({refused with matter := knownAtOrigin}.markerOwed).established false ∧
    ({refused with matter := knownAtOrigin}.removalAfterRejectionOwed).established :=
  by decide +kernel

private def sameEventMarker := {mark with stage := {markerAct with act := e receipt.name 140}}
private def doubled := {success with marker := .found (some sameEventMarker)}

theorem the_proved_receipt_and_marker_cannot_be_one_recorded_event_at_two_times :
    disputed doubled.markerRecorded :=
  by decide +kernel

private def earlyEntryAct := {admission with entered := e "Vor dem belegten Eingang des Verfahrens gespeicherte Eintragung" 145}
private def prematureEntry : NewEntry := {newRow with
  registration := earlyEntryAct
  day := .found (dated earlyEntryAct.entered jan4)}
private def premature : Procedure := {success with entered := .found (some prematureEntry)}

private def aliasedEntry := {admission with entered := e receipt.name 166}
private def copiedReceipt := {success with entered := .found (some {newRow with
  registration := aliasedEntry
  day := .found (dated aliasedEntry.entered jan4)})}

theorem the_application_receipt_and_target_entry_cannot_have_one_identifier_but_two_dates :
    disputed copiedReceipt.completed :=
  by decide +kernel

#print axioms the_application_receipt_and_target_entry_cannot_have_one_identifier_but_two_dates
private def message : PartnershipStatusChange.Communication :=
  ⟨staged matter target "Tatsächlich korrekte Bekanntgabe an altes Register" 190,origin,admission.entered.name,.yes,.unknown⟩
private def notice : CompletionNotice := ⟨message,jan4,admission.number⟩
private def rightNotice : FollowUps := {successNotice := .found (some notice)}
private def wrongNotice : FollowUps := {successNotice := .found (some {notice with message := {message with toOffice := wrongOffice}})}

theorem notification_is_for_the_exact_destination_entry_and_the_exact_departing_court :
    success.mustNotifyEntry.established ∧ (rightNotice.notifiedEntry success).established ∧
    (wrongNotice.notifiedEntry success).established false ∧ success.oldEntryDetailsIncluded.established :=
  by decide +kernel

theorem notice_cannot_be_based_on_a_purported_destination_entry_before_the_proved_actual_file_handover :
    premature.completed.established false ∧ premature.mustNotifyEntry.established false :=
  by decide +kernel

private def place : Location := ⟨"Hamburg",.germany⟩
private def seats : SeatReview := ⟨.found ⟨r,place,120,.yes⟩,.found none,.notEntered r .society 120 .yes⟩
private def memberList : Members := ⟨r,120,foundation.founders,.yes⟩
private def details (given : String) : NaturalPartnerFields := ⟨"Deich",given,.found ⟨1977,1,11,by decide⟩,place,.yes⟩
private def disclosure : Disclosure := ⟨r,filing.identity,.found "Sonnenwinkel GbR",.found place,
  .found ⟨"Registerstraße 7",place,.yes,.yes⟩,memberList,
  foundation.founders.map (fun name => ⟨name,.naturalPerson (details name)⟩),
  foundation.founders.map (fun name => ⟨name,"Gesamtvertretungsmacht",.yes⟩),.no⟩
private def assess : DetailsReview := ⟨disclosure,seats,.yes,.reviewedAsReplacedByDisclosureOfPreviousRegistration .yes⟩

theorem actual_previous_registration_does_not_allow_a_positive_negative_assurance :
    (assess.disclosed matter).established ∧ (success.incomingStandard assess).established ∧
    unresolved (success.incomingStandard {assess with negativeAssuranceInThisProceeding := .unresolved}) ∧
    disputed (success.incomingStandard {assess with
      filingDetails := {disclosure with assuranceNoPriorCommercialOrPartnershipRegistration := .yes}}) :=
  by decide +kernel

#print axioms filing_marker_file_handover_and_final_entry_have_distinct_legal_acts_and_the_same_continuing_person
#print axioms a_common_calendar_day_does_not_collapse_actual_sequence_or_the_separate_posting_interpretations
#print axioms only_a_final_refusal_or_distinct_valid_withdrawal_opens_their_corresponding_removal_paths
#print axioms an_actual_origin_filing_and_handover_remain_effective_for_target_refusal_duties_when_trade_persists
#print axioms the_proved_receipt_and_marker_cannot_be_one_recorded_event_at_two_times
#print axioms notification_is_for_the_exact_destination_entry_and_the_exact_departing_court
#print axioms notice_cannot_be_based_on_a_purported_destination_entry_before_the_proved_actual_file_handover
#print axioms actual_previous_registration_does_not_allow_a_positive_negative_assurance

end GermanLegalLean.Verification.IndependentPartnershipStatusChange
