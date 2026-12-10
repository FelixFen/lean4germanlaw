import GermanLegalLean.Statutes.BGB.PackageTravelInformationCases
import GermanLegalLean.Statutes.BGB.PackageTravelSubstitutionCases

namespace GermanLegalLean.Independent.PackageTravelInformationAndTransfer

open GermanLegalLean.BGB
open PackageTravelContracts LinkedOnlineTravel PackageTravelInformation PackageTravelInformationContents
open PackageTravelSubstitution
open PackageTravelContractCases (trip tick event rider standard limits)
open LinkedOnlineTravelCases (firstService portal hotelTrader linked followUp)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

set_option maxRecDepth 11000
set_option maxHeartbeats 30000000

private def basis : PackageBasis := .ordinary rider standard limits
private def offer : Offer :=
  ⟨trip.id,rider.id,trip.traveller,rider.organiser,event "Reiseangebot F56" 40,.established basis,.yes,.no,.unknown⟩
private def declaration : TravellerDeclaration :=
  ⟨rider.id,trip.traveller,event "Versand Reiseerklärung F39" 180,.yes⟩
private def quality : PresentationQuality := ⟨.yes,.yes,.yes,.yes,.yes⟩
private def communication (o : Offer) (sender label : String) (t : Nat) : PackageTravelInformation.Communication :=
  ⟨o.contract,sender,trip.traveller,event label t,.yes,.unknown⟩
private def info := communication offer rider.organiser "Anforderungen G2 übermittelt" 167
private def contents : List (ItemEvidence Topic) := Topic.all.map (fun t => ⟨t,.yes,.yes⟩)
private def additions : List (ItemEvidence CopyTopic) := CopyTopic.all.map (fun t =>
  if t == .euOnlineDisputePlatform then ⟨t,.no,.unknown⟩ else ⟨t,.yes,.yes⟩)
private def notice : Notice := ⟨info,quality,.standardSheet .standard11 .yes,contents,.noRelevantChange .yes,.yes⟩
private def extra : AdditionalCharge := ⟨"Bettgebühr T5",info,quality,.exactAmount 700 .yes,.yes,.unknown,.organiser⟩
private def term : Term := ⟨"Direkter Bustransfer zum Hotel",.route,info,.yes,.no,.unknown,.organiser⟩
private def copy : ContractCopy := ⟨communication offer rider.organiser "Abschrift U9" 220,rider.concluded,
  .yes,.yes,quality,.paper .yes,⟨.yes,.no,.no⟩,contents,additions,.unknown⟩
private def digital : DurableDelivery := .other {
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def files : TravelFile := ⟨communication offer rider.organiser "Gutscheine U4" 410,.found (tick 900),.found (tick 700),
  .yes,.yes,.no,.yes⟩
private def link : PackageBasis := .linked linked limits
private def online : Offer := ⟨trip.id,firstService.id,trip.traveller,portal,event "Online-Angebot Q8" 370,.established link,.yes,.no,.unknown⟩
private def associated : Notice := {notice with
  original := communication online hotelTrader "Hotelbedingungen H3" 1100
  form := .standardSheet .linked13 .yes}
private def firstAck : TravellerDeclaration := ⟨firstService.id,trip.traveller,event "Erklärung Zugbuchung W4" 410,.yes⟩
private def hotelAck : TravellerDeclaration :=
  ⟨followUp.contract.id,trip.traveller,event "Erklärung Hotelbuchung D2" 1200,.yes⟩
private def completion : LinkCompletionNotice :=
  ⟨portal,hotelTrader,followUp.contract.id,event "Hotel meldet Abschluss M2" 87400,.yes⟩
private def answer := communication online portal "Veranstalter ergänzt V13" 87500
private def plan : TravelSchedule := ⟨rider.id,.found (tick 699800),.found (tick 95000),.yes⟩
private def substitute := "Miriam"
private def notify (issued received : Nat) : Access :=
  .assessed ⟨"Anmeldung Vertragsübernahme U8",rider.organiser,⟨tick issued,tick received,.yes,.yes⟩,.yes⟩
private def substitution (issued received : Nat) : Declaration :=
  ⟨rider.id,trip.traveller,substitute,rider.organiser,event "Anmeldung Vertragsübernahme U8" issued,
    some (notify issued received),.paper .yes,.yes,.yes,.yes,.unknown,.unknown,{}⟩
private def substitutionRequirements : Requirements := ⟨rider.id,substitute,.yes⟩
private def entry : Entry :=
  ⟨substitution 400 412,plan,substitutionRequirements,.absentAfterReview .yes,.found (tick 425),.yes⟩
private def objection : Objection :=
  ⟨rider.id,rider.organiser,trip.traveller,substitute,entry.declaration.issued.name,event "Schreiben des Veranstalters F6" 420,.yes⟩
private def expenses : SubstitutionCost := ⟨rider.id,entry.declaration.issued.name,"Mehrkosten für Ersatzticket",
  event "Beleg für tatsächliche Aufwendungen B4" 500,.found 2400,.found 1750,.yes,.yes⟩
private def costProof : CostProof := ⟨rider.id,entry.declaration.issued.name,rider.organiser,trip.traveller,
  event "Mehrkostennachweis erhalten" 650,.found 2400,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem organiser_and_mediator_before_declaration_duties_and_proof_burden_are_distinct :
    (Notice.owed offer trip).established ∧
    (notice.fulfilled offer trip declaration).established ∧
    (notice.alsoSatisfiesMediator offer trip declaration "Unabhängiges Reisebüro" .yes).established ∧
    ({notice with original.receipt := event "Konditionen nach Erklärung" 190}.fulfilled offer trip declaration).established false ∧
    (proofBurden offer trip rider.organiser).established ∧
    (proofBurden offer trip "Unabhängiges Reisebüro").established false ∧
    openGuard ({notice with information := []}.fulfilled offer trip declaration) := by
  decide

theorem additional_costs_and_only_selected_terms_need_the_matching_disclosure :
    (extra.canBurdenTraveller offer trip declaration).established ∧
    ({extra with basis := .typeOfCost "Mehrkosten der gewünschten Sonderunterkunft" .yes .yes}.canBurdenTraveller offer trip
      declaration).established ∧
    ({extra with actuallyCoversThisFee := .no}.canBurdenTraveller offer trip declaration).established false ∧
    ({extra with basis := .typeOfCost "Pauschale" .no .yes}.canBurdenTraveller offer trip declaration).established false ∧
    (term.incorporated offer trip declaration basis).established ∧
    ({term with topic := .passportsAndHealth}.incorporated offer trip declaration basis).established false ∧
    ({term with expressAgreementOtherwiseForThisTerm := .yes}.incorporated offer trip declaration basis).established false := by
  decide

theorem paper_entitlement_documents_and_previous_valid_times_have_different_effects :
    (copy.fulfilled offer basis trip).established ∧
    ({copy with medium := digital}.fulfilled offer basis trip).established false ∧
    ({copy with medium := digital,paper := ⟨.no,.yes,.yes⟩}.fulfilled offer basis trip).established ∧
    (files.fulfilled offer basis trip).established ∧
    ({files with containsAllRequiredDocuments := .no}.fulfilled offer basis trip).established false ∧
    (files.timesCovered offer basis trip).established ∧
    ({files with timingInformationAlreadyInEarlierQualifyingNoticeAndUnchanged := .no}.timesCovered offer basis trip).established false := by
  decide

theorem recognised_safe_day_is_inclusive_and_otherwise_reasonable_time_must_precede_departure :
    ((substitution 400 95000).alwaysTimely basis plan trip).established ∧
    ((substitution 400 95001).alwaysTimely basis plan trip).established false ∧
    openGuard ((substitution 400 95001).timely basis plan trip) ∧
    ({substitution 400 95001 with legallyReasonableIfUnderSevenDays := .yes}.timely basis plan trip).established ∧
    ({substitution 400 95001 with medium := .absent}.timely basis plan trip).established false ∧
    ({substitution 400 95001 with recipient := "Unzuständiger Dritter"}.timely basis plan trip).established false ∧
    ({substitution 400 699800 with legallyReasonableIfUnderSevenDays := .yes}.timely basis plan
      {trip with asOf := tick 710000}).established false := by
  decide

theorem right_to_object_actual_objection_and_binding_participation_are_independent :
    (entry.operative basis trip).established ∧
    ({entry with objections := .recorded objection .yes}.operative basis trip).established ∧
    ({entry with requirements.meetsContractualRequirements := .no,objections := .recorded objection .yes}.operative basis trip).established false ∧
    openGuard ({entry with requirements.meetsContractualRequirements := .no,objections := .unknown}.operative basis trip) ∧
    ({entry with declaration.participantAcceptanceOtherwiseLegallyEffective := .no}.operative basis trip).established false := by
  decide

theorem the_actual_maximum_recoverable_cost_and_the_organisers_proof_have_separate_guards :
    (entry.jointlyLiableForPrice basis trip).established ∧
    (expenses.maximumCents entry basis trip) = some 1750 ∧
    ({expenses with legallyReasonableCents := .found 2700}.maximumCents entry basis trip) = some 2400 ∧
    ({expenses with specificallyCausedByEntry := .no}.recoverable entry basis trip).established false ∧
    ({expenses with factuallyIncurredByOrganiser := .no}.recoverable entry basis trip).established false ∧
    (CostProof.owed entry basis trip).established ∧
    (costProof.provided entry basis trip).established ∧
    ({costProof with providedTo := substitute}.provided entry basis trip).established false := by
  decide

theorem a_transfer_and_joint_liability_require_a_contract_existing_before_substitution :
    let early := {entry with declaration := substitution 60 70,relevantAt := .found (tick 80)}
    let sameMark := {entry with declaration := substitution 210 225}
    (entry.operative basis trip).established ∧
    (early.operative basis trip).established false ∧
    (early.jointlyLiableForPrice basis trip).established false ∧
    openGuard (sameMark.operative basis trip) ∧
    ({sameMark with declaration.issuedAfterConclusionAtEqualMark := .yes}.operative basis trip).established ∧
    ({sameMark with declaration.issuedAfterConclusionAtEqualMark := .no}.operative basis trip).established false := by
  decide

theorem the_supplier_informs_about_its_own_booking_and_the_organiser_needs_its_earlier_formation :
    let supplier := {associated with original.contract := followUp.contract.id}
    let lateFirst := {firstAck with made := event "Spätere Erklärung zum bereits entstandenen Erstvertrag" 1200}
    let organiser := {associated with original := communication online portal "Veranstalter unterrichtet Amt" 389}
    (recipientProofBurden linked followUp online trip).established ∧
    (linkedOwnServiceNotice supplier linked followUp online trip hotelAck .yes).established ∧
    (linkedOwnServiceNotice supplier linked followUp online trip hotelAck .no).established false ∧
    (linkedOwnServiceNotice associated linked followUp online trip lateFirst .yes).established false ∧
    (organiser.fulfilled online trip lateFirst).established false ∧
    (organiser.fulfilled online trip firstAck).established ∧
    (proofBurden online trip hotelTrader).established false ∧
    (proofBurden online trip portal).established := by
  decide

theorem copied_contract_date_and_changes_are_bound_to_own_verified_formation :
    let tooEarly := {copy with
      delivered := communication offer rider.organiser "Bestätigung U1" 101
      contractConclusion := event "Unverbundener Abschluss U2" 100}
    let earlyChange := ChangeRecord.notified (communication offer rider.organiser "Änderung vor Schluss" 208)
      rider.concluded .yes quality
    let lateChange := ChangeRecord.notified (communication offer rider.organiser "Änderung nach Schluss" 215)
      (event "Als fremd erkannter Abschluss U3" 404) .yes quality
    (copy.fulfilled offer basis trip).established ∧
    (tooEarly.fulfilled offer basis trip).established false ∧
    (earlyChange.informed offer trip .organiser).established ∧
    (lateChange.informed offer trip .organiser).established false := by
  decide

theorem report_of_conclusion_activates_organiser_information_even_without_suppliers_full_set_of_additional_items :
    let incomplete := {completion with allRequiredDataForTheOrganiser := .no}
    (incomplete.reportReceived linked followUp online trip).established ∧
    (incomplete.communicated linked followUp online trip).established false ∧
    (incomplete.organiserResponded answer linked followUp online trip digital additions quality .yes).established ∧
    ({incomplete with booking := firstService.id}.organiserResponded answer linked followUp online trip
      digital additions quality .yes).established false := by
  decide

theorem separate_form_scopes_remain_open_on_double_qualification_and_telephone_is_not_automatic :
    let regularSchool := {offer with guestSchoolStay651u := .yes, basis := .proposedGuestSchool .yes .yes}
    let schoolAndOnline := {online with guestSchoolStay651u := .yes}
    (offer.formRequirement (.standardSheet .standard11 .yes)).established ∧
    (regularSchool.formRequirement (.standardSheet .guestSchool12 .yes)).established ∧
    (online.formRequirement (.standardSheet .linked13 .yes)).established ∧
    (regularSchool.formRequirement (.readByTelephone .guestSchool12 .yes .yes)).established ∧
    (online.formRequirement (.readByTelephone .linked13 .yes .yes)).established false ∧
    openGuard (schoolAndOnline.formRequirement (.standardSheet .linked13 .yes)) ∧
    ((schoolAndOnline.formRequirement (.standardSheet .linked13 .yes)).gaps.any (·.basis == .interpretation)) := by
  decide

#print axioms organiser_and_mediator_before_declaration_duties_and_proof_burden_are_distinct
#print axioms additional_costs_and_only_selected_terms_need_the_matching_disclosure
#print axioms paper_entitlement_documents_and_previous_valid_times_have_different_effects
#print axioms recognised_safe_day_is_inclusive_and_otherwise_reasonable_time_must_precede_departure
#print axioms right_to_object_actual_objection_and_binding_participation_are_independent
#print axioms the_actual_maximum_recoverable_cost_and_the_organisers_proof_have_separate_guards
#print axioms a_transfer_and_joint_liability_require_a_contract_existing_before_substitution
#print axioms the_supplier_informs_about_its_own_booking_and_the_organiser_needs_its_earlier_formation
#print axioms copied_contract_date_and_changes_are_bound_to_own_verified_formation
#print axioms report_of_conclusion_activates_organiser_information_even_without_suppliers_full_set_of_additional_items
#print axioms separate_form_scopes_remain_open_on_double_qualification_and_telephone_is_not_automatic

end GermanLegalLean.Independent.PackageTravelInformationAndTransfer
