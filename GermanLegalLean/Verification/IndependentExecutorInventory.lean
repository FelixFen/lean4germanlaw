import GermanLegalLean.Statutes.BGB.TestamentaryExecutorInventoryAndManagement

open GermanLegalLean GermanLegalLean.BGB
open InheritanceAcceptance (Observed)
open TestamentaryExecutorDuties (OfficeState)
open TestamentaryExecutorLitigation (ManagementAt)
open TestamentaryExecutorInventoryAndManagement

namespace GermanLegalLean.Independent.ExecutorInventory

-- Only the common estate and acceptance infrastructure is reused. All rows below are independent.
private def office (t : Tick := 990) : OfficeState := TestamentaryExecutorLitigation.Examples.office t
private def estateInventory : InventoryMatter :=
  ⟨(office 990).ref,"Inventar I92",⟨(office 990).context.key,"Levin Katz",.yes,.unknown⟩⟩
private def record : InventoryRecord :=
  ⟨(office 990).ref,estateInventory.inventory,Observed.at 575,.entered 0,
    Observed.at 586,(office 990).accepted.person,.yes,.yes,.yes,.yes,.yes⟩
private def delivery : InventoryDelivery :=
  ⟨(office 990).ref,estateInventory.inventory,(office 990).accepted.person,estateInventory.heir.person,
    Observed.at 639,.yes,.yes,.yes,.yes⟩
private def assist : InventoryAssistance :=
  ⟨(office 990).ref,estateInventory.inventory,estateInventory.heir.person,"Einblick in den zugeordneten Grundschuldbrief",.yes⟩
private def request (kind : RequestKind) : InventoryRequest :=
  ⟨(office 990).ref,estateInventory.inventory,estateInventory.heir.person,(office 990).accepted.person,
    kind,Observed.at 512,.yes⟩
private def cost : InventoryExpense :=
  ⟨(office 990).ref,estateInventory.inventory,"Beleg BH77",.preparation,Observed.at 645,.yes⟩
private def notary : InventoryOfficer := .notary "Notarin Söder" .yes
private def manager : ManagementAt := .entrusted ⟨(office 990).ref,.asset "Anwesen M92",.yes⟩ .yes
private def proper : ManagementReview :=
  ⟨(office 990).ref,manager,.asset "Anwesen M92","Sachgerechte Sicherung einer undichten Leitung",.yes⟩
private def direction : Direction :=
  ⟨(office 990).ref,"Anweisung TR19","Ergänzung der Verfügung 79",(office 990).context.will.testator,
    Observed.at 150,.asset "Anwesen M92",manager,.yes⟩
private def petition : ReliefApplication :=
  ⟨(office 990).ref,"Antrag KM25",direction.id,(office 990).context.probateCourt,Observed.at 742,
    .otherInterestedParty estateInventory.heir.person .yes,.yes,.yes⟩
private def judgment : ReliefOrder :=
  ⟨(office 990).ref,direction.id,petition.id,"Beschluss BB13",petition.court,Observed.at 954,
    .setAside (Observed.at 1050) .yes,.yes⟩
private def successful : ReliefHistory := .decision petition judgment .yes
private def ineffective : ReliefHistory :=
  .decision petition {judgment with outcome := .setAside (Observed.at 1050) .no} .yes
private def heard : HearingReview :=
  ⟨(office 990).ref,direction.id,petition.id,estateInventory.heir.person,.yes,.yes,Observed.at 837,.yes⟩
private def endedAtReview : OfficeState := {office 1300 with stillHoldsThisOfficeAtTime := .no}

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun b => b.id == id && b.guard.established polarity
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 38000000
set_option maxRecDepth 17000

theorem appointment_gives_rise_to_notice_without_an_heir_request_and_requires_actual_receipt :
    (estateInventory.active (office 778) inventorySource).established ∧
    (estateInventory.active (office 450) inventorySource).established false ∧
    (delivery.fulfilled record estateInventory (office 639)).established ∧
    (delivery.fulfilled record estateInventory (office 638)).established false ∧
    ({delivery with delivery := Observed.absent}.fulfilled record estateInventory (office 990)).established false ∧
    ({delivery with recipient := "Fremder Adressat"}.fulfilled record estateInventory (office 990)).established false ∧
    openGuard ({delivery with receivedInThisCapacity := .unknown}.fulfilled record estateInventory (office 990)) :=
  by decide

theorem dates_signatures_and_known_contents_are_independent_conditions :
    (record.dated estateInventory (office 990)).established ∧
    ({record with prepared := Observed.at 576,statedDay := .entered 1}.dated estateInventory (office 990)).established false ∧
    ({record with signer := estateInventory.heir.person}.signed estateInventory (office 990)).established false ∧
    ({record with signature := Observed.at 560}.signed estateInventory (office 990)).established false ∧
    ({record with listContainsAllKnownEstateLiabilities := .no}.contents estateInventory (office 990)).established false ∧
    openGuard ({record with listContainsAllKnownEstateLiabilities := .unknown}.contents estateInventory (office 990)) ∧
    openGuard ({delivery with withoutCulpableDelayAfterAcceptance := .disputed}.fulfilled record estateInventory (office 990)) :=
  by decide

theorem certification_participation_and_official_preparation_are_distinct_requests :
    let s := office 990
    let certified := request .authenticateSignature
    let official := request .haveOfficialPrepare
    (certified.effective .authenticateSignature estateInventory s certificationSource).established ∧
    (certified.effective .joinPreparation estateInventory s participationSource).established false ∧
    ((request .joinPreparation).effective .joinPreparation estateInventory s participationSource).established ∧
    (official.effective .haveOfficialPrepare estateInventory s officialDutySource).established ∧
    ({official with received := Observed.at 419}.effective .haveOfficialPrepare estateInventory s officialDutySource).established false ∧
    openGuard ({official with received := {}}.effective .haveOfficialPrepare estateInventory s officialDutySource) ∧
    status (estateInventory.requirements s assist {official with received := Observed.absent} notary cost)
      "2215-executor-may-procure-preparation-from-a-competent-official" :=
  by decide

theorem expense_claim_stays_linked_to_inventory_and_necessary_assistance_stays_linked_to_heir :
    (cost.chargedToEstate estateInventory (office 990)).established ∧
    ({cost with kind := .authentication}.chargedToEstate estateInventory endedAtReview).established ∧
    ({cost with kind := .other}.chargedToEstate estateInventory (office 990)).established false ∧
    ({cost with inventory := "Eines anderen Inventars"}.chargedToEstate estateInventory (office 990)).established false ∧
    (assist.owed estateInventory (office 990)).established ∧
    ({assist with heir := "Dritte Person"}.owed estateInventory (office 990)).established false :=
  by decide

theorem proper_management_remains_a_duty_independently_of_actual_compliance :
    let mismanaged := {proper with conductWasProperInThisScope := .no}
    (mismanaged.properAdministrationOwed (office 990)).established ∧
    status (mismanaged.findings (office 990)) "2216-handling-is-proper-under-applicable-administration-standard" false ∧
    (mismanaged.properAdministrationOwed endedAtReview).established false ∧
    ({mismanaged with scope := .asset "Fremde Parzelle"}.properAdministrationOwed (office 990)).established false :=
  by decide

theorem significant_danger_with_a_proper_application_does_not_itself_remove_direction :
    (petition.courtMaySetAside direction (office 990)).established ∧
    (direction.owed (office 990) (.noOrderThrough 990 .yes)).established ∧
    openGuard (direction.owed (office 990) .unknown) ∧
    ({petition with complianceWouldSeriouslyEndangerEstate := .no}.courtMaySetAside direction (office 990)).established false ∧
    ({petition with court := "Anderes Gericht"}.courtMaySetAside direction (office 990)).established false ∧
    ({petition with applicant := .other}.courtMaySetAside direction (office 990)).established false :=
  by decide

theorem a_bound_appointment_and_effective_order_are_checked_at_distinct_times :
    (direction.owed (office 1049) successful).established ∧
    (successful.setAsideAt direction (office 1049)).established false ∧
    (successful.setAsideAt direction (office 1050)).established ∧
    (direction.owed (office 1050) successful).established false ∧
    (successful.setAsideAt direction endedAtReview).established ∧
    openGuard ((ReliefHistory.decision {petition with filed := Observed.at 962} judgment .yes).setAsideAt direction (office 1100)) ∧
    openGuard ((ReliefHistory.decision petition {judgment with direction := "Fremde Anordnung"} .yes).setAsideAt direction (office 1100)) :=
  by decide

theorem procedural_hearing_checks_its_own_time_and_documents_feasibility_separately :
    (heard.met petition judgment direction (office 990)).established ∧
    ({heard with heard := Observed.at 947}.met petition judgment direction (office 990)).established ∧
    ({heard with heard := Observed.at 955}.met petition judgment direction (office 990)).established false ∧
    ({heard with heard := Observed.at 741}.met petition judgment direction (office 990)).established false ∧
    ({heard with hearingFeasibleBeforeThisDecision := .no}.expected petition direction (office 990)).established false ∧
    openGuard ({heard with hearingFeasibleBeforeThisDecision := .unknown}.expected petition direction (office 990)) :=
  by decide

theorem later_end_of_office_does_not_disprove_historical_inventory_compliance :
    (delivery.fulfilled record estateInventory (office 639)).established ∧
    (delivery.fulfilled record estateInventory endedAtReview).established ∧
    (record.dated estateInventory endedAtReview).established ∧
    (record.signed estateInventory endedAtReview).established ∧
    openGuard ({record with executorActiveAtPreparation := .unknown}.dated estateInventory endedAtReview) ∧
    openGuard ({delivery with executorActiveAtDelivery := .unknown}.fulfilled record estateInventory endedAtReview) ∧
    openGuard ({delivery with recipientWasHeirAtDelivery := .unknown}.fulfilled record estateInventory endedAtReview) :=
  by decide

theorem later_end_of_office_does_not_disprove_historical_hearing_compliance :
    (heard.met petition judgment direction (office 990)).established ∧
    (heard.met petition judgment direction endedAtReview).established ∧
    (successful.setAsideAt direction endedAtReview).established :=
  by decide

theorem proven_ineffectiveness_leaves_binding_direction_with_a_complete_history :
    (ineffective.setAsideAt direction (office 1080)).established false ∧
    (direction.owed (office 1080) ineffective).established ∧
    openGuard (direction.owed (office 1080) (.decision petition {judgment with outcome := .setAside (Observed.at 1050) .no} .unknown)) ∧
    (direction.owed (office 1080) (.decision petition {judgment with outcome := .denies} .yes)).established :=
  by decide

#print axioms appointment_gives_rise_to_notice_without_an_heir_request_and_requires_actual_receipt
#print axioms dates_signatures_and_known_contents_are_independent_conditions
#print axioms certification_participation_and_official_preparation_are_distinct_requests
#print axioms expense_claim_stays_linked_to_inventory_and_necessary_assistance_stays_linked_to_heir
#print axioms proper_management_remains_a_duty_independently_of_actual_compliance
#print axioms significant_danger_with_a_proper_application_does_not_itself_remove_direction
#print axioms a_bound_appointment_and_effective_order_are_checked_at_distinct_times
#print axioms procedural_hearing_checks_its_own_time_and_documents_feasibility_separately
#print axioms later_end_of_office_does_not_disprove_historical_inventory_compliance
#print axioms later_end_of_office_does_not_disprove_historical_hearing_compliance
#print axioms proven_ineffectiveness_leaves_binding_direction_with_a_complete_history

end GermanLegalLean.Independent.ExecutorInventory
