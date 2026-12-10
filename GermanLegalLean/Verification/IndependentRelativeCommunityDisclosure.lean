import GermanLegalLean.Statutes.BGB.RelativeCommunityDisclosure

namespace GermanLegalLean.Verification.IndependentRelativeCommunityDisclosure

open GermanLegalLean.BGB

open RelativeSupport RelativeCommunityDisclosure
open KinshipAndParentage (Event)
open AccountingAndSwornStatements

private def review : RelativeSupport.Review :=
  ⟨⟨"Unterhalt aus Verwandtschaft U2","Daria Kühn","Lars Kühn","Lebensunterhalt für Mai"⟩,580,780,.yes⟩
private def straight : Kinship := ⟨review.context,{
  first := review.key.creditor
  second := review.key.debtor
  straightPath := ⟨review.key.creditor,[⟨review.key.debtor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes
}⟩
private def uncertain := {straight with family.straightPath := {}, family.noStraightLine := .unknown}
private def inquiry : Inquiry :=
  ⟨review.key,review.key.creditor,review.key.debtor,.income,"Maßgebliche Einkünfte zur Bedarfsberechnung"⟩
private def request : Receipt := ⟨inquiry,"Zugang E17",Event.known 550,.yes⟩
private def disclosure : Disclosure := ⟨inquiry,request,.yes,.noPriorDisclosureForThisScope .yes⟩
private def older : PriorDisclosure :=
  ⟨inquiry,"Vollständige Auskunft A03",Event.known 300,.yes,900,.yes,.unknown,[],.yes⟩
private def withEarlier (h : PriorDisclosure) : Disclosure := {disclosure with history := .prior h}
private def lateProperty : Development := ⟨inquiry,"Eigentumserwerb E4",.furtherAssets,350,.yes,.unknown⟩
private def wage : Development := ⟨inquiry,"Vergütungserhöhung E7",.substantiallyHigherIncome,390,.yes,.unknown⟩
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false

theorem actual_and_necessary_information_and_income_vouchers_do_not_presuppose_a_proved_claim :
    (disclosure.owed straight review).established ∧
    ambiguous (disclosure.owed uncertain review) ∧
    ({disclosure with necessaryToDetermineTheConcreteSupportRightOrDuty := .no}.owed straight review).established false ∧
    (VoucherDemand.owed ⟨request,"Arbeitgeberbescheinigung A7",.yes,.presentDisclosure⟩ disclosure straight review).established ∧
    (VoucherDemand.owed ⟨{request with inquiry := {inquiry with topic := .assets}},"Kontoliste B1",.yes,.presentDisclosure⟩
      {disclosure with inquiry.topic := .assets,receipt.inquiry.topic := .assets} straight review).established false := by decide

theorem early_second_request_distinguishes_two_independent_credible_changes_from_other_dates :
    ((withEarlier older).owed straight review).established false ∧
    ((withEarlier {older with changes := [lateProperty]}).owed straight review).established ∧
    ((withEarlier {older with changes := [wage]}).owed straight review).established ∧
    ((withEarlier {older with changes := [{lateProperty with occurredAt := 566}]}).owed straight review).established false ∧
    ambiguous ((withEarlier {older with noFurtherCrediblyEstablishedChange := .unknown}).owed straight review) := by decide

private def disputed (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)

theorem incompatible_timestamps_for_the_same_gain_cannot_open_a_new_request :
    disputed ((withEarlier {older with changes := [{lateProperty with occurredAt := 299},lateProperty]}).owed straight review) ∧
    ((withEarlier {older with changes := [{lateProperty with occurredAt := 299},lateProperty,wage]}).owed straight review).established := by decide

theorem access_until_the_review_can_cover_information_necessary_to_resolve_an_earlier_claim :
    ({disclosure with receipt.received := Event.known 620}.owed straight review).established ∧
    ({disclosure with receipt.received := Event.known 801}.owed straight review).established false := by decide

private def community : Community :=
  ⟨review.context,⟨"Ehe D29",review.key.debtor,"Alois Benz"⟩,"Alois Benz","Gesamtheit des Gesamtguts G1",
    Event.known 180,Event.known 200,.yes,.yes⟩
private def estate : PoolValue :=
  ⟨review.context,community.pool,⟨review.context,18545000,.yes⟩,.yes⟩

theorem the_whole_legally_connected_estate_is_attributed_only_in_that_community :
    (community.applies straight review).established ∧ estate.cents community straight review = some 18545000 ∧
    ({community with stillLivingInThisSpecificGueterCommunityAtTheClaimedTime := .no}.applies straight review).established false ∧
    ambiguous ({community with context.atTime := 590}.applies straight review) ∧
    estate.cents {community with pool := "Anderes Gesamtgut in derselben Ehe"} straight review = none := by decide

private def newInquiry : Inquiry :=
  {inquiry with topic := .assets, coverage := "Nach Konten geordnetes Vermögen zur Unterhaltsermittlung"}
private def newReview : Disclosure :=
  {disclosure with inquiry := newInquiry,receipt := {request with inquiry := newInquiry,received := Event.known 620}}
private def inventory : Inventory :=
  ⟨newInquiry.dutyKey,760,.yes,.yes,.no,.yes,⟨some
    ⟨newInquiry.dutyKey,"Bestand ab 1. Mai V2",newInquiry.respondent,newInquiry.requester,
      ⟨"Mitteilung des Vermögensverzeichnisses",645,.yes⟩,.yes,.yes,.yes,.unknown⟩,.yes⟩⟩

private def oathRef : AffidavitRef := ⟨newInquiry.dutyKey,.inventory,"Bestand ab 1. Mai V2"⟩
private def oath : AffidavitCase := {
  ref := oathRef
  asOf := 760
  basis := .inventory inventory
  review := ⟨some ⟨oathRef,.inventory,.yes⟩,.yes⟩
  matterOfMinorImportance := .no
  demand := ⟨some ⟨oathRef,newInquiry.requester,newInquiry.respondent,⟨"Spezifisches Verlangen nach Versicherung E5",675,.yes⟩,.yes⟩,.yes⟩
}
private def order : AmendmentCase :=
  ⟨oath,"Amtsgericht am Adressatenort","Buchungen nach ordentlicher Liste bestimmen",
    .yes,.yes,⟨some ⟨oathRef,"Buchungen nach ordentlicher Liste bestimmen","Amtsgericht am Adressatenort",
      ⟨"Beschluss R3",701,.yes⟩,.yes⟩,.yes⟩⟩
private def taking : CostCase :=
  ⟨oath,⟨some ⟨oathRef,"Versicherung Eides statt S2",newInquiry.respondent,"Amtsgericht am Adressatenort",
    ⟨"Abnahme S2",725,.yes⟩,.yes,.yes,
    ⟨oathRef,"Versicherung Eides statt S2","Amtsgericht am Adressatenort",⟨"Sitzungsprotokoll P6",725,.yes⟩,.inProtocol .yes⟩⟩,.yes⟩,
    ⟨some ⟨oathRef,"Versicherung Eides statt S2","Amtsgericht am Adressatenort",⟨"Kostenbeleg G2",727,.yes⟩,.yes,some 1450⟩,.yes⟩⟩
private def bridge : InventoryBridge := ⟨inventory,some oath,some order,some taking,.unknown⟩

private def dates (b : InventoryBridge) : List (String × Option Tick) :=
  (newReview.rules straight review none (some b)).drop 2 |>.map (fun t => (t.id,t.eventAt))

theorem the_inventory_affidavit_court_and_actual_fees_use_one_evidenced_chain :
    (bridge.scope newReview straight review).established ∧
    (bridge.owesOath newReview straight review).established ∧
    (bridge.court newReview straight review).1.established ∧ (bridge.court newReview straight review).2.established ∧
    (bridge.actualCosts newReview straight review).established ∧
    ({bridge with affidavit := some {oath with matterOfMinorImportance := .yes}}.owesOath newReview straight review).established false ∧
    ambiguous ({bridge with inventory.key.matter := "Andere Auskunft"}.owesOath newReview straight review) ∧
    ({bridge with correction := none}.owesOath newReview straight review).established := by decide

theorem the_later_court_act_and_costs_report_their_own_evidenced_dates :
    (dates bridge).lookup "lineal-relatives-corresponding-effective-court-correction" = some (some 701) ∧
    (dates bridge).lookup "lineal-relatives-corresponding-affidavit-costs-actually-incurred" = some (some 727) ∧
    (dates bridge).lookup "lineal-relatives-corresponding-inventory" = some (some 620) ∧
    (dates bridge).lookup "lineal-relatives-corresponding-inventory-affidavit" = some (some 675) := by decide

private def assetAlias : Disclosure :=
  {newReview with inquiry.coverage := "Im Unterhaltsfall U2 erfragte Daten", receipt.inquiry.coverage := "Im Unterhaltsfall U2 erfragte Daten"}
private def separateIncomeTopic : Disclosure :=
  {assetAlias with inquiry.topic := .income, receipt.inquiry.topic := .income}
private def assetExpectedBridge : InventoryBridge :=
  {bridge with inventory.key := assetAlias.inquiry.dutyKey}

theorem the_type_of_requested_information_binds_the_inventory_despite_a_shared_generic_description :
    (assetExpectedBridge.scope assetAlias straight review).established ∧
    ambiguous (assetExpectedBridge.scope separateIncomeTopic straight review) := by decide

#print axioms actual_and_necessary_information_and_income_vouchers_do_not_presuppose_a_proved_claim
#print axioms the_type_of_requested_information_binds_the_inventory_despite_a_shared_generic_description
#print axioms early_second_request_distinguishes_two_independent_credible_changes_from_other_dates
#print axioms incompatible_timestamps_for_the_same_gain_cannot_open_a_new_request
#print axioms access_until_the_review_can_cover_information_necessary_to_resolve_an_earlier_claim
#print axioms the_whole_legally_connected_estate_is_attributed_only_in_that_community
#print axioms the_inventory_affidavit_court_and_actual_fees_use_one_evidenced_chain
#print axioms the_later_court_act_and_costs_report_their_own_evidenced_dates

end GermanLegalLean.Verification.IndependentRelativeCommunityDisclosure
