import GermanLegalLean.Statutes.BGB.PackageTravelAgencyPayments
import GermanLegalLean.Statutes.BGB.PackageTravelInformationCases
import GermanLegalLean.Statutes.BGB.PackageTravelCureCases

namespace GermanLegalLean.Verification.IndependentTravelAgency
open GermanLegalLean GermanLegalLean.BGB
open PackageTravelAgency PackageTravelAgencyPayments
open PackageTravelInformation (Offer Notice ContractCopy)
open PackageTravelContractCases (tick event rider standard limits)
open PackageTravelUnilateralChangesCases (expedition booking delivery day)
open PackageTravelInformationCases (offer notice declaration contractCopy quality)
open PackageTravelDefectNotification (DefectRef)
open PackageTravelCureCases (problem)
open PackageTravelInsolvency (ProtectionAgreement Turnover)
open TravelPrepaymentAndReturn (Contact Disclosure DomesticOption)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def agency := "Vertriebsunternehmen V71 für genau diese fremde Pauschalreise"
private def role : Brokerage :=
  ⟨offer,agency,event "Erster konkret festgestellter Vermittlungsvorgang V71" 68,.yes,.yes⟩
private def successfulNotice : Notice := { notice with
  original.sender := agency
  original.receipt := event "Vollständige ursprüngliche Vermittlerauskunft V72" 177 }
private def changedNotice (seconds : Nat) : Notice :=
  let correction : PackageTravelInformation.Communication :=
    {successfulNotice.original with receipt := event "Vermittler korrigiert die zuvor erteilte Auskunft V73" seconds}
  {successfulNotice with changes := .notified correction rider.concluded .yes quality}

private def sector : PackageTravelInsolvency.Context := ⟨booking,expedition,.unknown⟩
private def receiptOfPrice : ReceivedPrice :=
  ⟨rider.id,expedition.traveller,agency,event "Echte Annahme der Preiszahlung Z12 beim Vermittler" 610,.yes,.unknown,.yes⟩
private def genuineCopy : ContractCopy := { contractCopy with
  delivered.sender := agency
  delivered.receipt := event "Für diese Pauschalreise bereitgestellte Vertragsbestätigung Z13" 234 }
private def provided : SuppliedContractCopy := ⟨genuineCopy,.unknown,.yes⟩
private def authorisedAssignment : Entrustment :=
  ⟨rider.id,rider.organiser,agency,event "Dem konkret benannten Veranstalter zurechenbare Vermittlungsbetrauung" 152,.yes,.yes,.unknown⟩
private def viaCopy : AuthorityFile := ⟨.found (some provided),.found none,.found none⟩
private def viaAssignment : AuthorityFile := ⟨.found none,.found (some authorisedAssignment),.found none⟩
private def exclusionAt (made reached : Nat) : HighlightedExclusion :=
  ⟨agency,delivery "Hervorgehobener Ausschluss für die Annahme durch V71"
    rider.organiser expedition.traveller made reached,.yes,.yes,.unknown,.yes⟩

private def fiscal : Turnover :=
  ⟨rider.organiser,event "Ende des grundsätzlich zugeordneten Geschäftsjahres" 0,
    .found (tick 1),.found (tick (365*day)),.unknown,.yes,.yes⟩
private def shield : ProtectionAgreement :=
  ⟨rider.id,rider.organiser,"Für die dargestellte Reise bezeichnete Sicherung F18","Sicherung F18",
    .fund .unknown,event "Bezeichneter Vertragsbeginn F18" 207,.unknown,.unknown,.unknown,.unknown⟩
private def actorContact : Contact :=
  ⟨shield.provider,"Sicherungseinrichtung F18",["Tatsächlich benannte ladungsfähige Anschrift"],.yes⟩
private def disclosure (issued received : Nat) : Disclosure :=
  ⟨shield.id,delivery "Übermittlung zutreffender Kontaktdaten F18" agency expedition.traveller issued received,
    .yes,actorContact,.found none,.yes,.yes,.yes,.unknown⟩
private def byLocalProtection (x : Disclosure) : ContactFile :=
  ⟨.found (some ⟨shield,fiscal,.found (some x),.unknown⟩),.found none⟩
private def noContacts : ContactFile := ⟨.found none,.found none⟩

private def nonEea : OrganiserSeat :=
  ⟨rider.id,rider.organiser,"Schweiz als Sitz bei Vertragsschluss",rider.concluded,.outsideTheseStates,.yes⟩
private def difficulty := event "Erst jetzt entstandene beistandsrelevante Lage H81" (36*day+10)
private def help : PackageTravelAssistance.Situation :=
  ⟨rider.id,expedition.traveller,"Nur zugeordnetes Hilfeereignis H81",.other difficulty .yes,.yes⟩
private def assistance := DutyAssignment.assistance "Gerade diese konkrete Beistandspflicht aus § 651q H81" help booking expedition
private def completedProofReview : ComplianceAssessment :=
  ⟨rider.id,agency,rider.organiser,.assistance,assistance.issue,.absentInCheckedProceeding .yes⟩
private def provedAt (label : String) (seconds : Nat) (evidence : Evidence)
    (performed : Datum Occurrence := .found (event "Zugeordneter, tatsächlich geleisteter Beistand" (36*day+120))) :
    ComplianceAssessment :=
  {completedProofReview with proof := .demonstrated (event label seconds) evidence performed}

private def incoming (name : String) : IncomingDeclaration :=
  ⟨delivery name expedition.traveller agency (36*day+95) (36*day+180),
    .defectNotice (DefectRef.ofCase booking problem) .yes,.unknown⟩
private def defect := incoming "Zugeordnete Anzeige dieser mangelhaften Unterkunft M83"
private def relay (name : String) : Forwarding :=
  ⟨defect.delivery.issued.name,
    delivery name agency rider.organiser (36*day+285) (36*day+410),.yes,.unknown,.yes⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 80000000

theorem mediation_of_the_concretely_offered_package_and_the_regular_information_are_required :
    let stillOffered := {role with offer := {offer with basis := .proposedOrdinary standard limits .yes}}
    let late := {successfulNotice with original.receipt := event "Erstinformation nach Angebot des Reisenden" 207}
    let withoutItems := {successfulNotice with information := []}
    (role.formed booking expedition noticeSource).established &&
    (stillOffered.informed successfulNotice declaration none expedition).established &&
    (role.informed successfulNotice declaration (some booking) expedition).established &&
    (role.alsoSatisfiesOrganiser successfulNotice declaration (some booking) expedition).established &&
    (notice.alsoSatisfiesMediator offer expedition declaration agency .yes).established &&
    ({role with agent := rider.organiser}.noticeOwed expedition).established false &&
    ({role with actuallyBrokersThisPackageForThatOrganiser := .no}.noticeOwed expedition).established false &&
    (role.bearsProof expedition).established &&
    !(role.alsoSatisfiesOrganiser withoutItems declaration (some booking) expedition).established &&
    (role.informed late declaration (some booking) expedition).established false :=
  by decide +kernel

theorem changes_before_contract_formation_may_follow_the_travellers_declaration :
    (role.informed (changedNotice 207) declaration (some booking) expedition).established &&
    (role.informed (changedNotice 211) declaration (some booking) expedition).established false :=
  by decide +kernel

theorem a_correction_must_follow_the_original_disclosure_with_any_shared_marker_resolved :
    let earlierUpdate := changedNotice 50
    tick 50 < role.establishedOnThisTrip.atTime ∧
    tick 50 < earlierUpdate.original.receipt.atTime ∧
    !(role.alsoSatisfiesOrganiser earlierUpdate declaration (some booking) expedition).established ∧
    opened (role.informed (changedNotice 177) declaration (some booking) expedition) ∧
    (role.informed (changedNotice 177) declaration (some booking) expedition .yes).established :=
  by decide +kernel

theorem exact_copy_and_existing_assignment_are_distinct_bases_and_only_effective_exclusion_displaces_them :
    let muchLater := {provided with document.delivered.receipt := event "Vertragsbestätigung erst nach der Zahlung" 640}
    let lateCopy := {viaCopy with copy := .found (some muchLater)}
    let before := {viaCopy with exclusion := .found (some (exclusionAt 550 575))}
    let after := {viaCopy with exclusion := .found (some (exclusionAt 620 625))}
    let equallyStamped := {viaCopy with exclusion := .found (some (exclusionAt 600 610))}
    (viaCopy.deemedAuthority receiptOfPrice role sector).established &&
    (viaAssignment.deemedAuthority receiptOfPrice role sector).established &&
    (lateCopy.deemedAuthority receiptOfPrice role sector).established false &&
    (before.deemedAuthority receiptOfPrice role sector).established false &&
    (after.deemedAuthority receiptOfPrice role sector).established &&
    opened (equallyStamped.deemedAuthority receiptOfPrice role sector) &&
    opened ({viaCopy with exclusion := .unknown}.deemedAuthority receiptOfPrice role sector) :=
  by decide +kernel

theorem price_acceptance_information_does_not_require_or_entail_a_separate_payment_authority :
    let supplied := byLocalProtection (disclosure 333 400)
    let tooLate := byLocalProtection (disclosure 630 645)
    let noMandate : AuthorityFile := ⟨.found none,.found none,.found none⟩
    (receiptOfPrice.contactsSufficient role sector supplied).established &&
    (noMandate.deemedAuthority receiptOfPrice role sector).established false &&
    (receiptOfPrice.missingRequiredContacts role sector noContacts).established &&
    (viaCopy.deemedAuthority receiptOfPrice role sector).established &&
    (receiptOfPrice.contactsSufficient role sector tooLate).established false &&
    opened (receiptOfPrice.contactsSufficient role sector {}) :=
  by decide +kernel

theorem only_the_relevant_seat_and_proof_of_the_exact_concrete_duty_control_the_substitution :
    let successful := provedAt "Erbrachter Beistand nachgewiesen" (37*day+20) .yes
    let withinEea := {nonEea with state := "Island",relationship := .otherEuropeanEconomicAreaParty}
    let anotherDuty := {successful with issue := "Andere Hilfeleistung"}
    (role.substituteDuty nonEea assistance completedProofReview booking expedition).established &&
    (role.substituteDuty withinEea assistance completedProofReview booking expedition).established false &&
    (role.substituteDuty nonEea assistance successful booking expedition).established false &&
    opened (role.substituteDuty nonEea assistance anotherDuty booking expedition) &&
    opened (role.substituteDuty nonEea assistance {completedProofReview with proof := .unknown} booking expedition) &&
    !({nonEea with atFormation := event "Spätere Sitzverlegung" (38*day)}.outside booking expedition).established :=
  by decide +kernel

theorem putative_proof_before_the_actual_duty_or_service_does_not_block_the_agencys_substitution :
    let premature := provedAt "Tatsächliche Vorlage eines angeblichen Erfüllungsnachweises vor dem Hilfebedarf" (35*day) .yes
    let provisionTooEarly : Datum Occurrence := .found (event "Widersprüchlich zu früh angesetzte Hilfe" (35*day+500))
    let prematurePerformance := provedAt "Vorgelegtes Dokument für vorherige Hilfe" (37*day) .yes provisionTooEarly
    tick (35*day) < difficulty.atTime ∧
    !(premature.organiserPerformanceShown assistance role booking expedition).established ∧
    opened (role.substituteDuty nonEea assistance premature booking expedition) ∧
    !(prematurePerformance.organiserPerformanceShown assistance role booking expedition).established ∧
    opened (role.substituteDuty nonEea assistance prematurePerformance booking expedition) :=
  by decide +kernel

theorem one_failed_individual_document_is_distinct_from_a_completed_inability_to_prove_performance :
    let inadequate := provedAt "Eine vorgelegte Quittung deckt den konkreten Beistand erkennbar nicht ab" (37*day+20) .no
    opened (inadequate.organiserPerformanceShown assistance role booking expedition) &&
    opened (role.substituteDuty nonEea assistance inadequate booking expedition) &&
    (role.substituteDuty nonEea assistance completedProofReview booking expedition).established :=
  by decide +kernel

theorem statement_effect_at_the_broker_and_actual_forwarding_are_not_one_event :
    let timely := relay "Eigene zeitgerechte Weiterleitungsnachricht M84"
    let beforeReceipt := delivery "Angebliche Weiterleitung vor Zugang" agency rider.organiser (36*day+160) (36*day+175)
    let priorReceipt := {timely with relay := beforeReceipt}
    (defect.receipt role booking expedition).2 == some (tick (36*day+180)) &&
    (defect.forwardingOwed role booking expedition).established &&
    (timely.promptlyInformed defect role booking expedition).established &&
    ({timely with legallyPromptForThisNotification := .no}.promptlyInformed defect role booking expedition).established false &&
    (priorReceipt.promptlyInformed defect role booking expedition).established false &&
    ({defect with subject := .unrelated}.receipt role booking expedition).1.established false &&
    !({defect with delivery.recipient := "Fremde Empfangsstelle"}.receipt role booking expedition).1.established :=
  by decide +kernel

theorem a_booking_formation_id_cannot_be_reused_for_later_receipt_or_actual_forwarding :
    let incomingWithAlias := incoming rider.concluded.name
    let forwardingWithAlias := relay rider.concluded.name
    rider.concluded.atTime < incomingWithAlias.delivery.issued.atTime ∧
    rider.concluded.atTime < forwardingWithAlias.relay.issued.atTime ∧
    disputed (incomingWithAlias.receipt role booking expedition).1 ∧
    disputed (forwardingWithAlias.promptlyInformed defect role booking expedition) :=
  by decide +kernel

theorem the_same_closing_id_cannot_also_supply_earlier_entrustment_for_the_receipt_of_payment :
    let e := {authorisedAssignment with factEvent.name := rider.concluded.name}
    let reused := {viaAssignment with entrustment := .found (some e)}
    e.factEvent.atTime < rider.concluded.atTime ∧ disputed (reused.deemedAuthority receiptOfPrice role sector) :=
  by decide +kernel

theorem the_same_clock_marker_needs_a_separate_verified_order_between_actual_help_and_its_proof :
    let sec := 36*day+120
    let performance := event "Tatsächliche Hilfe nach entstandenem Anlass" sec
    let certificate := event "Vorlage des Belegs der konkreten Hilfe" sec
    let withoutOrder := {completedProofReview with proof := .demonstrated certificate .yes (.found performance)}
    let knownOrder := {completedProofReview with proof := .demonstrated certificate .yes (.found performance) .unknown .yes}
    opened (role.substituteDuty nonEea assistance withoutOrder booking expedition) &&
    (knownOrder.organiserPerformanceShown assistance role booking expedition).established &&
    (role.substituteDuty nonEea assistance knownOrder booking expedition).established false :=
  by decide +kernel

theorem legal_receipt_at_the_marker_of_formation_remains_open_until_order_is_documented :
    let closed : IncomingDeclaration := ⟨
      delivery "Leistungsbezogene Bitte zur bevorstehenden Durchführung" expedition.traveller agency 209 210,
      .otherPerformanceDeclaration "Einschlägige Bitte zur konkreten Durchführung" .yes,.unknown⟩
    let afterFormation := {closed with receiptAfterConclusionAtSharedTime := .yes}
    opened (closed.receipt role booking expedition).1 &&
    (afterFormation.receipt role booking expedition).2 == some (tick 210) :=
  by decide +kernel

#print axioms legal_receipt_at_the_marker_of_formation_remains_open_until_order_is_documented
#print axioms the_same_clock_marker_needs_a_separate_verified_order_between_actual_help_and_its_proof
#print axioms mediation_of_the_concretely_offered_package_and_the_regular_information_are_required
#print axioms changes_before_contract_formation_may_follow_the_travellers_declaration
#print axioms a_correction_must_follow_the_original_disclosure_with_any_shared_marker_resolved
#print axioms exact_copy_and_existing_assignment_are_distinct_bases_and_only_effective_exclusion_displaces_them
#print axioms price_acceptance_information_does_not_require_or_entail_a_separate_payment_authority
#print axioms only_the_relevant_seat_and_proof_of_the_exact_concrete_duty_control_the_substitution
#print axioms putative_proof_before_the_actual_duty_or_service_does_not_block_the_agencys_substitution
#print axioms one_failed_individual_document_is_distinct_from_a_completed_inability_to_prove_performance
#print axioms statement_effect_at_the_broker_and_actual_forwarding_are_not_one_event
#print axioms a_booking_formation_id_cannot_be_reused_for_later_receipt_or_actual_forwarding
#print axioms the_same_closing_id_cannot_also_supply_earlier_entrustment_for_the_receipt_of_payment

end GermanLegalLean.Verification.IndependentTravelAgency
