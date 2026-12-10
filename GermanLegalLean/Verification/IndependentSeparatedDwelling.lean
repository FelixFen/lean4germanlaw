import GermanLegalLean.Statutes.BGB.SeparatedPossessions
import GermanLegalLean.Statutes.BGB.SeparatedDwelling
import GermanLegalLean.Analysis.PackageReport

namespace GermanLegalLean.BGB.IndependentSeparatedDwelling

open FamilySupport (Couple)
open MarriageImpediments (Key)
open SeparatedDwelling SeparatedPossessions

set_option maxRecDepth 48000
set_option maxHeartbeats 20000000

private def pair : Key := ⟨"Ehe R07","Rike Grau","Selim Falk"⟩
private def split : Couple := ⟨pair,452,510,.yes,.yes,.yes⟩
private def together : Couple := {split with liveApart := .no}
private def dwelling : DwellingRef := ⟨pair,"Wohnung R21","Flurstück B31",.yes⟩
private def studio : Area := .part "Arbeitszimmer im Nordflügel"
private def foreignKey : Key := ⟨"Ehe R08",pair.first,pair.second⟩

private def refuted (g : Guard) : Bool := g.established false
private def opened (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

private def sewingMachine : HouseholdObject :=
  ⟨pair,"Nähmaschine S71",452,.yes,.sole pair.first⟩
private def returnReview : ReturnReview :=
  ⟨sewingMachine,pair.first,pair.second,"Herausgabe R16","für diesen Haushalt",.yes,.yes,.yes⟩

theorem own_return_and_equitable_use_are_separate_in_the_particular_household :
    (returnReview.returnBasis split).established ∧
    (returnReview.useOwed split).established ∧
    refuted (returnReview.mayDemandWithoutUseReservation split) ∧
    ({returnReview with itemNeededInOtherSpousesSeparateHousehold := .no}.mayDemandWithoutUseReservation split).established ∧
    opened ({returnReview with equitableToAllowUseInThisExtent := .unknown}.mayDemandWithoutUseReservation split) ∧
    refuted ({returnReview with object.marriage := foreignKey}.useOwed split) ∧
    refuted ({returnReview with otherSpousePossessesItem := .no}.returnBasis split) ∧
    refuted (returnReview.returnBasis together) := by decide +kernel

private def table : HouseholdObject := ⟨pair,"Tisch T19",452,.yes,.jointSpouses⟩
private def allocation : CommonAllocation := ⟨table,"Nutzung N18",pair.second,"Nutzung des Tisches",.yes⟩
private def court : CourtReview := ⟨table,"Verfahren A29","AG Nord","Verteilung des Tisches",.yes,.yes⟩
private def fee : UseCompensation := ⟨pair,table.id,court.docket,pair.second,pair.first,"Vergütung T19",.yes⟩
private def title : TitleReview := ⟨table,allocation.request,.yes,.no⟩

theorem distribution_direction_court_and_property_status_are_distinct :
    (allocation.applies split).established ∧
    refuted ({allocation with object.title := .sole pair.first}.applies split) ∧
    opened ({allocation with allocationEquitableForThisObject := .disputed}.applies split) ∧
    refuted (allocation.applies together) ∧
    (court.competent split).established ∧
    (fee.maySet court split).established ∧
    refuted (fee.maySet {court with noAgreementInThisHouseholdDispute := .no} split) ∧
    refuted ({fee with object := sewingMachine.id}.maySet court split) ∧
    (title.rules split).any (fun r => r.sources.contains unchangedTitleSource && r.supported) ∧
    !(({title with validDifferentAgreementOverTitle := .yes}.rules split).any
      (fun r => r.sources.contains unchangedTitleSource && r.supported)) ∧
    ({title with validDifferentAgreementOverTitle := .unknown}.rules split).all (fun r => opened r.guard) := by decide +kernel

private def claim : DwellingClaim := ⟨dwelling,"Eilantrag A391",pair.first,pair.second,452,studio,.no⟩
private def hardship : HardshipReview := ⟨claim,.yes,.unknown,.yes⟩
private def welfare : ChildWelfareFinding :=
  ⟨pair,dwelling.home,claim.request,"Kind T39",452,.yes,.yes,.yes⟩

theorem hardship_can_be_supported_by_separation_intent_but_requires_this_scope :
    (hardship.proven split).established ∧
    refuted (hardship.proven together) ∧
    ({hardship with matter.aSpouseLegallyWantsToLiveApart := .yes}.proven together).established ∧
    refuted ({hardship with matter.area := .part ""}.proven split) ∧
    refuted ({hardship with necessaryAfterBalancingRespondentsInterests := .no}.proven split) ∧
    opened ({hardship with necessaryAfterBalancingRespondentsInterests := .unknown}.proven split) := by decide +kernel

theorem child_welfare_requires_corresponding_household_and_leaves_necessity_independent :
    let review : HardshipReview := ⟨claim,.no,.assessed welfare,.unknown⟩
    (welfare.relevant claim split).established ∧ (welfare.hardship claim split).established ∧
    opened (review.proven split) ∧
    ({review with necessaryAfterBalancingRespondentsInterests := .yes}.proven split).established ∧
    refuted ({welfare with childLivesInHousehold := .no}.hardship claim split) ∧
    refuted ({welfare with home := "Nebenwohnung Z81"}.hardship claim split) ∧
    refuted ({welfare with atTime := 450}.hardship claim split) := by decide +kernel

private def proprietaryRight : DwellingTitle :=
  ⟨pair,dwelling.home,dwelling.parcel,pair.second,.proprietaryResidence,.withThirdParty "Beate Dahl",452,.yes⟩

theorem special_weight_is_scoped_to_established_title_at_the_current_dwelling :
    (proprietaryRight.specialRegardIsDue claim split).established ∧
    ({proprietaryRight with kind := .hereditaryBuildingRight,holding := .alone}.specialRegardIsDue claim split).established ∧
    refuted ({proprietaryRight with holding := .withThirdParty pair.first}.specialRegardIsDue claim split) ∧
    refuted ({proprietaryRight with atTime := 443}.specialRegardIsDue claim split) ∧
    refuted ({proprietaryRight with rightLegallyHeld := .no}.specialRegardIsDue claim split) ∧
    opened ({proprietaryRight with holding := .unknown}.specialRegardIsDue claim split) := by decide +kernel

private def threat : ViolenceReview :=
  ⟨{claim with area := .whole},"Vorfall K19",pair.second,pair.first,.known 446,.threat .life .yes,.yes,.unknown,.yes⟩

theorem intentional_injury_and_threat_are_alternatives_with_bound_roles_and_times :
    (threat.qualifyingAct split).established ∧ (threat.entitledToWhole split).established ∧
    ({threat with kind := .injury .freedom .yes .yes}.entitledToWhole split).established ∧
    refuted ({threat with kind := .injury .freedom .yes .no}.entitledToWhole split) ∧
    refuted ({threat with actor := pair.first,victim := pair.second}.qualifyingAct split) ∧
    refuted ({threat with occurred := .known 454}.qualifyingAct split) ∧
    refuted ({threat with kind := .threat (.injury .body) .no}.qualifyingAct split) ∧
    opened ({threat with otherwiseNoDepartureFromWholeDwellingRule := .unknown}.entitledToWhole split) := by decide +kernel

theorem future_risk_and_severity_are_independently_sufficient_but_established_safe_case_excludes :
    let afterDanger := {threat with moreViolationsOrThreatsAnticipated := .no,severityMakesCohabitationUnreasonable := .no}
    let afterGrave := {afterDanger with severityMakesCohabitationUnreasonable := .yes}
    (afterDanger.removedClaim split).established ∧ refuted (afterDanger.entitledToWhole split) ∧
    (afterGrave.severityRetainsClaim split).established ∧ (afterGrave.entitledToWhole split).established ∧
    refuted (afterGrave.removedClaim split) ∧
    opened ({afterDanger with moreViolationsOrThreatsAnticipated := .unknown}.removedClaim split) ∧
    opened ({afterDanger with moreViolationsOrThreatsAnticipated := .unknown}.entitledToWhole split) := by decide +kernel

private def grant : UseGrant := ⟨dwelling,"Überlassung G32",studio,pair.first,pair.second,.known 449,.yes⟩
private def access : UseInterference :=
  ⟨pair,dwelling.home,grant.grant,"Hindernis am Zugang",pair.second,.part "Treppenhaus",.yes⟩
private def charge : UseCharge :=
  ⟨pair,dwelling.home,grant.grant,pair.second,pair.first,"Teilnutzung des Arbeitszimmers",.yes⟩

theorem effective_grant_and_correct_parties_are_required_for_duties_and_compensation :
    (access.duty grant split).established ∧ (charge.payable grant split).established ∧
    refuted (access.duty {grant with effective := .known 455} split) ∧
    refuted (charge.payable {grant with legallyExistsAtReview := .no} split) ∧
    refuted ({access with actor := pair.first}.duty grant split) ∧
    refuted ({access with aptToImpedeOrPreventExerciseOfUse := .no}.duty grant split) ∧
    refuted ({charge with liableBeneficiary := pair.second}.payable grant split) ∧
    opened ({charge with equitableForThisUse := .unknown}.payable grant split) := by decide +kernel

private def departure : Departure :=
  ⟨dwelling,"Auszug D27",pair.second,pair.first,.known 82,.known 119,.yes,some 410,.yes,.noneWithinDeadline .yes⟩
private def seriousNotice : ReturnNotice :=
  ⟨pair,dwelling.home,departure.file,pair.second,pair.first,.known 377,.yes⟩

theorem relocation_inference_requires_complete_history_and_the_exact_order_and_cutoff :
    (departure.presumed split).established ∧
    refuted ({departure with movedOut := .known 74}.presumed split) ∧
    opened ({departure with movedOut := .known 82}.presumed split) ∧
    refuted ({departure with remainingSpouseStayedInThisHome := .no}.presumed split) ∧
    refuted (departure.presumed {split with atTime := 410}) ∧
    refuted ({departure with intent := .known {seriousNotice with noticed := .known 410} .yes}.presumed split) ∧
    ({departure with intent := .known {seriousNotice with noticed := .known 411} .yes}.presumed split).established ∧
    opened ({departure with intent := .known {seriousNotice with noticed := .known 411} .unknown}.presumed split) ∧
    opened ({departure with intent := .disputed}.presumed split) := by decide +kernel

theorem documented_notice_to_a_named_third_person_is_insufficient_after_complete_review :
    let disclosedToThird := {seriousNotice with forSpouse := "Angelika Dorn"}
    let onlyNotice := {departure with intent := .known disclosedToThird .yes}
    disclosedToThird.forSpouse ≠ onlyNotice.remained ∧
    (disclosedToThird.marriage == onlyNotice.dwelling.marriage) ∧
    disclosedToThird.home = onlyNotice.dwelling.home ∧
    disclosedToThird.departure = onlyNotice.file ∧ disclosedToThird.fromSpouse = onlyNotice.departed ∧
    refuted (onlyNotice.noticeCovers disclosedToThird 410) ∧ (onlyNotice.presumed split).established ∧
    opened ({onlyNotice with intent := .known disclosedToThird .unknown}.presumed split) ∧
    opened ({departure with intent := .known {seriousNotice with forSpouse := ""} .yes}.presumed split) ∧
    opened ({departure with intent := .known {disclosedToThird with departure := "Anderer Auszug"} .yes}.presumed split) :=
  by decide +kernel

private def cloth : PresumptionObject :=
  ⟨pair,"Kleidungsstück M29",452,.movable,.singleSpouse pair.second,.sharedOrNotPersonal⟩
private def loan : CreditorClaim :=
  ⟨pair,"Forderung F89",cloth.id,"Hannes Roth",pair.first,pair.second,452,.yes⟩

theorem creditor_presumption_observes_user_scope_and_distinguishes_relevant_instruments :
    (loan.debtorPresumption cloth together).established ∧ (loan.separationException cloth split).established ∧
    refuted (loan.debtorPresumption cloth split) ∧
    (loan.debtorPresumption {cloth with possession := .singleSpouse pair.first} split).established ∧
    opened (loan.debtorPresumption {cloth with possession := .bothSpouses .unknown} split) ∧
    refuted (loan.debtorPresumption {cloth with kind := .orderInstrument .no} together) ∧
    (loan.debtorPresumption {cloth with kind := .orderInstrument .yes} together).established ∧
    (loan.debtorPresumption {cloth with kind := .bearerInstrument} together).established ∧
    refuted ({loan with atTime := 451}.debtorPresumption cloth together) := by decide +kernel

theorem personal_designation_and_possession_are_distinct_and_general_and_special_conclusions_cohere :
    let solePurpose := {cloth with possession := .outside,personalUse := .exclusively pair.second .yes}
    let conflict := {solePurpose with possession := .singleSpouse pair.first}
    let sameResult := {conflict with personalUse := .exclusively pair.first .yes}
    (solePurpose.betweenSpouses split pair.second).established ∧
    (loan.personalPresumption solePurpose split pair.second).established ∧
    refuted (loan.debtorBasis solePurpose split) ∧
    (loan.debtorBasis conflict split).established ∧ refuted (loan.debtorPresumption conflict split) ∧
    (loan.debtorPresumption sameResult split).established ∧
    opened (loan.debtorPresumption {conflict with personalUse := .unknown} split) ∧
    refuted ({loan with claimAgainstThisSpouse := .no}.personalPresumption solePurpose split pair.second) := by decide +kernel

theorem creditor_and_claim_each_contribute_to_the_exported_scope :
    let anotherCredit := {loan with creditor := "Linda Kurz"}
    let anotherClaim := {loan with id := "Forderung G51"}
    let mentioned := (loan.rules cloth together).map (·.subject)
    (loan.debtorPresumption cloth together).established ∧
    (anotherCredit.debtorPresumption cloth together).established ∧
    (anotherClaim.debtorPresumption cloth together).established ∧
    mentioned.all (· == "Kleidungsstück M29 · Forderung Forderung F89 · Gläubiger Hannes Roth") ∧
    mentioned ≠ (anotherCredit.rules cloth together).map (·.subject) ∧
    mentioned ≠ (anotherClaim.rules cloth together).map (·.subject) := by decide +kernel

#print axioms own_return_and_equitable_use_are_separate_in_the_particular_household
#print axioms distribution_direction_court_and_property_status_are_distinct
#print axioms hardship_can_be_supported_by_separation_intent_but_requires_this_scope
#print axioms child_welfare_requires_corresponding_household_and_leaves_necessity_independent
#print axioms special_weight_is_scoped_to_established_title_at_the_current_dwelling
#print axioms intentional_injury_and_threat_are_alternatives_with_bound_roles_and_times
#print axioms future_risk_and_severity_are_independently_sufficient_but_established_safe_case_excludes
#print axioms effective_grant_and_correct_parties_are_required_for_duties_and_compensation
#print axioms relocation_inference_requires_complete_history_and_the_exact_order_and_cutoff
#print axioms documented_notice_to_a_named_third_person_is_insufficient_after_complete_review
#print axioms creditor_presumption_observes_user_scope_and_distinguishes_relevant_instruments
#print axioms personal_designation_and_possession_are_distinct_and_general_and_special_conclusions_cohere
#print axioms creditor_and_claim_each_contribute_to_the_exported_scope

end GermanLegalLean.BGB.IndependentSeparatedDwelling
