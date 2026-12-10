import GermanLegalLean.Statutes.BGB.ChildAdvancementDefects

namespace GermanLegalLean.Verification.IndependentChildFamilyAndAdvancement

open GermanLegalLean GermanLegalLean.BGB
open ChildFamilyObligations ChildAdvancementFunding ChildAdvancementDefects
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open Std.Time (PlainDate)

set_option maxRecDepth 18000
set_option maxHeartbeats 120000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
private def child := "Elke Bertin"
private def father := "Sven Bertin"
private def mother := "Aysha Lutz"
private def pair : Pair := ⟨father,child⟩
private def parentage (p : Pair) (atTime : Tick) : ParentageAt :=
  ⟨p,atTime,⟨p.child,[⟨p.parent,.yes⟩]⟩⟩
private def family : FamilyAt := ⟨pair,380,610,.yes,some (parentage pair 380)⟩
private def house : HouseholdAt := ⟨pair,"Elterlicher Haushalt B7",380,.yes⟩
private def wrongParentage : ParentageAt := ⟨pair,380,⟨child,[⟨father,.no⟩]⟩⟩

theorem section1618_four_positions_require_concrete_direct_parentage :
    family.duties = [
      ⟨father,child,.assistance,380⟩,⟨father,child,.consideration,380⟩,
      ⟨child,father,.assistance,380⟩,⟨child,father,.consideration,380⟩] ∧
    ({family with parentage := some (parentage pair 379)}.duties).isEmpty = true ∧
    (({family with parentage := some wrongParentage}).parentOf assistanceSource).established false = true := by
  decide +kernel

private def serviceKey : ServiceKey :=
  ⟨pair,house.household,"Schreinerei B14","Inventurhilfe B14-7","Überschaubare Materialliste überprüfen",380⟩
private def supportedAdultService : ServiceReview :=
  ⟨family,serviceKey,house,⟨pair,house.household,380,.no,.yes⟩,
    .business serviceKey.site .yes,⟨serviceKey,.yes,.yes⟩,none⟩
private def raisedService : ServiceReview :=
  {supportedAdultService with dependency := ⟨pair,house.household,380,.yes,.unknown⟩}

theorem section1619_support_affords_service_but_capacity_and_home_still_limit_it :
    supportedAdultService.owed.established = true ∧
    unresolved supportedAdultService.wasRendered = true ∧
    raisedService.owed.established = true ∧
    ({supportedAdultService with household.childBelongsToTheParentalHousehold := .no}.owed).established false = true ∧
    ({supportedAdultService with proportionality.appropriateToThisChildsStrength := .no}.owed).established false = true ∧
    ({supportedAdultService with place := .outside .yes}.owed).established false = true := by decide +kernel

private def expenseKey : HouseholdContributionKey :=
  ⟨pair,house.household,"NWK7","Nebenkostenzahlung für den gemeinsamen Haushalt"⟩
private def uncertainty : IntentReview :=
  ⟨expenseKey,"Erstattung Akte U17",380,488,.doubtAfterInterpretation .yes⟩
private def expense : HouseholdContribution :=
  ⟨family,expenseKey,house,event uncertainty.eventName 380,.found 19,.paysExpense .yes,.yes,.yes,some uncertainty⟩

theorem section1620_presumes_intention_only_after_exact_household_financing_and_interpretation :
    expense.presumedNoReimbursementIntent.established = true ∧
    (HouseholdContribution.presumedNoReimbursementIntent
      {expense with intent := some {uncertainty with finding := .intendsRecovery .yes}}).established false = true ∧
    unresolved ({expense with intent := none}.presumedNoReimbursementIntent) = true ∧
    ({expense with fromThisChildsOwnAssets := .no}.presumedNoReimbursementIntent).established false = true ∧
    ({expense with completedYears := .found 17}.presumedNoReimbursementIntent).established false = true ∧
    ({expense with specificallyToPayThisHouseholdsCosts := .no}.presumedNoReimbursementIntent).established false = true := by
  decide +kernel

private def atDay (d : Std.Time.Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2026 10 d,0⟩
private def act (name : String) (d : Std.Time.Day.Ordinal) : Act := ⟨name,.occurred (atDay d)⟩
private def advance (p : Pair) (role : ParentRole) : Advance :=
  let atTime := (atDay 12).tick?.getD 0
  ⟨⟨"Gründung Werkzeugrestauration R2",p,"Abzuganlage T19","Ausstattungsgerät ohne gesondertes Mietlager"⟩,
    atDay 25,"Eigentumsübergang R2-15",.occurred (atDay 12),.conferred .yes,.yes,role,
    some (parentage p atTime),.independentPosition,.establishEconomicSituation,.yes,.no⟩
private def conveyed := advance pair .father
private def link (a : Advance) : AdvanceBinding := ⟨a.key,a.eventId,atDay 12⟩
private def parentFunds : OwnershipReview :=
  ⟨conveyed,some ⟨link conveyed,.documented .parentsOwn .yes⟩,none⟩
private def appraisal (value : Nat) : Appraisal :=
  ⟨link conveyed,⟨value,.euro⟩,⟨700000,.euro⟩,.yes,.yes⟩
private def proportional : Review := ⟨parentFunds,some (appraisal 700000)⟩
private def exceeded : Review := ⟨parentFunds,some (appraisal 1000000)⟩

theorem section1624_determines_only_the_proven_excess_as_a_gift :
    (exceeded.giftExcess.map Value.cents) = some 300000 ∧
    (exceeded.withinAppropriateLimit.map Value.cents) = some 700000 ∧
    (proportional.giftExcess.map Value.cents) = some 0 ∧
    exceeded.alsoWithoutPriorDuty.established = true ∧
    ((Review.giftExcess {exceeded with ownership.advance.earlierLegalDutyToGrant := .yes}).map Value.cents) = some 300000 ∧
    ({exceeded with appraisal := none}.giftExcess).isNone = true ∧
    ({exceeded with ownership.advance.occasion := .other}.giftExcess).isNone = true := by decide +kernel

private def warranty : WarrantyReview := ⟨parentFunds,.unknown⟩
private def legalKey : DefectKey := ⟨conveyed.key,"Nutzbares Sicherungsrecht Dritter",.legal⟩
private def legalDefect : Defect :=
  ⟨link conveyed,legalKey,.occurred (atDay 9),.unassumedRight "Person K7" .yes .no,.yes⟩
private def physicalKey : DefectKey := ⟨conveyed.key,"Defekt Lüftermotor",.physical⟩
private def physicalDefect : Defect :=
  ⟨link conveyed,physicalKey,.occurred (atDay 12),.reviewed .yes,.yes⟩
private def concealment (key : DefectKey) : Concealment :=
  ⟨key,act ("Vorsätzliches Schweigen: " ++ key.defect) 12,.yes⟩
private def loss (key : DefectKey) : Loss :=
  ⟨key,.concealment,act ("Belegte Kosten: " ++ key.defect) 17,.yes⟩

theorem section1624_two_warranty_routes_remain_available_for_zero_gift_share :
    (proportional.giftExcess.map (·.cents)) = some 0 ∧
    (concealmentDamages warranty legalDefect (concealment legalKey) (loss legalKey) .legal).established = true ∧
    (concealmentDamages warranty physicalDefect (concealment physicalKey) (loss physicalKey) .physical).established = true ∧
    unresolved (concealmentDamages warranty legalDefect (concealment legalKey) (loss physicalKey) .legal) = true ∧
    (concealmentDamages warranty physicalDefect
      {concealment physicalKey with exactlyThisDefectWasFraudulentlyKeptFromChild := .no}
      (loss physicalKey) .physical).established false = true := by decide +kernel

private def purchase : Acquisition :=
  ⟨link conveyed,act "Gattungsversprechen für spezifizierte Werkstattabzuganlage" 2,.yes,.yes,
    act "Erwerb dieser Abzuganlage durch Sven" 9,.yes,.generic⟩
private def legalKnowledge : Knowledge := ⟨legalKey,purchase.acquired.id,atDay 9,.yes,.no⟩
private def physicalKnowledge : Knowledge := ⟨physicalKey,purchase.acquired.id,atDay 9,.no,.yes⟩
private def delivery : Delivery := ⟨link conveyed,act conveyed.eventId 12,.yes⟩
private def noPerformance (k : DefectKey) : Loss := {loss k with kind := .nonperformance }

theorem sections523_and524_keep_their_different_additional_requirements :
    (laterLegalDamages warranty purchase legalDefect legalKnowledge (noPerformance legalKey)).established = true ∧
    unresolved (laterLegalDamages warranty purchase legalDefect
      {legalKnowledge with grosslyNegligentIgnorance := .yes} (noPerformance legalKey)) = true ∧
    (replacementClaim warranty physicalDefect purchase physicalKnowledge delivery).established = true ∧
    (replacementClaim warranty physicalDefect {purchase with specificationAtPromise := .individual}
      physicalKnowledge delivery).established false = true ∧
    (damagesInPlaceOfReplacement warranty physicalDefect purchase physicalKnowledge delivery
      (concealment physicalKey) (noPerformance physicalKey)).established = true := by decide +kernel

private def doubt (a : Advance) : OriginReview := ⟨link a,.remainingDoubt .yes⟩
private def motherAdvance := advance ⟨mother,child⟩ .mother
private def guardian (a : Advance) : Management :=
  ⟨link a,"Depotposition D7 für Elke",.guardianship "Wirksame Vormundschaft / Depotposition D7" .yes,.yes⟩
private def motherDoubt : OwnershipReview := ⟨motherAdvance,some (doubt motherAdvance),some (guardian motherAdvance)⟩
private def fatherDoubt : OwnershipReview := ⟨conveyed,some (doubt conveyed),some (guardian conveyed)⟩

theorem section1625_presumption_has_the_exact_parental_role_and_points_to_child_funds :
    (motherDoubt.presumedChildFunding .mother).established = true ∧
    (motherDoubt.presumedChildFunding .father).established false = true ∧
    (fatherDoubt.presumedChildFunding .father).established = true ∧
    fatherDoubt.parentFundingForGift.established false = true ∧
    (OwnershipReview.presumedChildFunding
      {fatherDoubt with origin := some ⟨link conveyed,.documented .parentsOwn .yes⟩} .father).established false = true ∧
    unresolved ({fatherDoubt with origin := some ⟨link conveyed,.unknown⟩}.presumedChildFunding .father) = true ∧
    unresolved ({fatherDoubt with management := some (guardian motherAdvance)}.presumedChildFunding .father) = true := by
  decide +kernel

private def adultFile (area : AdultCareAppointment.Area) : AdultCareDutiesAndWishes.Matter :=
  let atTime := (atDay 12).tick?.getD 0
  let ctx : AdultCareAppointment.CaseRef := ⟨"Betreuungsakte Erwachsene V44",child,atTime⟩
  let court := "Amtsgericht B"
  let instrument := "Konkret abgegrenzter Einzelaufgabenbeschluss V44"
  let courtEvent := fun id t receiver =>
    ({docket := ctx.docket,person := ctx.person,eventId := id,actor := court,recipient := receiver,
      subject := instrument,event := ⟨.yes,some t⟩,qualified := .yes} : AdultCareAppointment.CaseEvent)
  let issued := courtEvent "Feststehender Erlass V44" (atTime - 100) child
  let recorded := courtEvent "Feststehende Bekanntgabe V44" (atTime - 60) father
  let order : AdultCareAppointment.CourtOrder := ⟨ctx,court,instrument,father,issued,.yes,.ordinary recorded⟩
  let age : AdultCareAppointment.Scope.AgeAtOrder :=
    ⟨{ctx with asOf := atTime - 100},court,instrument,issued.eventId,some 33,.yes⟩
  ⟨⟨order,[⟨area,.yes,.yes⟩],.yes,.ordinary age,.yes⟩,area,"Depotposition D7 für Elke",father,.yes⟩

private def withAdult (care : AdultCareDutiesAndWishes.Matter)
    (position : String := "Depotposition D7 für Elke") : OwnershipReview :=
  {fatherDoubt with management := some ⟨link conveyed,position,.adultCare care .yes,.yes⟩}

theorem true_adult_property_scope_supports_presumption_but_different_asset_leaves_it_open :
    ((withAdult (adultFile (.ordinary "Verwaltung von Elkes Depotposition D7"))).presumedChildFunding .father).established = true ∧
    unresolved ((withAdult (adultFile (.ordinary "Depotverwaltung")) "Fremdes Depot T3").presumedChildFunding .father) = true :=
  by decide +kernel

theorem conflicting_exclusive_post_authority_cannot_support_a_property_funding_presumption :
    (let check := (withAdult (adultFile (.express .post))).presumedChildFunding .father
     unresolved check && check.gaps.any (fun requirement => requirement.evidence == .disputed)) = true :=
  by decide +kernel

#print axioms section1618_four_positions_require_concrete_direct_parentage
#print axioms section1619_support_affords_service_but_capacity_and_home_still_limit_it
#print axioms section1620_presumes_intention_only_after_exact_household_financing_and_interpretation
#print axioms section1624_determines_only_the_proven_excess_as_a_gift
#print axioms section1624_two_warranty_routes_remain_available_for_zero_gift_share
#print axioms sections523_and524_keep_their_different_additional_requirements
#print axioms section1625_presumption_has_the_exact_parental_role_and_points_to_child_funds
#print axioms true_adult_property_scope_supports_presumption_but_different_asset_leaves_it_open
#print axioms conflicting_exclusive_post_authority_cannot_support_a_property_funding_presumption

end GermanLegalLean.Verification.IndependentChildFamilyAndAdvancement

