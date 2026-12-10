import GermanLegalLean.Verification.IndependentInheritanceChallenge
import GermanLegalLean.Statutes.BGB.InheritanceContractAdverseDispositions

namespace GermanLegalLean.Verification.IndependentInheritanceAdverseDispositions
open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.Verification.IndependentInheritanceChallenge (baseline confirmation date moment ticks testator occurrence assessmentDate opened disputed)
open InheritanceContractRightLimits
open InheritanceContractAdverseDispositions
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)

private def matter := baseline.matter
private def estate := "Eigenständig bezeichneter Nachlass zum Erbvertrag EC41"
private def firstErbfall := occurrence "Tatsächlicher Erbfall K71" (ticks (date 2028 5 29))
private def op : TestamentaryDesignations.Gift :=
  let doc := matter.agreement.document
  let reviewed : TestamentaryDesignations.Evaluation := ⟨doc.caseId,"Anfechtung desselben Erbvertrags nach Erbfall",doc.asOf,.yes⟩
  let will : TestamentaryDesignations.Will := ⟨reviewed,doc.id,testator,Observed.at doc.concluded.atTime⟩
  ⟨will,matter.disposition.clause,estate,firstErbfall.atTime,.yes,.yes,.unknown,.unknown⟩

private def foreignChallenger : TestamentaryAvoidance.Standing.Facts :=
  ⟨"Unmittelbar betroffene Dritte N18",op.will.id,op.clause,matter.affectedPart,matter.groundId,.yes,.notLimitedToOnePerson .yes⟩
private def choice : ThirdPartyChallenge :=
  ⟨matter.agreement,matter.disposition,⟨op,matter.groundId,matter.affectedPart,.yes⟩,
    .error ⟨.content,.yes,.yes,.yes⟩,foreignChallenger,firstErbfall,.yes⟩
private def inherited : Opening :=
  ⟨matter.agreement,{matter.disposition with kind := .heirAppointment, clause := "Erbeinsetzung H1"},
    firstErbfall,estate,"Vertragserbin G88",.yes⟩
private def asset := "Ein einzelnes bezeichnetes antikes Rohrmöbel"
private def extent := "Selbständig bezeichnete loslösbare Position aus dem vertraglichen Recht"
private def transferee := "Beschenkter D79"
private def giftDay := date 2028 3 20
private def act : Act := ⟨matter.agreement.document.id,testator,asset,
    occurrence "Konkret übergebene Sache im lebzeitigen Geschäft B81" (ticks giftDay),.yes,.yes⟩
private def gift : Donation :=
  let ref : GiftAgreementAndForm.GiftRef := ⟨act.occurrence.name,testator,transferee,asset⟩
  ⟨⟨ref,moment assessmentDate,.yes⟩,⟨ref,.occurred (moment giftDay),.yes,.yes,.yes,.no⟩,
    ⟨ref,.occurred (moment (date 2028 3 10)),.yes⟩,asset,.yes,.yes,none⟩
private def seeks : HeirRecovery := ⟨inherited,act,gift⟩
private def power : LifetimeTransaction :=
  ⟨matter.agreement,.first,testator,transferee,asset,act.occurrence,.transferOfAsset,.yes,.yes⟩
private def item : LegacyObject :=
  let legacy := {inherited with disposition := matter.disposition,beneficiary := "Bedachte J27"}
  ⟨legacy,asset,extent,inherited.beneficiary,.yes,.yes⟩
private def sale : Interference := ⟨item,act,.alienated,.unknown⟩
private def burden : Interference := ⟨item,{act with occurrence.name := "Rechtlich andere spätere Belastung an derselben Sache"},.encumbered,.unknown⟩
private def harm : Interference :=
  ⟨item,{act with occurrence := occurrence "Tatsächlich beschädigter Teil" (ticks (date 2028 3 29))},.damaged,.yes⟩
private def impossible : RemedyAbility :=
  ⟨item.heir,asset,extent,matter.asOf,.no,.no,sale.acted.occurrence.name,sale.acted.occurrence.atTime,.alienated⟩
private def expensive : RemedyAbility := {impossible with canPerform := .yes,onlyWithDisproportionateExpense := .yes}
private def shortfall : SubsidiaryRemedy := ⟨gift,item.heir,asset,extent,matter.asOf,.yes⟩

set_option maxRecDepth 22000
set_option maxHeartbeats 70000000

theorem the_exact_material_ground_and_third_partys_legitimate_standing_remain_separate_from_extinction :
    let same := ExtinctionAtOpening.personallyConfirmed confirmation
    let later := ExtinctionAtOpening.personallyConfirmed
      {confirmation with act.atTime := firstErbfall.atTime + 5,capacity.atConclusion := firstErbfall.atTime + 5}
    let wrongPart := ExtinctionAtOpening.personallyConfirmed {confirmation with matter.affectedPart := "Andere Vertragsposition"}
    let wrongPerson := {choice with challenger.immediatelyBenefitsFromRemovingThisPart := .no}
    let exclusiveTarget := TestamentaryAvoidance.Standing.ErrorTarget.onlyOnePerson
      "Vorrangig betroffene Person P67" .yes .no .yes .yes
    let preempting := {choice with challenger.errorTarget := exclusiveTarget}
    let continued := ExtinctionAtOpening.separatelyAdjudicated "Gesicherter Fortbestand am Erbfall" .yes .no
    choice.qualifiedBy2080.established && (choice.barred same).established &&
    (choice.barred later).established false && (choice.barred wrongPart).established false &&
    wrongPerson.qualifiedBy2080.established false && preempting.qualifiedBy2080.established false &&
    !(choice.barred continued).established && continued.continued.established &&
    opened (choice.barred .unknown) :=
  by decide +kernel

theorem omission_is_available_only_to_the_right_compulsory_share_holder :
    let holder := "Beim Erbfall geschützte und übergangene Person P13"
    let omission : TestamentaryAvoidance.Grounds.Omission := {
      protectedHeir := holder
      legallyPresentAtInheritanceOpening := .yes
      compulsoryShareEntitlementAtOpening := .yes
      passedOverByThisDisposition := .yes
      existenceKnownAtExecution := .no
      wouldMakeSameDispositionIfAware := .no }
    let stranger := {choice with proposedGround := .omission omission}
    let rightPerson := {stranger with challenger.person := holder}
    let noGround := {rightPerson with proposedGround := .omission {omission with compulsoryShareEntitlementAtOpening := .no}}
    stranger.qualifiedBy2080.established false &&
    rightPerson.qualifiedBy2080.established &&
    noGround.qualifiedBy2080.established false :=
  by decide +kernel

theorem disposal_power_during_life_and_restitution_only_after_actual_acquisition_coexist :
    power.freedom.established &&
    ({power with nature := .testamentaryDisposition}.freedom).established false &&
    seeks.rightToRestitution.established &&
    seeks.findings.any (fun f => f.id == "2287-limitation-starts-on-the-actual-opening-of-succession" &&
      f.guard.established && f.eventAt == some firstErbfall.atTime && f.eventAt != some act.occurrence.atTime) &&
    ({seeks with opening.acquisitionForThisBeneficiaryEstablished := .no}.rightToRestitution).established false &&
    ({seeks with opening.testatorsDeath.established := .no}.rightToRestitution).established false &&
    ({seeks with donation.agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no}.rightToRestitution).established false &&
    opened ({seeks with act.intendedToDisadvantageThisProtectedPosition := .unknown}.rightToRestitution) :=
  by decide +kernel

theorem physical_damage_and_value_replacement_stay_with_the_exact_unperformable_part :
    harm.valueReplacesObject.established && harm.owesProcurementOrRemoval.established false &&
    ({harm with causedHeirsInabilityToPerformInThisExtent := .no}.valueReplacesObject).established false &&
    ({harm with object.itemAndExtentBelongToThisLegacy := .no}.valueReplacesObject).established false &&
    ({harm with object.opening.disposition.kind := .heirAppointment}.valueReplacesObject).established false &&
    opened ({harm with causedHeirsInabilityToPerformInThisExtent := .unknown}.valueReplacesObject) :=
  by decide +kernel

theorem value_payment_option_and_the_donee_shortfall_keep_their_independent_conditions :
    (sale.mustPayValue impossible).established &&
    (sale.mayPayValueInDischarge impossible).established false &&
    (sale.mayPayValueInDischarge expensive).established &&
    (sale.mustPayValue expensive).established false &&
    disputed (sale.mustPayValue {impossible with onlyWithDisproportionateExpense := .yes}) &&
    (sale.restitutionFromDonee shortfall).established &&
    ({sale with kind := .damaged}.restitutionFromDonee shortfall).established false &&
    (sale.restitutionFromDonee {shortfall with thisReplacementCannotBeObtainedFromHeir := .no}).established false &&
    (sale.restitutionFromDonee {shortfall with remainingExtent := "Anderer Leistungsumfang"}).established false &&
    opened (sale.restitutionFromDonee {shortfall with thisReplacementCannotBeObtainedFromHeir := .unknown}) :=
  by decide +kernel

theorem mandatory_value_replacement_displaces_the_impossible_performance_in_the_report :
    let rows := sale.findings (some impossible) none
    rows.any (fun f => f.id == "2288-individual-procurement-or-discharge-has-a-statutory-basis" && f.guard.established) &&
    !(rows.any (fun f => f.id == "2288-heir-must-procure-the-object-or-remove-the-encumbrance" && f.guard.established)) &&
    rows.any (fun f => f.id == "2288-heir-must-pay-value-when-specific-performance-is-impossible" && f.guard.established) :=
  by decide +kernel

theorem proof_of_inability_for_one_remedy_cannot_be_reused_for_another_legal_transaction :
    let separatelyChecked := { impossible with
      act := burden.acted.occurrence.name
      performedAt := burden.acted.occurrence.atTime
      kind := .encumbered }
    sale.acted.occurrence.name ≠ burden.acted.occurrence.name ∧
    (sale.mustPayValue impossible).established ∧
    opened (burden.mustPayValue impossible) ∧
    (burden.mustPayValue separatelyChecked).established ∧
    opened (sale.mustPayValue {impossible with performedAt := impossible.performedAt + 1}) :=
  by decide +kernel

theorem a_statutorily_accepted_gift_before_death_has_an_independent_route_to_section2287 :
    let acceptance : GiftAgreementAndForm.AcceptanceInvitation :=
      ⟨gift.review.ref,"Aufforderung nach einseitiger Zuwendung",testator,transferee,
        .occurred (moment (date 2028 3 22)),.yes,.yes,.yes,some (moment (date 2028 4 7))⟩
    let responses : GiftAgreementAndForm.RefusalFile :=
      ⟨gift.review.ref,[],.occurred (moment (date 2028 4 8)),.yes⟩
    let conferred := { gift with
      transfer.withoutPriorDoneeWill := .yes
      agreement.mutualAgreementToGiveThisBenefitWithoutConsideration := .no }
    let refusal : GiftAgreementAndForm.Refusal :=
      ⟨gift.review.ref,transferee,testator,.occurred (moment (date 2028 3 28)),.yes⟩
    let refused := {responses with responses := [refusal]}
    let inheritedClaim := {seeks with donation := {conferred with acceptanceBySilence := some ⟨acceptance,responses⟩}}
    let rejectedClaim := {seeks with donation := {conferred with acceptanceBySilence := some ⟨acceptance,refused⟩}}
    (acceptance.deemedAccepted conferred.transfer responses conferred.review).established &&
    inheritedClaim.rightToRestitution.established &&
    rejectedClaim.rightToRestitution.established false :=
  by decide +kernel

#print axioms a_statutorily_accepted_gift_before_death_has_an_independent_route_to_section2287
#print axioms the_exact_material_ground_and_third_partys_legitimate_standing_remain_separate_from_extinction
#print axioms omission_is_available_only_to_the_right_compulsory_share_holder
#print axioms disposal_power_during_life_and_restitution_only_after_actual_acquisition_coexist
#print axioms physical_damage_and_value_replacement_stay_with_the_exact_unperformable_part
#print axioms value_payment_option_and_the_donee_shortfall_keep_their_independent_conditions
#print axioms mandatory_value_replacement_displaces_the_impossible_performance_in_the_report
#print axioms proof_of_inability_for_one_remedy_cannot_be_reused_for_another_legal_transaction

end GermanLegalLean.Verification.IndependentInheritanceAdverseDispositions
