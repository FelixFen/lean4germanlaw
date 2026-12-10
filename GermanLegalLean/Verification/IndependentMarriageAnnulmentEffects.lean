import GermanLegalLean.Statutes.BGB.MarriageAfterDeclarationOfDeath

namespace GermanLegalLean.Independent.AnnulmentEffects2026

open GermanLegalLean
open GermanLegalLean.BGB
open MarriageImpediments (Key Case)
open MarriageAnnulmentExclusions (Ground GroundReview)
open MarriageAnnulmentGrounds (JudicialApplication AnnulmentOrder)
open MarriageAnnulmentProcedure (Petition TimeFile)
open AvoidanceGrounds (Moment Observation)
open MarriageAnnulmentEffects MarriageAfterDeclarationOfDeath
open KinshipAndParentage (Event)
open Std.Time

set_option maxRecDepth 18000
set_option maxHeartbeats 26000000

private def date (y : Int) (m : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d, 0⟩

private def tick (t : Moment) : Tick := t.tick?.getD 0

private def unresolved (g : Guard) : Bool :=
  !g.established && !g.established false

private def active (rows : List (Branch String)) (id : String) : Bool :=
  rows.any fun b => b.id == id && b.guard.established

private def key : Key := ⟨"Ehe NW", "Noah", "Wanda"⟩
private def wedding : Moment := date 2027 9 2
private def asOf : Moment := date 2029 7 30
private def marriage : Case := ⟨key, tick wedding, tick asOf, .yes, .yes⟩
private def fileDate : Moment := date 2028 4 9

private def application : JudicialApplication :=
  ⟨key, "Verfahren WR180", "Amtsgericht Ufer", "Antrag NW13", "Noah", .known (tick fileDate), .yes⟩

private def order : AnnulmentOrder :=
  ⟨key, application.docket, application.court, application.id, "Beschluss NW16", .annulsMarriage,
    .known (tick (date 2028 4 29)), .known (tick (date 2028 6 29)), .yes, .yes⟩

private def finalOrder : FinalAnnulment := ⟨marriage, application, order⟩

private def earlierMarriage : Key := ⟨"Vorehe NG", "Noah", "Gitte"⟩

private def ground (g : Ground) (who : String := "Noah") : EffectGround :=
  ⟨⟨marriage, "Hindernis 29", g, who, .yes, .yes⟩, order.order, order.docket, .yes⟩

private def knowingAt (who : String) (atTime : Moment) (e : Evidence) : WeddingKnowledge :=
  ⟨key, (ground .priorUnion).assessment.id, who, tick atTime, e⟩

private def request : EffectRequest := ⟨key, order.order, "Unterhalt U", "Wanda", "März bis Mai"⟩

private def bothAware : MaintenanceReview :=
  {request := request, ground := ground .priorUnion, claimantKnowledge := some (knowingAt "Wanda" wedding .yes),
    otherSpouseKnowledge := some (knowingAt "Noah" wedding .yes)}

private def earlier : EarlierParty :=
  ⟨key, order.order, (ground .priorUnion).assessment.id, earlierMarriage.marriage, "Noah", "Gitte", .yes⟩

private def assessment (e : Evidence) : EarlierPartyAssessment := ⟨earlier, request.id, request.extent, e⟩

theorem proper_legal_basis_at_the_exact_finality_without_deciding_a_maintenance_claim :
    let innocent := {bothAware with claimantKnowledge := some (knowingAt "Wanda" wedding .no)}
    let pending := {finalOrder with marriage.asOf := tick (date 2028 5 13)}
    (innocent.individual finalOrder).established &&
    (innocent.mutual finalOrder).established false &&
    (innocent.individual pending).established false &&
    (listedEffectRule finalOrder .other).guard.established false &&
    unresolved (listedEffectRule finalOrder .unknown).guard &&
    (listedEffectRule finalOrder .familyHome).eventAt == order.final.time := by decide

theorem the_earlier_partners_maintenance_objection_is_tied_to_the_part_claimed :
    let unharmed := {bothAware with competingMaintenance := some (assessment .no)}
    let harmed := {bothAware with competingMaintenance := some (assessment .yes)}
    let otherExtent := {unharmed with request.extent := "Juni bis August"}
    let child := {harmed with childCare := some ⟨request.id, key, request.person, "Luzie", .yes, .yes, .yes⟩}
    (unharmed.mutual finalOrder).established &&
    (harmed.mutual finalOrder).established false &&
    active (harmed.rules finalOrder) "annulment-no-maintenance-to-the-extent-it-impairs-the-earlier-partner" &&
    unresolved (otherExtent.mutual finalOrder) &&
    active (child.rules finalOrder) "annulment-maintenance-for-care-of-common-child" &&
    !active ({child with request.extent := "Juni bis August"}.rules finalOrder)
      "annulment-no-maintenance-to-the-extent-it-impairs-the-earlier-partner" &&
    !active ({child with childCare := some ⟨request.id, key, request.person, "Luzie", .yes, .yes, .no⟩}.rules finalOrder)
      "annulment-maintenance-for-care-of-common-child" := by decide

theorem a_threat_by_an_outside_actor_requires_knowledge_by_the_other_spouse :
    let threat := ground .threat "Wanda"
    let event := fun e =>
      (⟨request, threat, none, none,
        some ⟨key, threat.assessment.id, "Wanda", "Drohung 41", .thirdParty "Chava" e, .yes⟩,
        none, none⟩ : MaintenanceReview)
    ((event .yes).individual finalOrder).established &&
    ((event .no).individual finalOrder).established false &&
    unresolved ((event .unknown).individual finalOrder) &&
    unresolved ({event .yes with request.person := "Noah"}.individual finalOrder) := by decide

private def pension : PropertyReview :=
  ⟨request, ground .priorUnion, .pensionAdjustment, .no, some (assessment .yes)⟩

private def housing (facts : Evidence) : HousingReview :=
  ⟨request, ground .priorUnion, .familyHome, facts, some (assessment facts)⟩

theorem gross_unfairness_towards_the_earlier_spouse_does_not_remove_the_housing_referral :
    (pension.applies finalOrder).established false &&
    ({pension with interestsOfThird := some (assessment .no)}.applies finalOrder).established &&
    unresolved ({pension with interestsOfThird := none}.applies finalOrder) &&
    active ((housing .unknown).rules finalOrder) "annulment-rules-on-the-family-home-and-household-effects-apply" &&
    ((housing .no).considerationMet finalOrder).established false := by decide

theorem housing_duty_is_independent_of_compliance_and_prior_union_is_an_additional_factor :
    let owed := fun e => (housing e).rules finalOrder
    let weddingDuty := "annulment-housing-decision-owes-special-regard-to-wedding-circumstances"
    let thirdDuty := "annulment-housing-decision-owes-special-regard-to-earlier-party"
    let compliance := "annulment-housing-decision-gave-special-regard-to-the-relevant-factors"
    let noThird := {housing .no with ground := ground .prohibitedKinship}
    active (owed .no) weddingDuty && active (owed .no) thirdDuty &&
    !active (owed .no) compliance && active (owed .yes) compliance &&
    active (owed .unknown) weddingDuty && active (owed .unknown) thirdDuty &&
    active (noThird.rules finalOrder) weddingDuty && !active (noThird.rules finalOrder) thirdDuty := by decide

theorem inheritance_exclusion_uses_the_survivors_wedding_knowledge_before_any_order :
    let deathDate := date 2028 2 13
    let succession : SuccessionReview := ⟨(ground .personalForm).assessment, "Nachlass Noah", "Noah", "Wanda",
      .occurred deathDate, asOf, knowingAt "Wanda" wedding .yes, .yes, .yes⟩
    succession.exclusion.established &&
    unresolved {succession with weddingKnowledge := knowingAt "Wanda" deathDate .yes}.exclusion &&
    unresolved {succession with weddingKnowledge := knowingAt "Noah" wedding .yes}.exclusion &&
    unresolved {succession with death := .occurred wedding}.exclusion &&
    {succession with ground.kind := .threat}.exclusion.established false := by decide

private def issued : Moment := date 2027 3 16
private def legallyEffective : Moment := date 2027 4 20

private def declaration : DeathDeclaration :=
  ⟨earlierMarriage, "Gitte", "Amtsgericht Eiche", "Verschollenheit 4", "Todeserklärung 49",
    .occurred issued, .occurred legallyEffective, .occurred (date 2019 6 1), .yes⟩

private def remembrance (who : String) (lifeAt : Moment) (e : Evidence) : KnowledgeOfLife :=
  ⟨key, declaration.order, who, wedding, lifeAt, e⟩

private def remarriage (first second : Evidence) : WeddingReview :=
  ⟨⟨marriage, wedding, asOf, earlierMarriage, "Noah", declaration, .noneThroughWedding .yes, .yes, .yes, .yes⟩,
    remembrance "Noah" issued first, remembrance "Wanda" issued second⟩

private def cancellation : Cancellation :=
  ⟨declaration.order, earlierMarriage, "Gitte", "Aufhebung 25", .occurred (date 2028 11 15), .yes⟩

theorem checked_life_at_legal_effectiveness_does_not_prove_knowledge_at_issuance :
    let trueKnowledge := remarriage .yes .yes
    let wrongTime := {trueKnowledge with otherKnowledge := remembrance "Wanda" legallyEffective .yes}
    let oneLacksIt := remarriage .no .disputed
    active trueKnowledge.rules "new-marriage-may-be-annulled-for-prior-marriage-only-with-mutual-knowledge" &&
    unresolved (wrongTime.bothKnew "bgb.1319.1.1.annulment-for-prior-marriage-requires-both-to-know") &&
    oneLacksIt.previousMarriageDissolved.established &&
    {oneLacksIt with history.cancellation := .cancelled cancellation}.afterCancellation.established &&
    {oneLacksIt with history.cancellation := .cancelled {cancellation with effective := .occurred (date 2027 5 1)}}.previousMarriageDissolved.established false := by decide

theorem the_earlier_marriage_is_already_dissolved_with_a_recorded_later_cancellation :
    let w := remarriage .no .yes
    let before := date 2028 11 10
    let short := {w with history.asOf := before, history.current.asOf := tick before}
    let laterKnown := {short with history.cancellation := .cancelled cancellation}
    let after := {w with history.cancellation := .cancelled cancellation}
    let foreign := {laterKnown with history.cancellation := .cancelled {cancellation with declaration := "Andere Todeserklärung"}}
    short.previousMarriageDissolved.established &&
    laterKnown.previousMarriageDissolved.established &&
    laterKnown.afterCancellation.established false &&
    after.previousMarriageDissolved.established && after.afterCancellation.established &&
    unresolved foreign.previousMarriageDissolved &&
    ((laterKnown.rules.find? (·.id == "remarriage-after-declaration-of-death-dissolves-earlier-marriage")).bind
      (·.eventAt)) == wedding.tick? &&
    ((after.rules.find? (·.id == "earlier-marriage-remains-dissolved-when-declaration-is-set-aside")).bind
      (·.eventAt)) == (date 2028 11 15).tick? := by decide

private def linkedPetition (filed : Moment) : Petition :=
  ⟨key, application.docket, application.id, "Noah", application.court, filed, .yes, .spouse .yes .no⟩

private def timeNote : TimeFile :=
  ⟨key, application.docket, application.id, [], .noneReviewed .yes, .yes, .yes, .yes, application.court,
    .yes, [], 2000, 10⟩

private def special (filed : Moment) : SpecialPetition :=
  ⟨remarriage .no .yes, application.docket, linkedPetition filed,
    ⟨declaration.order, "Gitte", application.id, filed, .yes⟩,
    ⟨key, declaration.order, "Gitte", "Noah", .occurred (date 2028 2 15), .yes⟩, timeNote, none⟩

theorem deadline_uses_actual_continued_life_and_filing_has_exact_person_and_time :
    let filed := special (date 2029 2 15)
    let late := special (date 2029 2 16)
    let court := filed.petition.court
    let checked := {late with timeFile.holidays := [⟨(date 2029 2 15).day, court, .no⟩]}
    filed.ordinary.established && checked.ordinary.established false &&
    {filed with petition.applicant := "Wanda"}.standing.established false &&
    unresolved {filed with living.asAt := date 2029 2 14}.standing &&
    unresolved {filed with discovery.remarrying := "Wanda"}.ordinary := by decide

theorem knowledge_before_the_new_wedding_has_a_separately_open_deadline :
    let filed := special (date 2028 8 1)
    let early := {filed with discovery.learned := .occurred (date 2027 8 15)}
    filed.ordinary.established && early.standing.established && unresolved early.ordinary := by decide

theorem effects_fit_only_the_globally_identical_special_proceeding :
    let e : CorrespondingEffects := ⟨finalOrder, special fileDate, .yes⟩
    e.applies.established &&
    {e with outcome.order.direction := .divorce}.applies.established false &&
    {e with petition := special (date 2028 4 8)}.applies.established false &&
    unresolved {e with decidedOnTheSpecialGroundUnderSection1320 := .unknown}.applies := by decide

#print axioms proper_legal_basis_at_the_exact_finality_without_deciding_a_maintenance_claim
#print axioms the_earlier_partners_maintenance_objection_is_tied_to_the_part_claimed
#print axioms a_threat_by_an_outside_actor_requires_knowledge_by_the_other_spouse
#print axioms gross_unfairness_towards_the_earlier_spouse_does_not_remove_the_housing_referral
#print axioms housing_duty_is_independent_of_compliance_and_prior_union_is_an_additional_factor
#print axioms inheritance_exclusion_uses_the_survivors_wedding_knowledge_before_any_order
#print axioms checked_life_at_legal_effectiveness_does_not_prove_knowledge_at_issuance
#print axioms the_earlier_marriage_is_already_dissolved_with_a_recorded_later_cancellation
#print axioms deadline_uses_actual_continued_life_and_filing_has_exact_person_and_time
#print axioms knowledge_before_the_new_wedding_has_a_separately_open_deadline
#print axioms effects_fit_only_the_globally_identical_special_proceeding

end GermanLegalLean.Independent.AnnulmentEffects2026
