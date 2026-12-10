import GermanLegalLean.Statutes.BGB.RelativeNeedsAndHardship

namespace GermanLegalLean.Verification.IndependentRelativeNeeds

open GermanLegalLean.BGB

open RelativeSupport RelativeNeedsAndHardship
open KinshipAndParentage (Event)

private def r : RelativeSupport.Review :=
  ⟨⟨"Bedarfsposition R24","Nelda Kruse","Jan Kruse","Unterhalt zum gemeinsamen entscheidenden Monat"⟩,520,750,.yes⟩
private def parent : Kinship := ⟨r.context,{
  first := r.key.creditor
  second := r.key.debtor
  straightPath := ⟨r.key.creditor,[⟨r.key.debtor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes
}⟩
private def grandparent : Kinship :=
  {parent with family.straightPath := ⟨r.key.creditor,[⟨"Vermittelnder Elternteil",.yes⟩,⟨r.key.debtor,.yes⟩]⟩}
private def money (cents : Nat) : Measured := ⟨r.context,cents,.yes⟩
private def age (n : Nat) : AgeEvidence := ⟨r.context,n,.yes,.unknown,.unknown,.unknown⟩
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false

private def cost (label : String) (kind : NeedKind) (cents : Nat) (qualified : Evidence) : Cost :=
  ⟨r.context,label,kind,.yes,qualified,some (money cents)⟩
private def living := cost "Angemessene Kosten für Wohnung und Ernährung" .generalLiving 87000 .unknown
private def vocational := cost "Rechtlich berufsbezogen gebotene Ausbildung" .professionalPreparation 21000 .yes
private def rearing := cost "Gesondert ermittelte Kindererziehungskosten" .upbringing 11600 .yes
private def budget : NeedBudget :=
  ⟨⟨r.context,"Verifizierte Lebensstellung in genau dieser Beziehung",.yes⟩,[living,vocational,rearing],.yes⟩

theorem living_needs_count_training_and_rearing_only_to_the_legally_qualified_extent :
    budget.exactCents parent r = some 119600 ∧
    ({budget with entries := [living,living,vocational,rearing]}.exactCents parent r) = some 119600 ∧
    ({budget with entries := [living,{vocational with trainingAppropriateOrUpbringingNeededAsApplicable := .no},rearing]}.exactCents parent r) = some 98600 ∧
    ({budget with entries := [living,vocational,{rearing with amount := none}]}.floorCents parent r) = some 108000 ∧
    ({budget with entries := [living,vocational,{rearing with amount := none}]}.exactCents parent r) = none := by decide

private def injury : InjuryExpense :=
  ⟨r.context,"Tatsächlich unfallbezogene Aufwendungen für die physische Rehabilitation",.yes,.yes,.yes,money 11000,none,.unknown⟩
private def normalAbove := {injury with actualCosts := some (money 12000)}
private def trulyLower := {injury with actualCosts := some (money 9000),contraryCostEstablishedAsFullLegalProof := .yes}
private def contestedAbove := {normalAbove with contraryCostEstablishedAsFullLegalProof := .disputed}

theorem the_injury_cost_presumption_requires_social_benefits_for_that_cost_and_accepts_full_rebuttal :
    injury.lowerBound r = some 11000 ∧
    normalAbove.lowerBound r = some 11000 ∧ (normalAbove.rebutted r).established false ∧
    trulyLower.lowerBound r = none ∧ (trulyLower.rebutted r).established ∧
    ({injury with socialPaymentUsedForThisExpense := .no}.presumed r).established false ∧
    ambiguous ({injury with thisExpenseArisesLegallyFromThatDamage := .unknown}.presumed r) := by decide

theorem conflicting_rebuttal_for_the_same_verified_injury_expense_remains_disputed :
    ambiguous (contestedAbove.presumed r) ∧ ambiguous (contestedAbove.rebutted r) ∧
    (contestedAbove.presumed r).gaps.any (·.evidence == Evidence.disputed) ∧
    (contestedAbove.rebutted r).gaps.any (·.evidence == Evidence.disputed) := by decide

private def ordinaryWrong : HardshipGround :=
  .severeWrong "Legally reviewed act A3" (Event.known 440) (.closeRelative "Tanja Kruse" .yes) .yes .yes .yes
private def previousDuty : AtClaim :=
  ⟨⟨"Frühere Pflicht",r.key.debtor,r.key.creditor,"Kinderbetreuungsunterhalt damaliger Zeitraum"⟩,360⟩
private def withheld : HardshipGround := .grossNeglect previousDuty .yes .yes
private def immorallyCaused : HardshipGround := .selfCausedNeed "Belegte Ursache U3" .yes .yes
private def hardship : HardshipReview :=
  ⟨r.context,.yes,some (money 86000),some (age 28),[ordinaryWrong],.yes,.no,.yes,some (money 21000),.unknown⟩
private def recourse : ProposedRecourse := ⟨r.context,"Ursprünglich nachrangige Verwandte S28",.yes⟩

theorem only_the_actor_and_concrete_reciprocal_duty_qualify_and_the_amount_does_not_shift :
    (immorallyCaused.holds r).established ∧ (withheld.holds r).established ∧
    ((HardshipGround.grossNeglect {previousDuty with key.creditor := "Fremder damaliger Berechtigter"} .yes .yes).holds r).established false ∧
    (ordinaryWrong.holds r).established ∧
    ((HardshipGround.severeWrong "Andere Tat F3" (Event.known 460) .other .yes .yes .yes).holds r).established false ∧
    hardship.amount parent r = some 21000 ∧ (recourse.blocked hardship parent r).established ∧
    (recourse.blocked {hardship with contribution := some (money 86000)} parent r).established false ∧
    ({recourse with actuallyOnlyProposedOnAccountOfThisRestriction := .no}.blocked hardship parent r).established false := by decide

theorem grandparent_is_outside_the_exception_for_minor_children_of_the_actual_parent :
    let minor := {hardship with ageOfCreditor := some (age 17)}
    (minor.parentException parent r).established ∧ (minor.base parent r).established false ∧
    (minor.parentException grandparent r).established false ∧ minor.amount grandparent r = some 21000 ∧
    ({hardship with claimingSupportWouldBeGrosslyUnfair := .yes}.amount parent r) = some 0 := by decide

theorem qualitative_actual_restriction_prevents_substitution_before_exact_amounts_and_respects_contrary_evidence :
    let knownRestriction := {hardship with contribution := none,sameClaimActuallyRestrictedUnderThisHardshipProvision := .yes}
    let unchanged := {hardship with contribution := some (money 86000),sameClaimActuallyRestrictedUnderThisHardshipProvision := .yes}
    (knownRestriction.equity parent r).established ∧
    knownRestriction.amount parent r = none ∧
    (knownRestriction.reduced parent r).established ∧ (recourse.blocked knownRestriction parent r).established ∧
    ambiguous (recourse.blocked unchanged parent r) ∧ (recourse.blocked unchanged parent r).gaps.any (·.evidence == Evidence.disputed) ∧
    ambiguous (recourse.blocked {knownRestriction with sameClaimActuallyRestrictedUnderThisHardshipProvision := .unknown} parent r) := by decide

private def impossibleReduction := {hardship with contribution := some (money 90000),sameClaimActuallyRestrictedUnderThisHardshipProvision := .yes}

theorem a_claimed_reduction_does_not_overwrite_the_opposite_measured_increase :
    ambiguous (impossibleReduction.equity parent r) ∧
    (impossibleReduction.equity parent r).gaps.any (·.evidence == Evidence.disputed) ∧
    ambiguous (recourse.blocked impossibleReduction parent r) ∧
    (recourse.blocked impossibleReduction parent r).gaps.any (·.evidence == Evidence.disputed) := by decide

#print axioms living_needs_count_training_and_rearing_only_to_the_legally_qualified_extent
#print axioms a_claimed_reduction_does_not_overwrite_the_opposite_measured_increase
#print axioms the_injury_cost_presumption_requires_social_benefits_for_that_cost_and_accepts_full_rebuttal
#print axioms conflicting_rebuttal_for_the_same_verified_injury_expense_remains_disputed
#print axioms only_the_actor_and_concrete_reciprocal_duty_qualify_and_the_amount_does_not_shift
#print axioms grandparent_is_outside_the_exception_for_minor_children_of_the_actual_parent
#print axioms qualitative_actual_restriction_prevents_substitution_before_exact_amounts_and_respects_contrary_evidence

end GermanLegalLean.Verification.IndependentRelativeNeeds
