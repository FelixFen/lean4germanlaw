import GermanLegalLean.Statutes.BGB.RelativeSupport

namespace GermanLegalLean.Verification.IndependentRelativeSupport

open GermanLegalLean.BGB

open RelativeSupport

private def contextKey : RelativeSupport.Key := ⟨"Konkretes Unterhaltsbegehren U51","Nora Eberhardt","Gerrit Eberhardt","Kinderunterhalt in der bewerteten Teilhöhe F11"⟩
private def r : RelativeSupport.Review := ⟨contextKey,244,290,.yes⟩
private def parent : Kinship := ⟨r.context,{
  first := contextKey.creditor
  second := contextKey.debtor
  straightPath := ⟨contextKey.creditor,[⟨contextKey.debtor,.yes⟩]⟩
  noStraightLine := .no
  mediatingPathVerified := .yes
}⟩
private def betweenSiblings : Kinship := {parent with family := {
  parent.family with
  straightPath := {}
  sideFirstPath := ⟨contextKey.creditor,[⟨"Andere gemeinsame Bezugsperson als bestätigte Mutter",.yes⟩]⟩
  sideSecondPath := ⟨contextKey.debtor,[⟨"Andere gemeinsame Bezugsperson als bestätigte Mutter",.yes⟩]⟩
  noStraightLine := .yes
}}
private def olderGeneration : Kinship := {parent with family.straightPath :=
  ⟨contextKey.creditor,[⟨"Tatsächlich vermittelnder Elternteil L14",.yes⟩,⟨contextKey.debtor,.yes⟩]⟩}
private def undefinedPath := {parent with family.straightPath := {}, family.noStraightLine := .unknown}
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)
private def actual (cents : Nat) : Measured := ⟨r.context,cents,.yes⟩
private def minor : AgeEvidence := ⟨r.context,15,.yes,.unknown,.unknown,.unknown⟩
private def qualifiedAdult : AgeEvidence := ⟨r.context,20,.yes,.yes,.yes,.yes⟩
private def needed : NeedReview := ⟨r.context,actual 112500,actual 17800,actual 8000,actual 100000,some minor,.unknown,.unknown⟩
private def poverty := {needed with otherwiseUsableResourcesIncludingCapital := actual 1000}
private def means : CapacityReview := ⟨r.context,actual 123000,actual 75000,actual 13000,.unknown⟩
private def meetsAll := {means with usableNetMeansOfTheDebtor := actual 190000}
private def intensive : EnhancedParentalReview := ⟨r.context,.no,.no,some (actual 107000)⟩

theorem lineal_kinship_and_the_need_of_the_minor_enforce_different_statutory_conditions :
    (parent.lineal r).established ∧ parent.degree r = some 1 ∧
    (betweenSiblings.lineal r).established false ∧ ambiguous (undefinedPath.lineal r) ∧
    (olderGeneration.lineal r).established ∧ olderGeneration.degree r = some 2 ∧
    (needed.ordinary r).established false ∧ (needed.protectedMinor parent r).established ∧
    needed.shortfall parent r = some 86700 ∧ (needed.needy olderGeneration r).established false ∧
    ({needed with age := some qualifiedAdult}.needy parent r).established false := by decide

theorem the_ordinary_cap_and_increased_duty_and_their_exceptions_use_different_evidence :
    means.ordinaryPayable needed parent r = some 35000 ∧
    (means.insufficient needed parent r).established ∧ meetsAll.ordinaryPayable needed parent r = some 86700 ∧
    disputed ({meetsAll with cannotMeetTheEntireNeedWithoutRiskToOwnAdequateMaintenance := .yes}.insufficient needed parent r) ∧
    (intensive.owesEqualUse means poverty parent r).established ∧ intensive.pool means poverty parent r = some 107000 ∧
    (intensive.owesEqualUse means {poverty with age := some qualifiedAdult} parent r).established ∧
    (intensive.owesEqualUse means {poverty with age := some {qualifiedAdult with completedYears := 21}} parent r).established false ∧
    (intensive.owesEqualUse means {poverty with age := some {qualifiedAdult with attendingGeneralSchoolEducation := .no}} parent r).established false ∧
    ambiguous ({intensive with otherRelativeLegallyObligatedForThisPortion := .unknown}.owesEqualUse means poverty parent r) ∧
    ({intensive with otherRelativeLegallyObligatedForThisPortion := .yes}.owesEqualUse means poverty parent r).established false ∧
    ({intensive with maintenanceOfThisChildCanBeProvidedFromItsPrincipal := .yes}.owesEqualUse means needed parent r).established false ∧
    (needed.protectedMinor parent r).established :=
  by decide

private def enoughFromIncome : NeedReview := {
  needed with
  earningsFromLabor := actual 107000
  incomeFromAssets := actual 8000
  otherwiseUsableResourcesIncludingCapital := {actual 0 with correctlyAssessedForThisPart := .unknown}
  cannotMaintainSelfWithAllUsableResources := .yes
}
private def noQualitativeAssertion := {enoughFromIncome with cannotMaintainSelfWithAllUsableResources := .unknown}

theorem verified_partial_sources_can_prove_full_coverage_and_a_contrary_assertion_is_disputed :
    (enoughFromIncome.protectedMinor parent r).established false ∧
    disputed (enoughFromIncome.ordinary r) ∧
    disputed (enoughFromIncome.needy parent r) ∧
    enoughFromIncome.shortfall parent r = none ∧
    (noQualitativeAssertion.needy parent r).established false ∧
    noQualitativeAssertion.shortfall parent r = some 0 ∧
    (needed.protectedMinor parent r).established :=
  by decide

#print axioms lineal_kinship_and_the_need_of_the_minor_enforce_different_statutory_conditions
#print axioms the_ordinary_cap_and_increased_duty_and_their_exceptions_use_different_evidence
#print axioms verified_partial_sources_can_prove_full_coverage_and_a_contrary_assertion_is_disputed

end GermanLegalLean.Verification.IndependentRelativeSupport
