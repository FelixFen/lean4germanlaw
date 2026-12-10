import GermanLegalLean.Statutes.BGB.CommunityInternalCosts

namespace GermanLegalLean.BGB.IndependentInternalCosts

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement CommunitySoleExceptionalPowers
open CommunityDebtLiability CommunityInternalDebts CommunityInternalCosts
open MarriageImpediments (Key)

set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

private def couple : Key := ⟨"Ehe A51", "Amina Kruse", "Jens Schmidt"⟩
private def contract (id : String) (signed : Tick) : MarriageContracts.Contract :=
  ⟨couple, id, .known signed, 750, .existing ⟨couple, signed, 750, .yes, .yes, .no⟩, .yes, .yes⟩
private def attendance (side : String) (date : Tick) : Appearance := ⟨side, side, "Termin A33", .known date, .yes⟩
private def declaration (side : String) : SpouseParticipation :=
  ⟨side,side,.personally,⟨some 45,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement (id : String) (start : Tick) (change : Change := .chooseCommunity) : OperativeAgreement :=
  ⟨contract id start, ⟨id,"Vollständig erfasste ehevertragliche Abrede",.yes,[change],.yes⟩,
    .jointNotarial ⟨id,"Termin A33","Notarin Sander","Urkunde zum Vertrag " ++ id,
      attendance couple.first start,attendance couple.second start,.yes⟩,
    declaration couple.first,declaration couple.second,.noRestrictiveReferrals .yes,.known start,.yes,.yes,.yes⟩
private def firstAgreement := agreement "Erste Gütergemeinschaft" 165
private def firstCommunity : Community := ⟨firstAgreement, 260, .yes⟩
private def generalReview : Community := {firstCommunity with reviewedAt := 660}
private def item : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Acker F32",couple.first,"Eigentum des Gesamtguts am Acker",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def manager : SoleManagement :=
  ⟨generalReview,.sole couple.first "Verwaltungsklausel Q7" .yes,couple.first,couple.second⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rows : List (Branch String)) (id : String) : Bool := rows.any (fun r => r.id == id && r.supported)
private def creditor := "Byzant Metallbau"
private def baseDebt : Debt := ⟨manager,"Schuld D18 aus Gebrauch der privaten Trageanlage",couple.second,creditor,.yes⟩
private def privateAsset : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Trageanlage Z60",couple.second,"Persönliches unübertragbares Recht",
    .later (.known 380) .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def relationship : PrivateRelationship :=
  ⟨firstAgreement.contract.id,privateAsset.asset.id,privateAsset,.known 405,.known 300,.yes,.yes⟩
private def privatePool : PoolDebtReview :=
  ⟨baseDebt,.other "Gesondert bestehende Außenhaftung des Gesamtguts" .yes⟩
private def assigned : InternalDebtReview :=
  ⟨privatePool,.direct (.privateProperty relationship),.ruledOut .yes,.ruledOut .yes⟩
private def costDocket := "Az. Gericht Papenburg E51"
private def costs : LitigationCost := ⟨costDocket,.known 527,.yes,.no⟩
private def poolCosts : PoolDebtReview :=
  ⟨{baseDebt with debt := "Konkrete Verfahrenskosten K4"},.costs costs⟩
private def conduct : Tort := ⟨"Nachbarzaun vorsätzlich beschädigt",couple.second,.known 340,.yes,.unknown⟩
private def prosecuted : CriminalProceeding := ⟨"Aktenzeichen der Strafjustiz N2",couple.second,.known 362,conduct,.yes,.yes⟩
private def foundation : Debt := {baseDebt with debt := "Umstrittene fremde Zaunforderung M17"}
private def file : LitigatedGround := ⟨costDocket,foundation,.tort conduct .yes,.yes,.yes,.unknown⟩
private def preserved : InternalDebtReview := ⟨poolCosts,.litigation file,.ruledOut .yes,.ruledOut .yes⟩
private def internalCostBasis : CostBasis :=
  ⟨poolCosts.debt,costDocket,"Anwaltskosten für den konkret erfassten Streitgegenstand",
    .againstThird couple.second creditor,.known 527,.known 340,
    .sole {manager with community.reviewedAt := 340},.yes⟩
private def internalCosts : CostReview :=
  ⟨internalCostBasis,.personal costDocket .yes,.noneFound .yes,.no,.yes⟩
private def businessCurrent : PoolBusinessDebt :=
  ⟨baseDebt.debt,"Nach der Umstellung für das Gesamtgut betriebener Lastkran",firstAgreement.contract.id,
    660,.right privateAsset.asset.id,.yes,.yes⟩

theorem tort_and_criminal_proceeding_are_bound_to_the_actual_spouse_and_post_start_conduct :
    let direct (t : Tort) : InternalDebtReview := {assigned with ground := .direct (.tort t .yes)}
    let atStart : Tort := {conduct with committed := .known 165}
    (direct conduct).individuallyAssigned.established ∧
    ((direct {conduct with committed := .known 160}).individuallyAssigned).established false ∧
    openGuard (direct atStart).individuallyAssigned ∧
    (direct {atStart with followedStartWithinSameTick := .yes}).individuallyAssigned.established ∧
    ({assigned with ground := .direct (.prosecution prosecuted)}.individuallyAssigned).established ∧
    (({assigned with ground := .direct (.prosecution {prosecuted with initiated := .known 339})}).individuallyAssigned).established false ∧
    (({assigned with ground := .direct (.prosecution {prosecuted with directedAgainst := couple.first})}).individuallyAssigned).established false := by decide

theorem expense_of_separate_property_does_not_override_tort_and_may_override_the_private_relation :
    let charged : SpecialCharges := ⟨privateAsset,privateAsset.asset.id,baseDebt.debt,.yes,.yes⟩
    let attached : InternalDebtReview := {assigned with charge := .linked charged}
    let directTort : InternalDebtReview := {attached with ground := .direct (.tort conduct .yes)}
    (relationship.beforeChange baseDebt).established ∧
    assigned.individuallyAssigned.established ∧
    attached.incomeException.established ∧ attached.individuallyAssigned.established false ∧
    directTort.incomeException.established false ∧ directTort.individuallyAssigned.established ∧
    openGuard ({attached with charge := .linked {charged with debt := "Kosten eines anderen Rechtsgrunds"}}.incomeException) := by decide

theorem external_cost_claim_and_internal_allocation_remain_distinct_and_bound_to_the_same_docket :
    let notJustified : CostReview := {internalCosts with expenditureJustified := .no}
    let favoredJudgment : CostReview := {notJustified with judgmentBindsPool := .yes}
    let irrelevant : CostReview := {internalCosts with matter := .neither .yes}
    let applicablePoolDebt : CostReview := {internalCosts with matter := .debtOfPool costDocket privatePool .yes}
    let otherDocket : CostReview := {applicablePoolDebt with matter := .debtOfPool "Anderer Rechtsstreit" privatePool .yes}
    poolCosts.supportedFromPool.established ∧
    (costs.spansNonbindingJudgment poolCosts.debt).established ∧
    internalCosts.poolBears.established ∧
    notJustified.spouseBears.established ∧
    favoredJudgment.poolBears.established ∧
    irrelevant.poolBears.established false ∧
    applicablePoolDebt.poolBears.established ∧
    openGuard otherDocket.poolBears := by decide

theorem the_prevailing_individual_cost_basis_can_be_retained_and_then_affected_by_its_own_exception :
    let reasoning : CostReview := {internalCosts with preserved := .under1441 preserved}
    let costCharges : SpecialCharges := ⟨privateAsset,privateAsset.asset.id,poolCosts.debt.debt,.yes,.yes⟩
    let afterException : CostReview := {reasoning with preserved := .under1441 {preserved with charge := .linked costCharges}}
    let costsBetween : CostBasis := {internalCostBasis with parties := .betweenSpouses couple.first couple.second}
    let allocation : GeneralCostAllocation := ⟨costsBetween.docket,costsBetween.portion,couple.first,.yes⟩
    reasoning.unaffected.established ∧ reasoning.spouseBears.established ∧ reasoning.poolBears.established false ∧
    afterException.unaffected.established false ∧ afterException.poolBears.established ∧
    (allocation.assigned costsBetween).established ∧
    (allocation.assigned internalCostBasis).established false := by decide

#print axioms tort_and_criminal_proceeding_are_bound_to_the_actual_spouse_and_post_start_conduct
#print axioms expense_of_separate_property_does_not_override_tort_and_may_override_the_private_relation
#print axioms external_cost_claim_and_internal_allocation_remain_distinct_and_bound_to_the_same_docket
#print axioms the_prevailing_individual_cost_basis_can_be_retained_and_then_affected_by_its_own_exception


theorem debt_from_before_private_classification_remains_supported_but_impossible_classification_is_disputed :
    let beforeAcquisition : PrivateRelationship := {relationship with classifiedAsPrivateSince := .known 245}
    let disputedReview : InternalDebtReview := {assigned with ground := .direct (.privateProperty beforeAcquisition)}
    let earliestPossible : PrivateRelationship := {relationship with classifiedAsPrivateSince := .known 380}
    (privateAsset.asset.originAt generalReview) = some 380 ∧ relationship.debtIncurred.time = some 300 ∧
    (relationship.beforeChange baseDebt).established ∧
    (earliestPossible.beforeChange baseDebt).established ∧
    openGuard (beforeAcquisition.fits baseDebt) ∧
    ((beforeAcquisition.fits baseDebt).gaps.any (·.evidence == .disputed)) ∧
    openGuard (beforeAcquisition.beforeChange baseDebt) ∧
    openGuard disputedReview.individuallyAssigned := by decide

theorem the_business_exception_assesses_pool_account_at_the_cause_of_this_debt :
    let whenCaused : PoolBusinessDebt := {businessCurrent with atTime := 300}
    let later : InternalDebtReview := {assigned with business := .linked businessCurrent}
    let matched : InternalDebtReview := {assigned with business := .linked whenCaused}
    let thenNotForPool : InternalDebtReview := {assigned with business := .linked {whenCaused with runForTheAccountOfThePool := .no}}
    let byPossession : InternalDebtReview := {assigned with business := .linked {whenCaused with ground := .possession privateAsset.asset.id}}
    let mereElsewhere : InternalDebtReview := {assigned with business := .linked {whenCaused with debt := "Anderer Anspruch"}}
    relationship.debtIncurred.time = some 300 ∧
    openGuard later.businessException ∧
    openGuard later.individuallyAssigned ∧
    matched.businessException.established ∧
    matched.individuallyAssigned.established false ∧
    thenNotForPool.businessException.established false ∧
    thenNotForPool.individuallyAssigned.established ∧
    byPossession.businessException.established ∧
    openGuard mereElsewhere.businessException := by decide

theorem cost_of_litigating_an_unestablished_debt_needs_a_separate_legal_assessment :
    let underlyingDenied : Debt := {foundation with independentlyEstablishedDebtAgainstExactlyThisSpouse := .no}
    let costsOfAllegation : LitigatedGround := {file with underlying := underlyingDenied}
    let unresolved : InternalDebtReview := {preserved with ground := .litigation costsOfAllegation}
    let accepted : InternalDebtReview := {preserved with
      ground := .litigation {costsOfAllegation with remainsCoveredWithoutEstablishedUnderlyingDebt := .yes}}
    let denied : InternalDebtReview := {preserved with
      ground := .litigation {costsOfAllegation with remainsCoveredWithoutEstablishedUnderlyingDebt := .no}}
    (underlyingDenied.baseline tortSource).established false ∧
    preserved.individuallyAssigned.established ∧
    openGuard (costsOfAllegation.fits poolCosts.debt) ∧
    openGuard unresolved.individuallyAssigned ∧
    accepted.individuallyAssigned.established ∧
    denied.individuallyAssigned.established false := by decide

#print axioms debt_from_before_private_classification_remains_supported_but_impossible_classification_is_disputed
#print axioms the_business_exception_assesses_pool_account_at_the_cause_of_this_debt
#print axioms cost_of_litigating_an_unestablished_debt_needs_a_separate_legal_assessment

end GermanLegalLean.BGB.IndependentInternalCosts
