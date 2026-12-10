import GermanLegalLean.Statutes.BGB.CommunityDebtLiability

namespace GermanLegalLean.BGB.IndependentDebtLiability

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement CommunitySoleExceptionalPowers
open CommunityDebtLiability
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
private def creditor := "Holzhandlung Maurer"
private def presentOtherDebt : Debt := ⟨manager,"Zum Geschäft zugeordnete Werklohnforderung",couple.second,creditor,.yes⟩
private def presentManagerDebt : Debt := {presentOtherDebt with debtor := couple.first}
private def atMoment : SoleManagement := {manager with community.reviewedAt := 340}
private def transaction : TransactionDebt := ⟨"Werkvertrag D91",couple.second,.known 340,.sole atMoment,.yes,.no,.no⟩
private def switched : SoleManagement := ⟨generalReview,.sole couple.second "Ab jetzt verwaltet Jens" .yes,couple.second,couple.first⟩
private def historicallySole : TransactionDebt := {transaction with party := couple.first}
private def sameFirstDebtorAfterChange : Debt := {presentManagerDebt with management := switched}
private def sameSecondDebtorAfterChange : Debt := {presentOtherDebt with management := switched}
private def protectedRight (owner : String) (review : Tick) : Classification := ⟨
  {generalReview with reviewedAt := review},
  ⟨couple,firstAgreement.contract.id,"Sondergut R8",owner,"Unübertragbares persönliches Nutzungsrecht",.later (.known 340) .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def inherited : SuccessorDebt := ⟨.estate,"Nachlass D5",.known 340,.sole atMoment,protectedRight couple.second 340,.yes,.yes⟩
private def privateRight : AssetDebt := ⟨.known 340,.sole atMoment,"Sondergut R8",protectedRight couple.second 340,.right .yes,.ruledOut .yes,.no⟩
private def costs : LitigationCost := ⟨"Az. K71",.known 448,.yes,.no⟩
private def lawsuitDebt : PoolDebtReview := ⟨presentOtherDebt,.costs costs⟩
private def throughManagement : PersonalPoolDebt := ⟨lawsuitDebt,730,.stillContinues .yes,.unknown⟩

private def enterprise : Enterprise := ⟨manager,"Betrieb W67",couple.second,"Werkstatt Jens Schmidt",.known 360,.yes⟩
private def permit : ManagerConsent := ⟨couple.first,enterprise.id,"Einwilligung B12",.known 365,.yes⟩
private def transactionAction : BusinessAction := ⟨enterprise.id,enterprise.operator,creditor,"Betriebsgeschäft C10",.transaction,.yes⟩
private def operatingWithConsent : BusinessReview := ⟨enterprise,some permit,.yes,none,[],[],.yes⟩
private def restriction : RestrictiveAct := ⟨enterprise.id,manager.manager,"Interner Widerruf H7",.revocation,.known 415,.yes⟩
private def knowledge (received : Evidence) : ExternalOpposition := ⟨restriction.id,creditor,transactionAction.id,
  .transaction transactionAction.id (.known 660) .yes,.checked 660 received .no,.excluded .yes,.yes⟩
private def internalOnly : BusinessReview := {operatingWithConsent with restrictions := [restriction],publicity := [knowledge .no]}
private def businessRight : AssetDebt := {privateRight with
  arose := .known 660
  roleAtAccrual := .sole manager
  classification := protectedRight couple.second 660
  business := .assigned operatingWithConsent privateRight.subject .yes (.governedBy1412 transactionAction .yes)}
private def externalDebt : PoolDebtReview := ⟨presentOtherDebt,.asset businessRight⟩

theorem timely_transactions_with_any_statutory_ground_are_distinct_from_precommunity_transactions :
    (transaction.admitted presentOtherDebt).established false ∧
    ({transaction with managerConsentedToThisTransaction := .yes}.admitted presentOtherDebt).established ∧
    ({transaction with effectiveForPoolWithoutManagerConsent := .yes}.admitted presentOtherDebt).established ∧
    (historicallySole.admitted presentManagerDebt).established ∧
    openGuard ({transaction with managerConsentedToThisTransaction := .unknown}.admitted presentOtherDebt) ∧
    ({transaction with undertaken := .known 160}.admitted presentOtherDebt).established ∧
    ({transaction with undertaken := .known 661}.admitted presentOtherDebt).established false := by decide

theorem litigation_costs_and_judgments_are_distinct_including_unknown_judgment_effect :
    lawsuitDebt.supportedFromPool.established ∧
    (costs.spansNonbindingJudgment presentOtherDebt).established ∧
    ({lawsuitDebt with origin := .costs {costs with judgmentOperativeAgainstPool := .unknown}}.supportedFromPool).established ∧
    ({lawsuitDebt with origin := .costs {costs with costEvent := .known 665}}.supportedFromPool).established false ∧
    openGuard ({lawsuitDebt with origin := .costs {costs with owedCostsFromExactlyThisSuit := .unknown}}.supportedFromPool) ∧
    ({costs with judgmentOperativeAgainstPool := .yes}.spansNonbindingJudgment presentOtherDebt).established false := by decide

theorem end_of_community_and_allocation_of_debt_deactivate_the_distinct_joint_debt :
    let ended : EndHistory := .ended firstAgreement.contract.id (.known 690) .yes
    let alloc : PersonalPoolDebt := {throughManagement with endHistory := ended,chargedToOtherAmongSpouses := .yes}
    throughManagement.personallyLiable.established ∧ alloc.initialPersonalDebt.established ∧
    alloc.discharged.established ∧ alloc.personallyLiable.established false ∧
    ({alloc with chargedToOtherAmongSpouses := .no}.personallyLiable).established ∧
    openGuard ({alloc with chargedToOtherAmongSpouses := .unknown}.personallyLiable) ∧
    ({alloc with assessment := 685}.personallyLiable).established ∧
    ({alloc with pool.debt := presentManagerDebt}.initialPersonalDebt).established false := by decide

theorem separate_property_may_exclude_estate_or_legacy_debts_only_for_the_assessed_acquisition :
    (inherited.excluded presentOtherDebt).established ∧
    ({inherited with kind := .legacy}.excluded presentOtherDebt).established ∧
    openGuard ({inherited with acquisition := .known 339}.excluded presentOtherDebt) ∧
    ({inherited with debtArisesFromThisAcquisition := .no}.excluded presentOtherDebt).established false ∧
    ({inherited with classification.asset.transferableThroughLegalTransaction := .yes}.excluded presentOtherDebt).established false ∧
    openGuard ({inherited with assessmentCoversThisSuccession := .unknown}.excluded presentOtherDebt) := by decide

theorem separate_property_expense_and_independent_operation_each_except_the_exclusion :
    (privateRight.excluded presentOtherDebt).established ∧
    ({privateRight with causation := .possessionOfThing .yes}.excluded presentOtherDebt).established ∧
    ({privateRight with belongsToUsuallyIncomeFundedSpecialCharges := .yes}.chargesException presentOtherDebt).established ∧
    ({privateRight with belongsToUsuallyIncomeFundedSpecialCharges := .yes}.excluded presentOtherDebt).established false ∧
    (businessRight.businessException presentOtherDebt).established ∧
    (businessRight.excluded presentOtherDebt).established false ∧
    openGuard ({businessRight with business := .assigned operatingWithConsent "Ganz fremder Gegenstand" .yes (.governedBy1412 transactionAction .yes)}.excluded presentOtherDebt) ∧
    ({privateRight with causation := .possessionOfThing .no}.privateGround presentOtherDebt).established false := by decide

#print axioms timely_transactions_with_any_statutory_ground_are_distinct_from_precommunity_transactions
#print axioms litigation_costs_and_judgments_are_distinct_including_unknown_judgment_effect
#print axioms end_of_community_and_allocation_of_debt_deactivate_the_distinct_joint_debt
#print axioms separate_property_may_exclude_estate_or_legacy_debts_only_for_the_assessed_acquisition
#print axioms separate_property_expense_and_independent_operation_each_except_the_exclusion


theorem the_historical_manager_is_used_even_after_a_change_and_missing_roles_remain_open :
    let wrongTime : SoleManagement := {atMoment with community.reviewedAt := 345}
    let withLateAuthority : TransactionDebt := {historicallySole with roleAtAct := .sole wrongTime}
    let legacyUnknown : SuccessorDebt := {inherited with roleAtAcquisition := .unknown}
    let rightJoint : AssetDebt := {privateRight with roleAtAccrual := .joint .yes}
    atMoment.manager = couple.first ∧
    (atMoment.authority managerActionSource).established ∧
    (switched.authority managerActionSource).established ∧
    (historicallySole.managerAction presentManagerDebt).established ∧
    (historicallySole.managerAction sameFirstDebtorAfterChange).established ∧
    (transaction.managerAction presentOtherDebt).established false ∧
    (transaction.managerAction sameSecondDebtorAfterChange).established false ∧
    (inherited.excluded presentOtherDebt).established ∧
    (inherited.excluded sameSecondDebtorAfterChange).established ∧
    (privateRight.privateGround presentOtherDebt).established ∧
    (privateRight.privateGround sameSecondDebtorAfterChange).established ∧
    openGuard (withLateAuthority.admitted sameFirstDebtorAfterChange) ∧
    openGuard (legacyUnknown.excluded sameSecondDebtorAfterChange) ∧
    openGuard (rightJoint.privateGround sameSecondDebtorAfterChange) := by decide

theorem a_publicly_ineffective_revocation_keeps_the_exception_only_for_the_qualified_creditor_file :
    let branch : AssetDebt := {businessRight with
      business := .assigned internalOnly businessRight.subject .yes (.governedBy1412 transactionAction .yes)}
    let other : Debt := {presentOtherDebt with creditor := "Nicht geprüfter anderer Gläubiger"}
    let opposable : BusinessReview := {internalOnly with publicity := [knowledge .yes]}
    let affected : AssetDebt := {branch with
      business := .assigned opposable businessRight.subject .yes (.governedBy1412 transactionAction .yes)}
    let independent : AssetDebt := {branch with
      business := .assigned opposable businessRight.subject .yes (.separateAssessment .yes)}
    let independentOpen : AssetDebt := {branch with
      business := .assigned opposable businessRight.subject .yes (.separateAssessment .unknown)}
    (internalOnly.objection (fun r => r.internal enterprise)).established ∧
    (internalOnly.publicEffect transactionAction).established false ∧
    (internalOnly.dispenses transactionAction).established ∧
    (branch.businessException presentOtherDebt).established ∧
    ({externalDebt with origin := .asset branch}.supportedFromPool).established ∧
    openGuard (branch.businessException other) ∧
    (affected.businessException presentOtherDebt).established false ∧
    ({externalDebt with origin := .asset affected}.supportedFromPool).established false ∧
    (independent.businessException presentOtherDebt).established ∧
    openGuard (independentOpen.businessException presentOtherDebt) := by decide

theorem concurrent_statutory_ground_and_exception_are_both_reported_without_a_false_final_result :
    let approved : TransactionDebt := {transaction with managerConsentedToThisTransaction := .yes}
    let both : PoolDebtReview := ⟨presentOtherDebt,.concurrentTransactionAndAsset approved privateRight⟩
    (approved.managerConsent presentOtherDebt).established ∧
    (privateRight.excluded presentOtherDebt).established ∧
    supported both.rules "rechtsgeschaeft-mit-zustimmung-des-verwalters" ∧
    supported both.rules "keine-gesamtgutshaftung-fuer-schuld-aus-vorbehalts-oder-sondergut" ∧
    supported both.rules "ueberschneidung-von-rechtsgeschaeft-und-vermoegensbezug" ∧
    openGuard both.supportedFromPool := by decide

#print axioms the_historical_manager_is_used_even_after_a_change_and_missing_roles_remain_open
#print axioms a_publicly_ineffective_revocation_keeps_the_exception_only_for_the_qualified_creditor_file
#print axioms concurrent_statutory_ground_and_exception_are_both_reported_without_a_false_final_result


theorem two_confirmed_sole_managers_at_the_same_mark_are_disputed_until_time_is_resolved :
    let conflicting : Debt := {sameFirstDebtorAfterChange with management.community.reviewedAt := 340}
    let consistent : Debt := {sameFirstDebtorAfterChange with management := atMoment}
    let disputed : PoolDebtReview := ⟨conflicting,.transaction historicallySole⟩
    let resolvedSameRole : PoolDebtReview := ⟨consistent,.transaction historicallySole⟩
    let resolvedLaterTime : PoolDebtReview := ⟨sameFirstDebtorAfterChange,.transaction historicallySole⟩
    openGuard disputed.supportedFromPool ∧
    (disputed.supportedFromPool.gaps.any (·.evidence == .disputed)) ∧
    resolvedSameRole.supportedFromPool.established ∧ resolvedLaterTime.supportedFromPool.established := by decide

#print axioms two_confirmed_sole_managers_at_the_same_mark_are_disputed_until_time_is_resolved

end GermanLegalLean.BGB.IndependentDebtLiability
