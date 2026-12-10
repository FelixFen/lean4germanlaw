import GermanLegalLean.Statutes.BGB.CommunityJointLitigationCosts

namespace GermanLegalLean.BGB.IndependentJointInternal

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointLiability
open CommunityJointLitigationCosts
open CommunityJointInternalDebts (InternalDebtReview)
open CommunityInternalDebts (Tort CriminalProceeding PrivateRelationship PoolBusinessDebt SpecialCharges)
open CommunityInternalCosts (GeneralCostAllocation)
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def creditor := "Gläubigerin Tannen GmbH"
private def debt (id : String) : Debt := ⟨joint 405,id,spouses.second,creditor,.yes⟩
private def repair : TransactionDebt :=
  ⟨"Reparaturauftrag R33",spouses.second,spouses.first,.known 260,.jointlyAdministered (joint 260),.yes,.no,.no⟩
private def compareTransaction (act : TransactionDebt) (which : Debt := debt "Werklohn R33") : PoolReview :=
  ⟨which,.single (.transaction act)⟩
private def accepted : PoolReview := compareTransaction {repair with otherSpouseApprovedThisTransaction := .yes}
private def earlierPrivateAct := {repair with undertaken := .known 111,historical := .unknown}
private def lawsuit : LitigationCost := ⟨"Kammer 6, Verfahren 12 C 24/26",.known 294,.yes,.no⟩
private def costs : PoolReview := ⟨debt "Gerichtskosten K663",.single (.litigation lawsuit)⟩

private def wrongdoer : Tort := ⟨"Sachbeschädigung an fremdem Gerät",spouses.second,.known 183,.yes,.unknown⟩
private def charge : CriminalProceeding := ⟨"Verfahren 9 Js 85/26",spouses.second,.known 211,wrongdoer,.yes,.yes⟩
private def otherGround (name : String) : PoolReview := ⟨debt name,.single (.other "Selbständig geprüfte Außenhaftung" .yes)⟩
private def directWrong : InternalDebtReview := ⟨otherGround "Verbindlichkeit R25",.direct (.tort wrongdoer .yes),.unknown,.unknown⟩
private def prosecution : InternalDebtReview := {directWrong with ground := .direct (.prosecution charge)}
private def special : Classification := ⟨(joint 405).community,
  ⟨spouses,contract.id,"Persönliches Recht A50",spouses.second,"Recht als Sondergut",.initial .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def relationAt (when : Tick) : PrivateRelationship :=
  ⟨contract.id,special.asset.id,special,.known 151,.known when,.yes,.yes⟩
private def privateDebt := otherGround "Privatrecht P46"
private def linked : InternalDebtReview :=
  ⟨privateDebt,.direct (.privateProperty (relationAt 108)),.ruledOut .yes,.ruledOut .yes⟩
private def usualCost : SpecialCharges := ⟨special,special.asset.id,privateDebt.debt.id,.yes,.yes⟩
private def businessCase : PoolBusinessDebt := ⟨privateDebt.debt.id,"Rechtsservice R29",contract.id,176,.right special.asset.id,.yes,.yes⟩
private def costsBasis : CostBasis :=
  ⟨costs.debt,lawsuit.docket,"Kostenposition F12",.againstThird spouses.second "Amtlicher Anspruchsteller T1",.known 294,.known 280,
    .jointlyAdministered (joint 280),.yes⟩
private def permittedJudgment : CostsReview :=
  ⟨costsBasis,.neither .yes,.noneFound .yes,.examined lawsuit.docket 405 .yes,.no⟩
private def noEffect : CostsReview := {permittedJudgment with judgment := .examined lawsuit.docket 405 .no}
private def proceeds : InternalDebtReview := ⟨costs,
  .litigation ⟨lawsuit.docket,costsBasis.portion,directWrong.pool.debt,.tort wrongdoer .yes,.yes,.yes,.unknown⟩,
  .ruledOut .yes,.ruledOut .yes⟩
private def interSpouse : CostBasis := {costsBasis with parties := .betweenSpouses spouses.second spouses.first}
private def generalLaws : GeneralCostAllocation := ⟨interSpouse.docket,interSpouse.portion,spouses.first,.yes⟩
private def isOpen (g : Guard) : Bool := !g.established && !g.established false

theorem tort_and_prosecution_require_the_actual_actor_and_order :
    directWrong.individuallyAssigned.established ∧ prosecution.individuallyAssigned.established ∧
    ({prosecution with ground := .direct (.prosecution {charge with directedAgainst := spouses.first})}.individuallyAssigned).established false ∧
    ({directWrong with ground := .direct (.tort {wrongdoer with committed := .known 119} .yes)}.individuallyAssigned).established false ∧
    isOpen ({directWrong with ground := .direct (.tort {wrongdoer with committed := .known 120} .yes)}.individuallyAssigned) := by decide

theorem older_private_debt_and_separately_bounded_income_or_business_exceptions :
    linked.individuallyAssigned.established ∧
    ({linked with charge := .linked usualCost}.incomeException).established ∧
    ({linked with charge := .linked usualCost}.individuallyAssigned).established false ∧
    ({directWrong with charge := .linked {usualCost with debt := directWrong.pool.debt.id}}.individuallyAssigned).established ∧
    ({linked with ground := .direct (.privateProperty (relationAt 176)),business := .linked businessCase}.businessException).established ∧
    isOpen ({linked with ground := .direct (.privateProperty (relationAt 176)),business := .linked {businessCase with atTime := 405}}.individuallyAssigned) := by decide

theorem general_cost_allocation_in_an_inter_spouse_case_follows_the_actual_cost_portion :
    (interSpouse.allocationByGeneralRules generalLaws).established ∧
    isOpen (interSpouse.allocationByGeneralRules {generalLaws with portion := "Andere Reisekosten"}) ∧
    (costsBasis.allocationByGeneralRules generalLaws).established false := by decide

theorem third_party_costs_depend_on_either_binding_judgment_or_justified_specific_matter :
    permittedJudgment.poolBears.established ∧ noEffect.spouseBears.established ∧
    ({noEffect with matter := .personal costsBasis.docket spouses.second .yes,expenditureJustified := .yes}.poolBears).established ∧
    ({noEffect with matter := .personal costsBasis.docket spouses.second .yes,expenditureJustified := .no}.poolBears).established false ∧
    isOpen ({noEffect with judgment := .examined "Fremder Rechtsstreit" 405 .yes}.poolBears) := by decide

theorem preserved_special_burden_prevents_assigning_the_same_portion_to_the_pool :
    proceeds.individuallyAssigned.established ∧
    ({permittedJudgment with preserved := .accordingTo1463 proceeds}.spouseBears).established ∧
    ({permittedJudgment with preserved := .accordingTo1463 proceeds}.poolBears).established false ∧
    isOpen ({permittedJudgment with basis.portion := "Anderer Kostenanteil",preserved := .accordingTo1463 proceeds}.poolBears) := by decide

/-- Die Sonderzuordnung einer anderen Gläubigerin lässt die konkrete Kostenposition offen. -/
theorem preserved_allocation_depends_on_the_actual_creditor_of_the_cost_debt :
    let foreignCreditorsPortion := {proceeds with pool.debt.creditor := "Fremder Kostengläubiger"}
    foreignCreditorsPortion.individuallyAssigned.established ∧
    isOpen ({permittedJudgment with preserved := .accordingTo1463 foreignCreditorsPortion}.spouseBears) ∧
    isOpen ({permittedJudgment with preserved := .accordingTo1463 foreignCreditorsPortion}.poolBears) := by decide

#print axioms tort_and_prosecution_require_the_actual_actor_and_order
#print axioms older_private_debt_and_separately_bounded_income_or_business_exceptions
#print axioms general_cost_allocation_in_an_inter_spouse_case_follows_the_actual_cost_portion
#print axioms third_party_costs_depend_on_either_binding_judgment_or_justified_specific_matter
#print axioms preserved_special_burden_prevents_assigning_the_same_portion_to_the_pool
#print axioms preserved_allocation_depends_on_the_actual_creditor_of_the_cost_debt

end GermanLegalLean.BGB.IndependentJointInternal
