import GermanLegalLean.Statutes.BGB.CommunityJointLiability

namespace GermanLegalLean.BGB.IndependentJointLiability

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointLiability
open CommunityJointBusiness (JointEnterprise SpousalConsent BusinessReview)
open CommunitySoleExceptionalPowers (BusinessAction RestrictiveAct ExternalOpposition)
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

private def lateAcquisition : Asset := ⟨spouses,contract.id,"Vermächtnis aus Testament B77",spouses.second,
    "Zuordnung eines Sachvermächtnisses beim Erwerb",.later (.known 245) .yes,.yes,.yes,.yes⟩
private def successionClassification : Classification := ⟨(joint 245).community,lateAcquisition,
  [.transfer ⟨lateAcquisition.id,spouses.second,"Erblasser H1",.known 245,.testamentary "Testament B77" .yes⟩],.yes⟩
private def succession : SuccessionDebt :=
  ⟨.legacy,.known 245,lateAcquisition.id,.jointlyAdministered (joint 245),successionClassification,.yes,.yes⟩
private def considerAcquisition (which : SuccessionDebt) : PoolReview :=
  ⟨debt "Verbindlichkeit aus Erwerb C55",.single (.succession which)⟩

private def special : Classification := ⟨(joint 300).community,
  ⟨spouses,contract.id,"Nicht übertragbares Betriebsrecht K24",spouses.second,"Persönliches Recht",.initial .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def reserved : Classification := {successionClassification with community := (joint 300).community}
private def specialDebt : AssetDebt :=
  ⟨.known 300,special.asset.id,.jointlyAdministered (joint 300),special,.right .yes,.ruledOut .yes,.no⟩
private def propertyLiability (which : AssetDebt) : PoolReview := ⟨debt "Schuldgebiet B63",.single (.privateAsset which)⟩
private def business : JointEnterprise :=
  ⟨joint 300,"Gewerbe M15","Werkzeugvermietung im Stadtgebiet",spouses.second,spouses.first,.known 195,.yes⟩
private def licence : SpousalConsent := ⟨business.other,business.id,"Zustimmung zum Gewerbe",.known 190,.yes⟩
private def authorized : BusinessReview :=
  { enterprise := business
    caseReview := 405
    permission := some licence
    permissionFileComplete := .yes
    restrictionFileComplete := .yes }
private def contractForCreditor : BusinessAction :=
  ⟨business.id,business.operator,creditor,"Vorgang P74 des Werkzeugs",.transaction,.yes⟩
private def restriction : RestrictiveAct := ⟨business.id,business.other,"Widerruf W13",.revocation,.known 275,.yes⟩
private def matchedPublicity : ExternalOpposition :=
  ⟨restriction.id,creditor,contractForCreditor.id,.transaction contractForCreditor.id (.known 300) .yes,
   .checked 300 .yes .no,.excluded .yes,.yes⟩
private def usingFirm (facts : BusinessReview) (act : BusinessAction := contractForCreditor) : AssetDebt :=
  {specialDebt with business := .byCreditorAction facts act special.asset.id .yes .yes}

private def endEvidence : EndReview := .ended contract.id (.known 440) .yes .yes
private def personal : PersonalReview :=
  ⟨accepted,spouses.first,470,endEvidence,.individually spouses.second accepted.debt.id 440 .yes⟩
private def expenseDiscovery := "externe-haftung-fuer-rechtsstreitskosten-trotz-nichtbindenden-urteils"
private def transactionDiscovery := "haftungsweg-bei-rechtsgeschaeft-gemeinschaftlicher-verwaltung-geprueft"
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def disputeFound (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def reported (r : PoolReview) (id : String) : Bool := r.rules.any (fun b => b.id == id && b.supported)

theorem transaction_obligation_accepts_either_scope_bound_route :
    accepted.recoverable.established ∧
    ((compareTransaction {repair with legallyEffectiveForPoolWithoutApproval := .yes}).recoverable).established ∧
    ((compareTransaction repair).recoverable).established false ∧
    isOpen ((compareTransaction {repair with otherSpouseApprovedThisTransaction := .unknown}).recoverable) ∧
    ((compareTransaction {repair with otherSpouseApprovedThisTransaction := .yes} {debt "Werklohn R33" with claimAgainstThisSpouse := .no}).recoverable).established false ∧
    isOpen ((compareTransaction {repair with historical := .jointlyAdministered (joint 261),otherSpouseApprovedThisTransaction := .yes}).recoverable) := by decide

/-- § 1460 erfasst die frühere Handlung nicht. § 1459 kann für die bestehende Forderung trotzdem greifen. -/
theorem pre_community_transaction_remains_a_1459_case :
    (compareTransaction earlierPrivateAct).recoverable.established ∧
    (earlierPrivateAct.scope (debt "Werklohn R33") CommunityJointLiability.transactionSource).established false ∧
    !reported (compareTransaction earlierPrivateAct) transactionDiscovery ∧
    reported (compareTransaction earlierPrivateAct) "vertrag-vor-guetergemeinschaft-als-altverbindlichkeit-beruecksichtigt" := by decide

theorem court_cost_debt_does_not_depend_on_the_underlying_judgment_binding_the_pool :
    costs.recoverable.established ∧ reported costs expenseDiscovery ∧
    (⟨costs.debt,.single (.litigation {lawsuit with owedCostsFromThisSuit := .no})⟩ : PoolReview).recoverable.established false ∧
    (⟨costs.debt,.single (.litigation {lawsuit with judgmentEffectiveForPool := .yes})⟩ : PoolReview).recoverable.established ∧
    !reported (⟨costs.debt,.single (.litigation {lawsuit with judgmentEffectiveForPool := .yes})⟩ : PoolReview) expenseDiscovery := by decide

theorem succession_exclusion_requires_acquisition_as_separate_or_reserved_property :
    (considerAcquisition succession).recoverable.established false ∧
    (considerAcquisition {succession with kind := .estate}).recoverable.established false ∧
    (considerAcquisition {succession with classification.reservations := []}).recoverable.established ∧
    isOpen (considerAcquisition {succession with classification.community := (joint 244).community}).recoverable ∧
    isOpen (considerAcquisition {succession with classification.asset.spouse := spouses.first}).recoverable := by decide

theorem income_exception_distinguishes_reserved_and_special_property :
    (propertyLiability specialDebt).recoverable.established false ∧
    (propertyLiability {specialDebt with usuallyPaidOutOfSpecialPropertyIncome := .yes}).recoverable.established ∧
    (propertyLiability {specialDebt with asset := reserved.asset.id,classification := reserved, connection := .possessionOfThing .yes,usuallyPaidOutOfSpecialPropertyIncome := .yes}).recoverable.established false ∧
    isOpen (propertyLiability {specialDebt with usuallyPaidOutOfSpecialPropertyIncome := .unknown}).recoverable := by decide

theorem business_exception_uses_real_authorization_as_to_this_creditor :
    (propertyLiability (usingFirm authorized)).recoverable.established ∧
    isOpen (propertyLiability (usingFirm authorized {contractForCreditor with third := "anderer Gläubiger"})).recoverable ∧
    (propertyLiability (usingFirm {authorized with restrictions := [restriction],publicity := [matchedPublicity]})).recoverable.established false ∧
    isOpen (propertyLiability (usingFirm {authorized with restrictions := [restriction]})).recoverable ∧
    (propertyLiability (usingFirm {authorized with restrictions := [restriction], publicity := [{matchedPublicity with knowledge := .checked 300 .no .no}]})).recoverable.established := by decide

private def otherSpouseRunsFirm : BusinessReview :=
  { authorized with
    enterprise := {business with operator := spouses.first,other := spouses.second}
    permission := some {licence with spouse := spouses.second} }
private def otherSpousesAction : BusinessAction := {contractForCreditor with operator := spouses.first}

theorem assigned_private_right_can_belong_to_the_other_spouses_business :
    let assigned := usingFirm otherSpouseRunsFirm otherSpousesAction
    (propertyLiability assigned).recoverable.established ∧
    isOpen (propertyLiability {assigned with business := .byCreditorAction otherSpouseRunsFirm otherSpousesAction special.asset.id .unknown .yes}).recoverable ∧
    (propertyLiability {assigned with business := .byCreditorAction otherSpouseRunsFirm otherSpousesAction special.asset.id .no .yes}).recoverable.established false := by decide

theorem costs_and_transaction_routes_are_not_proof_that_a_simultaneous_exclusion_loses :
    let r : PoolReview := ⟨costs.debt,.combined (.litigation lawsuit) (.privateAsset specialDebt) [] .unknown⟩
    isOpen r.recoverable ∧ reported r expenseDiscovery ∧
    ({r with origin := .combined (.litigation lawsuit) (.privateAsset specialDebt) [] .yes}.recoverable).established false := by decide

theorem initial_personal_liability_changes_only_for_the_other_spouse_on_the_exact_end :
    personal.initiallyJointlyLiable.established ∧ personal.discharged.established ∧
    {personal with spouseAssessed := spouses.second}.stillPersonallyLiable.established ∧
    {personal with assessment := 430}.stillPersonallyLiable.established ∧
    isOpen ({personal with decisiveBurden := .individually spouses.second accepted.debt.id 442 .yes}.discharged) ∧
    isOpen ({personal with endHistory := .ended "Fremde Gütergemeinschaft" (.known 440) .yes .yes}.discharged) ∧
    disputeFound ({personal with endHistory := .ended contract.id (.known 400) .yes .yes}.endedBy) ∧
    isOpen ({personal with endHistory := .ended contract.id (.known 440) .yes .unknown}.discharged) := by decide

#print axioms transaction_obligation_accepts_either_scope_bound_route
#print axioms pre_community_transaction_remains_a_1459_case
#print axioms court_cost_debt_does_not_depend_on_the_underlying_judgment_binding_the_pool
#print axioms succession_exclusion_requires_acquisition_as_separate_or_reserved_property
#print axioms income_exception_distinguishes_reserved_and_special_property
#print axioms business_exception_uses_real_authorization_as_to_this_creditor
#print axioms assigned_private_right_can_belong_to_the_other_spouses_business
#print axioms costs_and_transaction_routes_are_not_proof_that_a_simultaneous_exclusion_loses
#print axioms initial_personal_liability_changes_only_for_the_other_spouse_on_the_exact_end

end GermanLegalLean.BGB.IndependentJointLiability
