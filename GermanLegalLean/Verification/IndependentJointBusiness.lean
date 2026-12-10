import GermanLegalLean.Statutes.BGB.CommunityJointBusiness

namespace GermanLegalLean.BGB.IndependentJointBusiness

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointBusiness
open CommunitySoleExceptionalPowers (BusinessAction RestrictiveAct ExternalOpposition)
open MarriageImpediments (Key)

set_option maxRecDepth 33000
set_option maxHeartbeats 50000000

private def spouses : Key := ⟨"Ehe K55", "Annette Kern", "Bruno Brecht"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag K91",.known 100,900,.existing ⟨spouses,100,900,.yes,.yes,.no⟩,.yes,.yes⟩
private def representation (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def attending (who : String) : Appearance := ⟨who,who,"Rathaus N5",.known 100,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Ehevertrag und Gesamtgut",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Rathaus N5","Notarin M","Niederschrift F26",attending spouses.first,attending spouses.second,.yes⟩,
    representation spouses.first,representation spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (date : Tick) : JointManagement :=
  ⟨⟨agreement,date,.yes⟩,.joint "Klausel zur gemeinsamen Verwaltung" .yes⟩
private def enterprise : JointEnterprise :=
  ⟨joint 300,"Betrieb E41","Selbständige Änderungsschneiderei",spouses.second,spouses.first,.known 230,.yes⟩
private def spousalConsent : SpousalConsent :=
  ⟨spouses.first,enterprise.id,"Einwilligung in den Schneidereibetrieb",.known 246,.yes⟩
private def knowledge : SpousalKnowledge := ⟨spouses.first,enterprise.id,.known 252,.yes⟩
private def provider := "Zubehörlieferantin Anke Kruse"
private def purchase : BusinessAction :=
  ⟨enterprise.id,enterprise.operator,provider,"Betriebliche Nähgarnbeschaffung",.transaction,.yes⟩
private def letter : BusinessAction :=
  {purchase with id := "Einseitige Erklärung der Lieferantin an die Ehegatten",matter := .unilateral spouses.second}
private def litigation : BusinessAction := {purchase with id := "Rechtsstreit Nähgarnbeschaffung",matter := .litigation}
private def objection : RestrictiveAct :=
  ⟨enterprise.id,enterprise.other,"Einspruch S11",.objection,.known 273,.yes⟩
private def postedAsOf (time : Tick) : BusinessReview :=
  { enterprise := enterprise
    caseReview := time
    permission := some spousalConsent
    permissionFileComplete := .yes
    restrictionFileComplete := .yes }
private def silent : BusinessReview := {postedAsOf 470 with permission := none,awareness := some knowledge}
private def publicProof : ExternalOpposition :=
  ⟨objection.id,provider,purchase.id,.transaction purchase.id (.known 300) .yes,.checked 300 .yes .no,.excluded .yes,.yes⟩
private def bindingSuit : ExternalOpposition :=
  {publicProof with action := litigation.id, externalSubject := .judgment litigation.id "5 C 30/26" (.known 300) (.known 412) (.known 440) .yes}

private def isOpen (g : Guard) : Bool := !g.established && !g.established false

theorem independent_business_does_not_inherit_power_for_private_orders :
    ((postedAsOf 470).dispenses purchase).established ∧
    ((postedAsOf 470).dispenses litigation).established ∧
    ((postedAsOf 470).dispenses {purchase with arisesOutOfThisBusinessOperation := .no}).established false ∧
    ((postedAsOf 470).dispenses {purchase with enterprise := "Privates Einzelgeschäft"}).established false ∧
    isOpen (({postedAsOf 470 with enterprise.independentlyOperated := .unknown}).dispenses purchase) := by decide

theorem unilateral_incoming_business_notice_has_its_own_relevant_addressee :
    ((postedAsOf 470).dispenses letter).established ∧
    ((postedAsOf 470).addressFits letter).established ∧
    ((postedAsOf 470).addressFits {letter with matter := .unilateral spouses.first}).established false ∧
    isOpen ((postedAsOf 470).addressFits {letter with matter := .unilateral ""}) := by decide

theorem tacit_permission_needs_knowing_the_same_venture_and_complete_no_objection :
    silent.tacit.established ∧
    isOpen ({silent with awareness := some {knowledge with spouse := "Andere Person"}}.tacit) ∧
    isOpen ({silent with awareness := some {knowledge with business := "Nebenbetrieb L93"}}.tacit) ∧
    isOpen ({silent with restrictionFileComplete := .unknown}.tacit) ∧
    {silent with restrictions := [objection]}.tacit.established false := by decide

theorem opposition_against_the_third_party_binds_the_actual_party_and_relevant_date :
    ({silent with restrictions := [objection],publicity := [publicProof]}.publicEffect purchase).established ∧
    isOpen ({silent with restrictions := [objection],publicity := [{publicProof with actor := "Ein anderer Lieferant"}]}.publicEffect purchase) ∧
    ({silent with restrictions := [objection],publicity := [bindingSuit]}.publicEffect litigation).established ∧
    isOpen ({silent with restrictions := [objection],publicity := [{bindingSuit with knowledge := .checked 412 .yes .no}]}.publicEffect litigation) := by decide

private def restoredConsent : SpousalConsent :=
  {spousalConsent with declaration := "Neue betriebsbezogene Einwilligung",effective := .known 281}
private def restored : BusinessReview :=
  {silent with permission := some restoredConsent,restrictions := [objection],publicity := [publicProof]}

theorem later_operative_consent_leaves_a_former_opposition_historical :
    (enterprise.internalRestriction objection).established ∧
    (restored.dispenses purchase).established ∧
    (restored.publicEffect purchase).established false ∧
    (restored.tacit).established false ∧
    isOpen ({restored with permission := some {restoredConsent with effective := .known 273}}.dispenses purchase) ∧
    ({restored with permission := some {restoredConsent with effective := .known 305}}.dispenses purchase).established false := by decide

private def transfer : UnapprovedAct :=
  ⟨joint 500,"Einzelnes Austauschgeschäft L7",spouses.second,spouses.first,.known 500,.yes,.otherTransaction .yes .no⟩
private def claimant := "Anspruchstellerin Keller Werkzeuge"
private def asset := "Industrienähmaschine X73"
private def returnFile (assessment : Tick) : RestitutionEvidence :=
  ⟨transfer.id,contract.id,asset,claimant,assessment,.returnAsset asset .yes⟩
private def gain (assessment : Tick) : PoolGain :=
  ⟨transfer,claimant,asset,.known 520,assessment,.yes,.yes,some (returnFile assessment),.recorded assessment .yes⟩

theorem restitution_requires_distinct_and_bound_proof_of_actual_pool_enrichment :
    (gain 610).restoration.established ∧
    ({gain 610 with advantageEnteredThisPool := .no}.restoration).established false ∧
    ({gain 610 with transaction.consent := .otherTransaction .yes .yes}.restoration).established false ∧
    isOpen ({gain 610 with restitution := some {returnFile 610 with claimant := "Fremde Anspruchstellerin"}}.restoration) ∧
    isOpen ({gain 610 with restitution := none}.restoration) := by decide

theorem old_negative_ratification_does_not_decide_the_later_restitution :
    (gain 575).restoration.established ∧
    isOpen ({gain 610 with ratification := .recorded 575 .yes}.restoration) ∧
    ({gain 610 with ratification := .recorded 610 .no}.restoration).established false ∧
    ({gain 610 with ratification := .recorded 610 .no}.basis).established ∧
    (gain 610).restoration.established := by decide

#print axioms independent_business_does_not_inherit_power_for_private_orders
#print axioms unilateral_incoming_business_notice_has_its_own_relevant_addressee
#print axioms tacit_permission_needs_knowing_the_same_venture_and_complete_no_objection
#print axioms opposition_against_the_third_party_binds_the_actual_party_and_relevant_date
#print axioms later_operative_consent_leaves_a_former_opposition_historical
#print axioms restitution_requires_distinct_and_bound_proof_of_actual_pool_enrichment
#print axioms old_negative_ratification_does_not_decide_the_later_restitution

end GermanLegalLean.BGB.IndependentJointBusiness
