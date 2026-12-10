import GermanLegalLean.Statutes.BGB.ElectiveAccruedGains
import GermanLegalLean.Statutes.BGB.CommunityJointManagement

namespace GermanLegalLean.Verification.IndependentElectiveAccruedGains

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration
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

open ElectiveAccruedGains
open MaritalPropertyAdministration (InvalidDispositionClaim)

private def option : Election :=
  ⟨agreement,"Wirksame Wahlklausel G91",.germanFrenchElectiveAccruedGains,.yes,.yes,.activeFromThrough 120 173 .yes⟩
private def litigation : ActRequiringConsent := ⟨spouses,contract.id,"Verfügung V91","Bezeichnetes Grundstück A12",spouses.first,spouses.second,
  "Emily Baden",.disposition,.known 155,320,.yes,.yes,.yes,.yes⟩
private def result : InvalidDispositionClaim :=
  ⟨spouses,litigation.disposition,spouses.second,litigation.third,"Konkret zugeordnetes Recht auf Herausgabe",.yes,.yes⟩
private def transfer : ThirdEffectQuestion :=
  ⟨spouses,contract.id,.transaction "Konkretes Drittgeschäft GT7" (.known 160) .yes,320,.yes,none,.unknown,.unknown,.unknown⟩
private def judicial : ThirdEffectQuestion :=
  {transfer with
    matter := .judgment "Rechtskräftiges Urteil GU9" "23 L 647/26" (.known 202) (.known 230) (.known 260) .yes
    legallyGoverningTimeInTheSpecificLitigation := some 155
    theGoverningTimeInThisLitigationIsLegallyAssigned := .yes}
private def reverseOrders : ThirdEffectQuestion :=
  {judicial with matter := .judgment "Rechtskräftiges Urteil GU9" "23 L 647/26" (.known 202) (.known 230) (.known 210) .yes}
private def sameMark := {judicial with matter := .judgment "Rechtskräftiges Urteil GU9" "23 L 647/26" (.known 202) (.known 230) (.known 230) .yes}
private def disputedFacts (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def openIssue (g : Guard) : Bool := !g.established && !g.established false

theorem the_conditional_election_has_a_precise_effective_time_and_no_result_from_an_unexamined_treaty :
    (option.elected 150).established ∧ (option.elected 115).established false ∧
    openIssue (option.elected 174) ∧
    ({option with validity := .knownInactiveAt 174 .yes}.elected 174).established false ∧
    openIssue ({option with treatyConditionsForThisElectionLegallyReviewed := .unknown}.elected 150) ∧
    ({option with regime := .differentMatrimonialRegime}.elected 150).established false := by decide

theorem the_litigating_spouse_and_the_defendant_belong_to_the_same_void_disposition :
    (litigation.otherSpouseMayAssert option result).established ∧
    (litigation.otherSpouseMayAssert option {result with claimant := spouses.first}).established false ∧
    (litigation.otherSpouseMayAssert option {result with defendant := "Eine andere Person"}).established false ∧
    (litigation.otherSpouseMayAssert option {result with requiredConsentStillAbsentWhenJudiciallyAsserted := .no}).established false ∧
    openIssue ({litigation with consentLegallyRequiredForThisActUnderTreaty := .unknown}.otherSpouseMayAssert option result) := by decide

theorem the_governing_time_of_the_election_is_separate_from_a_consistent_judicial_timeline :
    (transfer.excludesSection1412 option).established ∧
    (judicial.excludesSection1412 option).established ∧
    disputedFacts (reverseOrders.excludesSection1412 option) ∧
    openIssue (reverseOrders.excludesSection1412 option) ∧
    openIssue (sameMark.excludesSection1412 option) ∧
    ({sameMark with finalityFollowedRulingWithinSameTick := .yes}.excludesSection1412 option).established ∧
    openIssue ({judicial with legallyGoverningTimeInTheSpecificLitigation := none}.excludesSection1412 option) := by decide

#print axioms the_conditional_election_has_a_precise_effective_time_and_no_result_from_an_unexamined_treaty
#print axioms the_litigating_spouse_and_the_defendant_belong_to_the_same_void_disposition
#print axioms the_governing_time_of_the_election_is_separate_from_a_consistent_judicial_timeline

end GermanLegalLean.Verification.IndependentElectiveAccruedGains
