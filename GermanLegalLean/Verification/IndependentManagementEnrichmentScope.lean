import GermanLegalLean.Statutes.BGB.EnrichmentScope

namespace GermanLegalLean.Verification.IndependentManagementEnrichmentScope

open GermanLegalLean GermanLegalLean.BGB
open BusinessManagementWithoutMandate BusinessManagementBenefits EnrichmentScope
open EnrichmentClaims (Benefit BenefitKey)
open PerformanceBreach (Occurrence)

set_option maxRecDepth 16500
set_option maxHeartbeats 85000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def place : Ref :=
  ⟨"Erhalt eines konkret nutzbaren Zufahrtsrechts","Henrike als tatsächlich Begünstigte","Lothar als Geschäftsführer",
    "Zeitlich begrenztes Recht auf Vermietung einer Zufahrt erhalten"⟩
private def e (name : String) (atTime : Tick) : Occurrence := ⟨name,atTime,.yes⟩
private def managed : Management :=
  ⟨place,e "Geschäft wurde tatsächlich übernommen" 410,730,.objectivelyForeign .yes,⟨.yes,.yes⟩,
    .forAnother (.found place.principal) .yes,.yes⟩
private def refused : EntitlementReview :=
  ⟨⟨place,place.principal,410,.no⟩,⟨place,place.principal,place.subject,410,.actual .yes,.opposes⟩,.noRelevantDuty .yes⟩
private def oldRight : Benefit :=
  ⟨⟨place.operation,"Konkret erlangtes Recht zur Zufahrtsvermietung",place.manager,place.principal⟩,
    .legalPosition,e "Recht geht auf Henrike über" 490,.yes,.yes⟩
private def leaseIncome : Benefit :=
  ⟨⟨"Ausübung des erlangten Rechts an einer bestimmten Zufahrt","58 Euro tatsächlich eingegangener Rechtsfrucht",place.manager,place.principal⟩,
    .money "EUR" (.found 5800),e "Separater Zufluss des Nutzungsentgelts" 550,.yes,.yes⟩
private def managementGround : Restitution :=
  ⟨managed,oldRight,.ordinary refused (.noEffectiveApproval 730 .yes) (.intended .yes),.yes,.unknown⟩
private def exactYield : FurtherBenefit :=
  ⟨oldRight.key,leaseIncome,.fromObtainedRight oldRight.key oldRight.key.subject .yes⟩
private def differentRight : BenefitKey := {oldRight.key with subject := "Recht zur Vermietung einer anderen Zufahrt"}
private def yieldFromOtherRight : FurtherBenefit :=
  {exactYield with kind := .fromObtainedRight differentRight differentRight.subject .yes}
private def approval : Approval :=
  ⟨place,place.principal,.yes,e "Genehmigung wurde später wirksam" 682,.yes,.unknown,.found 682,.unknown,.unknown⟩
private def laterApproved : RestitutionBasis :=
  .managementWithoutMandate {managementGround with route := .ordinary refused (.approved approval) (.intended .yes)}

theorem an_actual_right_based_receipt_follows_the_established_management_ground_and_its_temporal_limits :
    ((RestitutionBasis.managementWithoutMandate managementGround).established 600).established ∧
    (exactYield.included (.managementWithoutMandate managementGround) 600).established ∧
    unresolved (yieldFromOtherRight.included (.managementWithoutMandate managementGround) 600) ∧
    (exactYield.included laterApproved 600).established ∧
    (laterApproved.established 720).established false ∧
    (exactYield.included laterApproved 720).established false ∧
    ({exactYield with acquired.received := e "Ein früherer anderer Zahlungseingang" 480}.included
      (.managementWithoutMandate managementGround) 600).established false :=
  by decide +kernel

private def incompatible := {exactYield with acquired.received := e oldRight.received.name 550}

theorem inconsistent_dates_of_one_positively_established_receipt_are_disputed :
    (exactYield.included (.managementWithoutMandate managementGround) 600).established ∧
    unresolved (incompatible.included (.managementWithoutMandate managementGround) 600) ∧
    (incompatible.included (.managementWithoutMandate managementGround) 600).gaps.any (·.evidence == Evidence.disputed) ∧
    ({exactYield with acquired.received := oldRight.received}.included
      (.managementWithoutMandate managementGround) 600).established :=
  by decide +kernel

#print axioms an_actual_right_based_receipt_follows_the_established_management_ground_and_its_temporal_limits
#print axioms inconsistent_dates_of_one_positively_established_receipt_are_disputed

end GermanLegalLean.Verification.IndependentManagementEnrichmentScope
