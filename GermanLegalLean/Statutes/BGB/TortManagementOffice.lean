import GermanLegalLean.Statutes.BGB.TortMultipleDebtors

namespace GermanLegalLean.BGB.TortManagementOffice

open TortFoundations (IncidentKey)
open OfficialDutyLiability (OfficialClaim EntrustedPublicOffice)
open TortMultipleDebtors (LiabilityPosition JointExposure)
open SuretyAgreement (fact gap)

abbrev appointmentSource := "bgb.841.1.internal_allocation_for_official_appointment_of_the_manager"
abbrev oversightSource := "bgb.841.1.internal_allocation_for_official_supervision_of_the_management"
abbrev assentSource := "bgb.841.1.internal_allocation_for_official_approval_of_management_transactions"

inductive ManagementDuty where
  | appointment
  | supervision
  | assent (legalTransaction : String)
  deriving Repr

def ManagementDuty.source : ManagementDuty → String
  | .appointment => appointmentSource
  | .supervision => oversightSource
  | .assent _ => assentSource

structure ManagementOfficeDuty where
  officialIncident : IncidentKey
  relevantOfficialDuty : String
  duty : ManagementDuty
  management : String
  manager : String
  beneficiary : String
  reviewAtConduct : Tick
  concretelyOwedThisOfficialTaskForThisManagement : Evidence := .unknown
  managerCausedTheConcreteLossThroughThisManagement : Evidence := .unknown
  approvalOfThisLegalTransaction : Option (String × Evidence) := none
  deriving Repr

def ManagementOfficeDuty.applies (review : ManagementOfficeDuty) (official : OfficialClaim) (manager : LiabilityPosition) : Guard :=
  let source := review.duty.source
  if review.officialIncident != official.harm.key || review.relevantOfficialDuty != official.duty.relevantDuty ||
      review.reviewAtConduct != official.harm.conduct.atTime || review.manager != manager.debtor ||
      review.manager != manager.harmCausedBy then
    gap source "Amtspflicht gerade gegenüber der bezeichneten Geschäftsführung und der konkret schädigenden Person"
  else .all [
    .check "Der benannte Geschäftsführer und der Amtsträger sind verschiedene Personen"
      (review.manager != official.harm.key.responsible),
    .check "Die konkrete Geschäftsführung ist für eine vom Geschäftsführer und Amtsträger verschiedene Person bestimmt"
      (!review.management.isEmpty && !review.beneficiary.isEmpty && review.beneficiary != review.manager &&
        review.beneficiary != official.harm.key.responsible),
    match review.duty with
    | .appointment => fact source "Die konkrete Amtspflicht betraf die Bestellung dieses Geschäftsführers"
        review.concretelyOwedThisOfficialTaskForThisManagement
    | .supervision => fact source "Die konkrete Amtspflicht betraf die Aufsicht über diese Geschäftsführung"
        review.concretelyOwedThisOfficialTaskForThisManagement
    | .assent transaction => .all [
        .check "Das betroffene Rechtsgeschäft ist konkret bezeichnet" !transaction.isEmpty,
        match review.approvalOfThisLegalTransaction with
        | some (subject,coverage) =>
          if subject == transaction then fact source "Die Mitwirkung durch Genehmigung betraf gerade dieses Rechtsgeschäft" coverage
          else gap source "Amtliche Mitwirkungspflicht für genau das zu beurteilende Rechtsgeschäft"
        | none => gap source "Amtliche Mitwirkungspflicht für genau das zu beurteilende Rechtsgeschäft",
        fact source "Die konkrete Amtspflicht betraf die Mitwirkung durch die Genehmigung bei dieser Geschäftsführung"
          review.concretelyOwedThisOfficialTaskForThisManagement],
    fact source "Die als Geschäftsführer tätige Person verursachte durch diese Geschäftsführung genau den gemeinsamen Schaden"
      review.managerCausedTheConcreteLossThroughThisManagement]

inductive ExternalOfficialDebtor where
  | personally (allocation : EntrustedPublicOffice)
  | publicCarrier (allocation : EntrustedPublicOffice) (internalRuleCorrespondinglyApplies : Evidence)
  deriving Repr

def ManagementOfficeDuty.managerAlone (review : ManagementOfficeDuty) (scope : JointExposure)
    (official : OfficialClaim) (debtor : ExternalOfficialDebtor) (manager : LiabilityPosition) (asOf : Tick) : Guard :=
  let (officialPosition, correspondence) := match debtor with
    | .personally allocation => (LiabilityPosition.forOfficial allocation official asOf, Guard.top)
    | .publicCarrier allocation applies => (LiabilityPosition.forPublicAuthority allocation official asOf,
        fact review.duty.source "Die besondere innere Last nach § 841 ist der nach Art. 34 GG außen haftenden Körperschaft zugeordnet"
          applies)
  .all [review.applies official manager,scope.jointAndSeveral officialPosition manager asOf,correspondence]

end GermanLegalLean.BGB.TortManagementOffice
