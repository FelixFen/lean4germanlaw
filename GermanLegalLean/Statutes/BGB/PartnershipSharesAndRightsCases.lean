import GermanLegalLean.Statutes.BGB.PartnershipSharesAndRights
import GermanLegalLean.Statutes.BGB.PartnershipFormationAndSeatCases

namespace GermanLegalLean.BGB.PartnershipSharesAndRightsCases

open PartnershipFormationAndSeat PartnershipMemberContributions PartnershipSharesAndRights
open PartnershipFormationAndSeatCases (subject formation time active foundingMembers isOpen)
open Std.Internal (Rat mkRat)

def disposition : Transfer := ⟨subject,"V-711","Almas ganzer A-Anteil","Alma",.otherPerson "Erwerber Emil" .yes,
  time "Konkrete erklärte Übertragung von Almas Anteil" 20,foundingMembers 20,.yes,.yes,.yes⟩
def selfAcquisition := {disposition with buyer := .sameCompany subject,memberSetImmediatelyBeforeDisposition := .unknown}
def priorConsent : PartnerConsent := ⟨subject,disposition.id,disposition.interest,"Béa",time "Konkrete vorausgehende Zustimmung zur Verfügung" 17,.beforeDisposition,.yes,.unknown,.unknown⟩
def subsequentConsent : PartnerConsent := ⟨subject,disposition.id,disposition.interest,"Caro",time "Rechtlich rückwirkende Genehmigung zum genauen Geschäft" 24,.afterDisposition,.yes,.unknown,.yes⟩
def knownConsents : ConsentFile := ⟨subject,disposition.id,[⟨"Béa",.consent priorConsent⟩,⟨"Caro",.consent subsequentConsent⟩]⟩
def duplicatePositive := {knownConsents with entries := ⟨"Béa",.consent priorConsent⟩ :: knownConsents.entries}
def oppositeConsent := {knownConsents with entries := ⟨"Béa",.affirmativelyNoEffectiveConsent .yes⟩ :: knownConsents.entries}
def incompleteConsents := {knownConsents with entries := [⟨"Béa",.consent priorConsent⟩]}
def refusedConsents := {knownConsents with entries := ⟨"Caro",.affirmativelyNoEffectiveConsent .yes⟩ :: incompleteConsents.entries}
def permits (r : ConsentFile) : DispositionPermission := .statutory (.noOperativeDeviation subject (.chapter .section711) 20 .yes) r

def succession : DeathShare := {
  ref := subject
  deceased := "Alma"
  interest := disposition.interest
  death := time "Almas Tod im Gesellschaftsverhältnis" 21
  activeBeforeDeath := foundingMembers 21
  beforeTheActualDeathInThisMembershipSet := .yes
  ownedShareImmediatelyBeforeDeath := .yes
  shareHeldAtDeath := .found (mkRat 3 5)
  clause := ⟨subject,formation.founded,.yes,.yes,.unknown,.unknown,.unknown⟩
  heirs := [⟨"Erbin Eins",.yes,.found (mkRat 1 3)⟩,⟨"Erbe Zwei",.yes,.found (mkRat 2 3)⟩]
  completeEligibleHeirsForClause := .yes}
def noQuota := {succession with shareHeldAtDeath := .unknown,heirs := [⟨"Erbin Eins",.yes,.unknown⟩,⟨"Erbe Zwei",.yes,.unknown⟩]}
def exactAmount (expected actual : Rat) : Guard := .check "Die konkret erhaltene Beteiligungsquote entspricht dem ermittelten Bruchteil"
  (actual == expected)

def right : SeparateRight := ⟨subject,"Alma","R1-gewinn",30,foundingMembers 30,.yes,.found (.profitClaim .yes),.found none⟩
def personalRight : SeparateRight := {right with rightId := "R2-stimme",identifiedKind := .found (.membershipRight "Almas eigene Stimme")}
def managementRight : SeparateRight := {right with rightId := "R3-aufwendungen",identifiedKind := .found (.managementClaim .yes .yes)}
def managementOnlyInLiquidation := {managementRight with identifiedKind := .found (.managementClaim .yes .no)}
def liquidationRight : SeparateRight := {right with rightId := "R4-liquidation",identifiedKind := .found (.liquidationClaim .yes)}
private def verifiedFormer : FormerMembership := ⟨subject,right.rightId,"Alma",time "Alma scheidet wirksam aus" 24,.yes,.unknown⟩
def formerRight : SeparateRight := {right with duringMembership := foundingMembers 23,former := .found (some verifiedFormer)}
def transferProfit : Assignment := ⟨formerRight,"Erwerber Emil",time "Wirksame Abtretung der bestehenden Gewinnforderung" 30,.yes,.yes⟩

set_option maxRecDepth 28000
set_option maxHeartbeats 100000000

theorem consent_can_precede_or_follow_the_disposition_and_exact_duplicate_records_are_not_conflicts :
    (disposition.controllingDisposition active (permits knownConsents)).established ∧
    (disposition.controllingDisposition active (permits duplicatePositive)).established ∧
    isOpen (disposition.controllingDisposition active (permits oppositeConsent)) ∧
    isOpen (disposition.allowedBySection711 active (permits incompleteConsents)) ∧
    (disposition.allowedBySection711 active (permits refusedConsents)).established false ∧
    (selfAcquisition.ownShareAcquisitionExcluded active).established ∧
    (selfAcquisition.allowedBySection711 active (permits knownConsents)).established false := by decide +kernel

theorem personal_succession_divides_the_original_interest_while_quota_uncertainty_does_not_create_joint_estate :
    (succession.successor active "Erbin Eins").established ∧
    (succession.withAllocatedHeirQuota active "Erbin Eins" (exactAmount (mkRat 1 5))).established ∧
    (succession.withAllocatedHeirQuota active "Erbe Zwei" (exactAmount (mkRat 2 5))).established ∧
    (succession.withAllocatedHeirQuota active "Erbe Zwei" (exactAmount (mkRat 1 5))).established false ∧
    isOpen (noQuota.withAllocatedHeirQuota active "Erbe Zwei" (exactAmount (mkRat 2 5))) ∧
    (noQuota.noJointEstateForInterest active "Erbe Zwei").established := by decide +kernel

theorem protected_separate_rights_and_assignable_claims_are_distinguished_even_after_member_exit :
    (personalRight.barred active).established ∧ (personalRight.eligibleException active).established false ∧
    (managementRight.eligibleException active).established ∧ (managementOnlyInLiquidation.barred active).established ∧
    (right.eligibleException active).established ∧ (liquidationRight.eligibleException active).established ∧
    (transferProfit.passesRight active).established ∧
    isOpen ({transferProfit with otherLimitationsUnderAssignmentLawExcluded := .unknown}.passesRight active) := by decide +kernel

private def result (id label : String) (sources : List String) (g : Guard) : Branch String :=
  ⟨id,sources,subject.company,label,g,none⟩
private def demo (id desc : String) (atTime : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨id,desc,findings,some atTime,[],[]⟩

def cases : List PackageCase := [
  demo "711-VERFÜGUNG-UND-ZUSTIMMUNG" "Alma will ihren Anteil übertragen. Eine Gesellschafterin erklärt vorher ihre Zustimmung, ein anderer erteilt rechtlich rückwirkende Genehmigung. Die Gesellschaft selbst tritt nur in der Gegenvariante als Erwerberin auf." 24 [
    result "wirksame-übertragung" "Die tatsächliche Verfügung über den konkret bezeichneten Anteil trägt nach den wirksamen Zustimmungen und den weiteren Fallfeststellungen"
      [consentSource] (disposition.controllingDisposition active (permits knownConsents)),
    result "noch-offen" "Die Verfügung ist auch mit der unvollständigen Zustimmungsakte zulässig"
      [consentSource] (disposition.allowedBySection711 active (permits incompleteConsents)),
    result "keine-genehmigung" "Die Verfügung ist trotz ausdrücklich fehlender wirksamer Zustimmung eines anderen Gesellschafters zulässig"
      [consentSource] (disposition.allowedBySection711 active (permits refusedConsents)),
    result "eigener-anteil" "Der Erwerb dieses eigenen Gesellschaftsanteils durch die Gesellschaft selbst ist gesetzlich ausgeschlossen"
      [ownShareSource] (selfAcquisition.ownShareAcquisitionExcluded active)],
  demo "711-ERBFALL-UND-BRUCHTEILE" "Die wirksame Nachfolgeklausel erfasst den Todesfall. Almas Anteil beträgt drei Fünftel. Die Erben treten mit nachgewiesenen Erbquoten von ein Drittel und zwei Dritteln ein." 22 [
    result "nachfolge" "Die persönlich von der Klausel erfasste Erbin erhält den konkret bezeichneten Gesellschaftsanteil nach Maßgabe ihrer Erbquote"
      [successionSource] (succession.successor active "Erbin Eins"),
    result "anteil-eins" "Die erste Erbin erhält ein Fünftel der Gesellschaft"
      [heirQuotasSource] (succession.withAllocatedHeirQuota active "Erbin Eins" (exactAmount (mkRat 1 5))),
    result "anteil-zwei" "Der zweite Erbe erhält zwei Fünftel der Gesellschaft"
      [heirQuotasSource] (succession.withAllocatedHeirQuota active "Erbe Zwei" (exactAmount (mkRat 2 5))),
    result "einzelzuordnung" "Die bereits rechtlich bestätigte persönliche Gesellschaftsnachfolge unterliegt auch bei noch offener Bezifferung der Quoten für den Anteil nicht den Regeln zur Erbengemeinschaft"
      [noJointEstateSource] (noQuota.noJointEstateForInterest active "Erbe Zwei")],
  demo "711A-EINZELRECHTE-UND-ABTRETUNG" "Die Stimme, ein Anspruch aus Geschäftsbesorgung, die Gewinnforderung und die Liquidationsposition werden als jeweils eigene Rechte abgegrenzt. Die Gewinnforderung ist beim tatsächlichen früheren Ausscheiden erhalten geblieben." 30 [
    result "stimme" "Almas persönliche Stimme als Gesellschafterin bleibt von der isolierten Übertragung ausgenommen"
      [unassignableSource] (personalRight.barred active),
    result "geschäftsbesorgung" "Der konkret außerhalb einer Liquidation erfüllbare Aufwendungsanspruch fällt unter die Ausnahme"
      [managementExceptionSource] (managementRight.eligibleException active),
    result "geschäftsbesorgung-erst-bei-liquidation" "Der ausschließlich in der Liquidation befriedigbare Geschäftsbesorgungsanspruch erfüllt dieselbe Ausnahme"
      [managementExceptionSource] (managementOnlyInLiquidation.eligibleException active),
    result "gewinn" "Der nach Ausscheiden fortbestehende konkrete Gewinnanspruch ist in dieser Fallakte rechtlich wirksam abgetreten"
      [profitExceptionSource] (transferProfit.passesRight active),
    result "liquidation" "Der eigene Anspruch auf das in der Liquidation Zukommende ist von der gesellschaftsrechtlichen Sperre ausgenommen"
      [liquidationExceptionSource] (liquidationRight.eligibleException active)]]

def package : Package := ⟨"partnership-shares-and-rights","Anteilsverfügung, Sondernachfolge und einzelne Rechte nach §§ 711 und 711a BGB",cases⟩

end GermanLegalLean.BGB.PartnershipSharesAndRightsCases
