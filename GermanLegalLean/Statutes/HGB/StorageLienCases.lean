import GermanLegalLean.Statutes.HGB.StorageLien
import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.StorageLien
namespace Examples

def storage := StorageInsurance.Examples.storage
def presentClaim : Review := ⟨storage,.depositor,.yes,"Rechnung 2",.yes,storage.assessment.subject,
  .currentStorage,.remuneration,storage.depositor,.yes,.yes,[],.none⟩
def consented : Review := { presentClaim with owner := .consentingThirdParty }
def refused : Review := { presentClaim with owner := .nonconsentingThirdParty }
def uncertainOwner : Review := { presentClaim with owner := .unresolved }
def freight : Review := { presentClaim with contract := .carriage }
def otherAgreements := [{ freight with contract := .otherStorage },{ freight with contract := .seaCarriage },
  { freight with contract := .forwarding }]
def disputed : Review := { freight with undisputed := .no }
def unrelated : Review := { freight with contract := .unrelated }
def otherDebtor : Review := { freight with otherCounterparty := "fremde Person" }
def thirdPartyFreight : Review := { freight with owner := .consentingThirdParty }
def insurance : Asset := .insuranceClaim "Police 7" .yes
def papers : Asset := .accompanyingDocument "Güterliste A" .yes
def unrelatedAsset : Asset := .insuranceClaim "Police 8" .no
def lostPossession : Review := { presentClaim with inKeeperPossession := .no }
def docControl : DocumentaryControl := ⟨.warehouseReceipt,"L-25",.yes⟩
def holdsTitle : Review := { lostPossession with control := [docControl] }
def bareTitle : Review := { lostPossession with control := [{ docControl with mayDisposeOfGoods := .no }] }
def visible : Review := { presentClaim with holder := .endorsedOrderReceipt .yes .yes .no .no }
def known : Review := { visible with holder := .endorsedOrderReceipt .yes .no .yes .no }
def grossIgnorance : Review := { visible with holder := .endorsedOrderReceipt .yes .no .no .yes }
def innocent : Review := { visible with holder := .endorsedOrderReceipt .yes .no .no .no }
def otherClaimKind : Review := { visible with claimKind := .other }

theorem current_contract_requires_owner_consent_if_owned_by_third_party :
    presentClaim.securesCurrentClaim.established ∧ consented.securesCurrentClaim.established ∧
    refused.securesCurrentClaim.established false ∧
    !(uncertainOwner.securesCurrentClaim.established || uncertainOwner.securesCurrentClaim.established false) := by decide

theorem other_contract_needs_eligible_type_same_debtor_and_undisputed_debt :
    freight.securesOtherClaim.established ∧
    otherAgreements.all (·.securesOtherClaim.established) ∧ disputed.securesOtherClaim.established false ∧
    unrelated.securesOtherClaim.established false ∧ otherDebtor.securesOtherClaim.established false ∧
    thirdPartyFreight.securesOtherClaim.established false := by decide

theorem accessory_lien_depends_on_goods_and_underlying_lien :
    (presentClaim.lienReachesAccessory insurance).established ∧
    (presentClaim.lienReachesAccessory papers).established ∧
    (presentClaim.lienReachesAccessory unrelatedAsset).established false ∧
    (lostPossession.lienReachesAccessory insurance).established false := by decide

theorem endorsed_holder_can_be_charged_only_known_or_discernible_remuneration_and_cost :
    visible.endorsedHolderAllowsEnforcement.established ∧ known.endorsedHolderAllowsEnforcement.established ∧
    grossIgnorance.endorsedHolderAllowsEnforcement.established ∧ innocent.endorsedHolderAllowsEnforcement.established false ∧
    otherClaimKind.endorsedHolderAllowsEnforcement.established false := by decide

theorem title_sustains_lien_only_with_continued_control :
    presentClaim.lienPersists.established ∧ holdsTitle.lienPersists.established ∧
    lostPossession.lienPersists.established false ∧ bareTitle.lienPersists.established false := by decide

private def row (id description : String) (r : Review) (asset : Asset := insurance) : BGB.PackageCase :=
  let check := r.storage.assessment
  ⟨"hgb-storage-lien-" ++ id,description,[
    check.finding currentClaimSource [currentClaimSource] "Das Pfandrecht sichert diese Forderung aus dem Lagervertrag"
      r.securesCurrentClaim,
    check.finding otherClaimsSource [otherClaimsSource] "Das Pfandrecht sichert die unbestrittene Forderung aus dem anderen Vertrag"
      r.securesOtherClaim,
    check.finding accessoriesSource [accessoriesSource] "Das Pfandrecht erstreckt sich auf den bezeichneten Begleitgegenstand"
      (r.lienReachesAccessory asset),
    check.finding endorsementSource [endorsementSource] "Das Pfandrecht kann dem legitimierten Erwerber des indossierten Orderlagerscheins entgegengehalten werden"
      r.endorsedHolderAllowsEnforcement,
    check.finding possessionSource [possessionSource] "Das Pfandrecht besteht aufgrund des fortdauernden Besitzes fort"
      r.lienPersists],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "current-contract" "Das eingelagerte Gut gehört dem Einlagerer und sichert eine Forderung aus dem Lagervertrag." presentClaim,
  row "consenting-owner" "Ein dritter Eigentümer hat dieser Lagerung zugestimmt." consented,
  row "nonconsenting-owner" "Der Eigentümer hat dieser Lagerung nicht zugestimmt." refused,
  row "owner-open" "Eigentum und Zustimmung stehen noch nicht fest." uncertainOwner,
  row "undisputed-freight" "Der Einlagerer schuldet unbestrittene Fracht aus einem anderen Vertrag." freight,
  row "disputed-freight" "Die Frachtforderung aus dem anderen Vertrag ist bestritten." disputed,
  row "unrelated-contract" "Die Forderung stammt aus einem anderen, gesetzlich nicht genannten Vertrag." unrelated,
  row "other-customer" "Der weitere Vertrag wurde mit einer anderen Person geschlossen." otherDebtor,
  row "third-party-goods" "Der andere Vertrag begründet eine Frachtforderung. Das Gut gehört einem Dritten." thirdPartyFreight,
  row "accompanying-papers" "Das bezeichnete Papier begleitet das pfandbelastete Gut." presentClaim papers,
  row "foreign-asset" "Die angeführte Versicherung betrifft anderes Gut." presentClaim unrelatedAsset,
  row "control-by-receipt" "Der Lagerhalter kann mit dem Lagerschein weiterhin über das Gut verfügen." holdsTitle,
  row "lost-possession" "Der Lagerhalter kann weder unmittelbar noch mithilfe eines Dokuments über das Gut verfügen." lostPossession,
  row "bare-title" "Das Papier vermittelt dem Lagerhalter keine Verfügungsmacht mehr." bareTitle,
  row "visible-remuneration" "Die Vergütung steht im indossierten Orderlagerschein." visible,
  row "known-at-acquisition" "Die Vergütung steht nicht im Schein, war dem Erwerber aber bei Erwerb bekannt." known,
  row "grossly-negligent-ignorance" "Der legitimierte Erwerber hat bei Erwerb die Vergütung grob fahrlässig übersehen." grossIgnorance,
  row "innocent-endorsee" "Die Vergütung war dem Erwerber weder ersichtlich noch bekannt oder grob fahrlässig unbekannt." innocent,
  row "other-claim-endorsee" "Die Forderung ist weder Vergütung noch Aufwendungsersatz." otherClaimKind
]
end Examples

def package : BGB.Package := ⟨"storage-lien","Pfandrecht des Lagerhalters nach § 475b HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageLien
