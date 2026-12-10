import GermanLegalLean.Statutes.HGB.StoragePooling
import GermanLegalLean.Statutes.HGB.StorageContractCases

namespace GermanLegalLean.HGB.StoragePooling
namespace Examples

def first : Lot :=
  ⟨"Los A","Eigentümer A","Kern","Weizen","Klasse I",80,.yes,.yes,.occurred ⟨date("2026-03-01"),0⟩⟩
def second : Lot :=
  ⟨"Los B","Eigentümer B","Yildiz","Weizen","Klasse I",120,.yes,.yes,.occurred ⟨date("2026-03-02"),0⟩⟩
def storage : StorageContract.Review := { StorageContract.Examples.commercial with good := "Weizen in Silo A" }
def regular : Pool := ⟨storage,[first,second],.yes⟩
def differentGrade : Pool := { regular with lots := [first,{ second with grade := "Klasse II" }] }
def differentKind : Pool := { regular with lots := [first,{ second with goodsKind := "Roggen" }] }
def notFungible : Pool := { regular with lots := [first,{ second with fungible := .no }] }
def tacit : Pool := { regular with lots := [first,{ second with expressConsent := .no }] }
def disputedConsent : Pool := { regular with lots := [first,{ second with expressConsent := .disputed }] }
def future : Pool := { regular with lots := [first,{ second with deposit := .occurred ⟨date("2027-01-02"),0⟩ }] }
def third : Lot :=
  { first with
    id := "Los C"
    owner := "Eigentümer C"
    depositor := "Reuter"
    units := 100
    deposit := .occurred ⟨date("2027-01-02"),0⟩ }
def futureExtension : Pool := { regular with lots := regular.lots ++ [third] }
def depositUncertain : Pool := { regular with lots := [first,{ second with deposit := .unknown }] }
def commonOwner : Pool := { regular with lots := [first,{ second with owner := first.owner }] }

def handover : Delivery := ⟨regular,first.depositor,80,some 80⟩
def excessive : Delivery := { handover with requestedUnits := 81 }
def wrongRecipient : Delivery := { handover with recipient := first.owner }
def shareUnknown : Delivery := { handover with entitledUnits := none }

theorem homogeneous_and_fungible_lots_require_every_express_consent :
    regular.mayMix.established ∧ differentGrade.mayMix.established false ∧
    differentKind.mayMix.established false ∧ notFungible.mayMix.established false ∧
    tacit.mayMix.established false ∧
    !(disputedConsent.mayMix.established || disputedConsent.mayMix.established false) := by decide

theorem ownership_starts_at_deposit_and_uses_ownership_not_depositor_identity :
    (regular.coowner first.owner).established ∧ regular.ownerShare first.owner = some (80,200) ∧
    regular.ownerShare first.depositor = none ∧ commonOwner.ownerShare first.owner = some (200,200) ∧
    future.mayMix.established ∧ (future.coowner second.owner).established false ∧
    futureExtension.ownerShare first.owner = some (80,200) ∧ (futureExtension.coowner "Eigentümer C").established false ∧
    !((depositUncertain.coowner first.owner).established || (depositUncertain.coowner first.owner).established false) := by decide

theorem delivery_permission_is_limited_to_due_share_of_depositor :
    handover.mayDeliverWithoutAdditionalConsent.established ∧
    excessive.mayDeliverWithoutAdditionalConsent.established false ∧
    wrongRecipient.mayDeliverWithoutAdditionalConsent.established false ∧
    !(shareUnknown.mayDeliverWithoutAdditionalConsent.established ||
      shareUnknown.mayDeliverWithoutAdditionalConsent.established false) := by decide

private def row (id details : String) (p : Pool) (owner : String := first.owner)
    (recipient : String := first.depositor) (requested : Nat := 80) (due : Option Nat := some 80) : BGB.PackageCase :=
  let check := p.contract.assessment
  let delivery : Delivery := ⟨p,recipient,requested,due⟩
  ⟨"hgb-storage-pooling-" ++ id,details,[
    check.finding mixSource [mixSource] "Die bezeichneten Lose dürfen vermischt werden" p.mayMix,
    check.finding ownershipSource [ownershipSource] "Der bezeichnete Eigentümer hat seit der Einlagerung einen Bruchteil am Sammelbestand" (p.coowner owner),
    check.finding deliverySource [deliverySource] "Die geprüfte Menge darf ohne weitere Genehmigung ausgeliefert werden"
      delivery.mayDeliverWithoutAdditionalConsent],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "permitted" "Zwei gleichartige Weizenlose gleicher Güte wurden mit ausdrücklicher Zustimmung eingelagert." regular,
  row "different-grade" "Die Qualität des zweiten Loses weicht ab." differentGrade,
  row "different-kind" "Die Lagerware des zweiten Loses ist Roggen." differentKind,
  row "not-fungible" "Das zweite Los besteht aus nicht vertretbarem Gut." notFungible,
  row "tacit" "Ein Einlagerer stimmt der Vermischung lediglich durch Schweigen zu." tacit,
  row "consent-disputed" "Die ausdrückliche Zustimmung eines Einlagerers ist streitig." disputedConsent,
  row "future-deposit" "Die Vermischung ist vereinbart, das zweite Los kommt erst nach dem Stichtag ins Lager." future second.owner,
  row "existing-pool-with-future-lot" "Zwei Lose sind bereits eingelagert. Ein weiteres Los kommt erst nach dem Stichtag ins Lager." futureExtension,
  row "deposit-uncertain" "Ob das zweite Los bereits eingelagert wurde, bleibt offen." depositUncertain,
  row "depositor-not-owner" "Der Einlagerer des Loses ist nicht dessen Eigentümer. Sein gebührender Lieferanteil steht fest."
    regular first.depositor,
  row "same-owner-two-lots" "Beide Lose sind demselben Eigentümer zuzurechnen." commonOwner,
  row "excessive-release" "Der Einlagerer verlangt eine Einheit mehr als die ihm gebührende Menge." regular (requested := 81),
  row "owner-not-depositor" "Der Eigentümer des ersten Loses verlangt die Auslieferung, ist aber kein Einlagerer." regular
    (recipient := first.owner),
  row "entitlement-open" "Die dem Empfänger gebührende Menge ist noch ungeklärt." regular (due := none)
]

end Examples

def package : BGB.Package := ⟨"storage-pooling","Vermischung, Bruchteilseigentum und Auslieferung nach § 469 HGB",Examples.cases⟩

end GermanLegalLean.HGB.StoragePooling
