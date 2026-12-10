import GermanLegalLean.Statutes.HGB.StorageLiability
import GermanLegalLean.Statutes.HGB.StorageInsuranceCases

namespace GermanLegalLean.HGB.StorageLiability
namespace Examples

def original := StorageInsurance.Examples.agreed
def harm : Incident := ⟨original.storage.goods,.damage,.occurred ⟨date("2026-10-04"),0⟩,.yes,.no⟩
def inCustody : Review := ⟨original.storage,.occurred ⟨date("2026-10-01"),0⟩,
  .occurred ⟨date("2026-10-05"),0⟩,harm,none,.no⟩
def stillStored : Review := { inCustody with delivered := .absent }
def afterDelivery : Review :=
  { inCustody with incident := { harm with occurred := .occurred ⟨date("2026-10-06"),0⟩ } }
def beforeAcceptance : Review :=
  { inCustody with incident := { harm with occurred := .occurred ⟨date("2026-09-30"),0⟩ } }
def unavoidable : Review := { inCustody with incident := { harm with unavoidableWithMerchantCare := .yes } }
def unclearCause : Review := { inCustody with incident := { harm with causedClaimedLoss := .unknown } }
def delayOnly : Review := { inCustody with incident := { harm with kind := .other } }
def authorized : Review := { inCustody with externalStorage := some original, externalCustodyAtIncident := .yes }
def otherDepositor : Review :=
  { authorized with externalStorage := some { original with storage := { original.storage with depositor := "andere Person" } } }
def unauthorized : Review :=
  { authorized with externalStorage := some { original with expressPermissionForPlacement := .no } }
def unavoidableExternal : Review := { authorized with incident := unavoidable.incident }

theorem loss_or_damage_must_arise_in_custody_and_be_avoidable :
    inCustody.liable.established ∧ stillStored.liable.established ∧ afterDelivery.liable.established false ∧
    beforeAcceptance.liable.established false ∧ unavoidable.liable.established false ∧ delayOnly.liable.established false ∧
    !(unclearCause.liable.established || unclearCause.liable.established false) := by decide

theorem authorization_neither_discharges_keeper_nor_removes_standard_of_care :
    authorized.liableDuringAuthorizedThirdPartyStorage.established ∧
    unavoidableExternal.liableDuringAuthorizedThirdPartyStorage.established false ∧
    unauthorized.liable.established ∧ unauthorized.liableDuringAuthorizedThirdPartyStorage.established false ∧
    otherDepositor.liableDuringAuthorizedThirdPartyStorage.established false := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.storage.assessment
  ⟨"hgb-storage-liability-" ++ id,description,[
    check.finding custodySource [custodySource] "Der Lagerhalter haftet für diesen Obhutsschaden" r.liable,
    check.finding thirdPartySource [thirdPartySource] "Der ursprüngliche Lagerhalter haftet bei der gestatteten Drittlagerung"
      r.liableDuringAuthorizedThirdPartyStorage],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "damage-in-custody" "Ein vermeidbarer Schaden entsteht während der Lagerobhut." inCustody,
  row "not-yet-delivered" "Die Beschädigung tritt während der fortdauernden Lagerung auf." stillStored,
  row "after-delivery" "Der Schaden entsteht erst nach Auslieferung." afterDelivery,
  row "before-acceptance" "Der Schaden tritt bereits vor Übernahme zur Lagerung ein." beforeAcceptance,
  row "unavoidable" "Auch die Sorgfalt eines ordentlichen Kaufmanns konnte den Schaden nicht abwenden." unavoidable,
  row "causation-open" "Der Zusammenhang zwischen der Beschädigung und dem beanspruchten Schaden steht nicht fest." unclearCause,
  row "delay-only" "Das Gut ist weder verloren noch beschädigt. Die Leistung ist verspätet." delayOnly,
  row "authorized-outsourcing" "Das Gut wurde mit ausdrücklicher Gestattung bei einem Dritten gelagert und dort vermeidbar beschädigt." authorized,
  row "other-customer" "Die gestattete Drittlagerung betrifft einen anderen Einlagerer." otherDepositor,
  row "unauthorized-outsourcing" "Der Lagerhalter hat ohne ausdrückliche Gestattung ausgelagert." unauthorized,
  row "unavoidable-third-party-loss" "Der Dritte konnte den eingetretenen Schaden auch bei kaufmännischer Sorgfalt nicht abwenden." unavoidableExternal
]
end Examples

def package : BGB.Package := ⟨"storage-liability","Haftung für Verlust und Beschädigung nach § 475 HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageLiability
