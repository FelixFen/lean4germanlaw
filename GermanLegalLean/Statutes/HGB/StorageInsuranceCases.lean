import GermanLegalLean.Statutes.HGB.StorageInsurance

namespace GermanLegalLean.HGB.StorageInsurance
namespace Examples

def storage : Storage := ⟨⟨"Elbe-Lager",⟨date("2026-12-10"),0⟩,.yes⟩,"Mira Kern","Karton A",.yes⟩
def heard : Instruction := ⟨storage.depositor,storage.goods,.occurred ⟨date("2026-10-01"),0⟩⟩
def agreed : Review := ⟨storage,heard,.yes,.yes,.yes,"West-Lager",heard,.yes,⟨date("2026-10-02"),0⟩⟩
def noRequest : Review := { agreed with request := { heard with received := .absent } }
def wrongGoods : Review := { agreed with request := { heard with goods := "anderes Gut" } }
def failedInsurance : Review := { agreed with insuredOnRequest := .no }
def companyDepositor : Review := { agreed with consumer := .no }
def missingInformation : Review := { agreed with informedOfInsurance := .no }
def implied : Review := { agreed with expressPermissionForPlacement := .no }
def consentUnclear : Review := { agreed with expressPermissionForPlacement := .unknown }
def permissionAfterPlacement : Review :=
  { agreed with permission := { heard with received := .occurred ⟨date("2026-10-03"),0⟩ } }

theorem demand_triggers_insurance_for_right_goods :
    agreed.insuranceDuty.established ∧ agreed.insuranceFulfilled.established ∧
    noRequest.insuranceDuty.established false ∧ wrongGoods.insuranceDuty.established false ∧
    failedInsurance.insuranceFulfilled.established false := by decide

theorem consumer_information_is_independent_of_request :
    noRequest.informationDuty.established ∧ noRequest.informationFulfilled.established ∧
    missingInformation.informationFulfilled.established false ∧ companyDepositor.informationDuty.established false := by decide

theorem third_party_requires_prior_express_consent :
    agreed.mayPlaceWithThirdParty.established ∧ implied.mayPlaceWithThirdParty.established false ∧
    permissionAfterPlacement.mayPlaceWithThirdParty.established false ∧
    !(consentUnclear.mayPlaceWithThirdParty.established || consentUnclear.mayPlaceWithThirdParty.established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.storage.assessment
  ⟨"hgb-storage-insurance-" ++ id,description,[
    check.finding insuranceSource [insuranceSource] "Der Lagerhalter muss das konkret bezeichnete Gut versichern" r.insuranceDuty,
    check.finding "fulfilled-insurance" [insuranceSource] "Die Versicherungspflicht ist erfüllt" r.insuranceFulfilled,
    check.finding consumerSource [consumerSource] "Der Lagerhalter schuldet einen Hinweis an den Verbraucher" r.informationDuty,
    check.finding "fulfilled-information" [consumerSource] "Der Verbraucher wurde auf eine Versicherung hingewiesen" r.informationFulfilled,
    check.finding outsourcingSource [outsourcingSource] "Der Dritte darf mit der Lagerung betraut werden" r.mayPlaceWithThirdParty],
    check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "agreed" "Verbraucherin verlangt Versicherung und erlaubt die bezeichnete Drittlagerung ausdrücklich vorab." agreed,
  row "no-demand" "Eine Versicherung wurde nicht verlangt. Die Verbraucherin wurde unterrichtet." noRequest,
  row "wrong-goods" "Das Versicherungsverlangen betrifft einen anderen Karton." wrongGoods,
  row "insurance-unperformed" "Trotz zugegangenen Verlangens besteht keine Versicherung." failedInsurance,
  row "commercial-depositor" "Der Einlagerer handelt im Betrieb seines Unternehmens." companyDepositor,
  row "notice-missing" "Der Lagerhalter unterlässt den Hinweis gegenüber der Verbraucherin." missingInformation,
  row "only-implied" "Die Erlaubnis zur Unterbringung bei einem Dritten ist allenfalls konkludent." implied,
  row "permission-open" "Die ausdrückliche Gestattung steht noch nicht fest." consentUnclear,
  row "later-permission" "Die Erklärung zur Unterbringung geht erst nach der bereits begonnenen Drittlagerung zu." permissionAfterPlacement
]

end Examples

def package : BGB.Package := ⟨"storage-insurance","Versicherung und Drittlagerung nach § 472 HGB",Examples.cases⟩
end GermanLegalLean.HGB.StorageInsurance
