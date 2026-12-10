import GermanLegalLean.Statutes.HGB.StorageContract

namespace GermanLegalLean.HGB.StorageContract
namespace Examples

def baseWarehouse : RegisteredMerchant.Assessment :=
  ⟨{ CommercialBusiness.Examples.establishedTrade with business := ⟨"Lager Nord","Nora Vogel"⟩ },
    .absent .yes,none⟩
def commercial : Review := ⟨baseWarehouse,.yes,.yes,"Palette A","Kern",some 34000⟩
def privateStorage : Review := { commercial with storagePartOfBusiness := .no }
def noStorageContract : Review := { commercial with validStorageContract := .no }
def noFee : Review := { commercial with agreedRemunerationCents := some 0 }
def feeOpen : Review := { commercial with agreedRemunerationCents := none }
def scopeOpen : Review := { commercial with storagePartOfBusiness := .disputed }
def smallWarehouse : RegisteredMerchant.Assessment :=
  { baseWarehouse with operation := { baseWarehouse.operation with requiresCommercialOrganisation := .no } }
def smallTrade : Review := { commercial with warehouse := smallWarehouse }
def entry : RegisteredMerchant.Entry :=
  ⟨smallWarehouse.operation.business,"Lager Nord","HRA 123",
    .occurred ⟨date("2026-03-01"),0⟩,.absent,.yes⟩
def registeredSmallTrade : Review := { smallTrade with warehouse := { smallWarehouse with register := .recorded entry } }
def registrationOpen : Review := { smallTrade with warehouse := { smallWarehouse with register := .unknown } }

theorem contract_creates_mutual_duties_within_business_scope :
    commercial.mustStore.established ∧ commercial.mustPayAgreedRemuneration.established ∧
    privateStorage.applies.established false ∧ noStorageContract.mustStore.established false ∧
    noFee.mustPayAgreedRemuneration.established false ∧
    !(feeOpen.mustPayAgreedRemuneration.established || feeOpen.mustPayAgreedRemuneration.established false) := by decide

theorem small_trade_extension_requires_no_active_registration :
    smallTrade.specialSmallTradeExtension.established ∧
    registeredSmallTrade.specialSmallTradeExtension.established false ∧
    commercial.specialSmallTradeExtension.established false ∧
    !(registrationOpen.specialSmallTradeExtension.established || registrationOpen.specialSmallTradeExtension.established false) := by decide

theorem exceptions_are_specific_to_the_special_extension :
    (smallTrade.extendsProvision "347").established ∧ (smallTrade.extendsProvision "354a").established ∧
    (smallTrade.extendsProvision "348").established false ∧
    (smallTrade.excludedFromExtension "349").established ∧
    (smallTrade.excludedFromExtension "350").established ∧
    (smallTrade.excludedFromExtension "347").established false ∧
    (registeredSmallTrade.excludedFromExtension "350").established false := by decide

private def row (id details : String) (r : Review) (provision : String := "347") : BGB.PackageCase :=
  let check := r.assessment
  ⟨"hgb-storage-contract-" ++ id,details,[
    check.finding storageSource [storageSource] "Der Lagerhalter ist zur Lagerung und Aufbewahrung verpflichtet" r.mustStore,
    check.finding paySource [paySource] "Der Einlagerer schuldet die vereinbarte Vergütung" r.mustPayAgreedRemuneration,
    check.finding applicationSource [applicationSource] "Die Lagerung gehört zum Gewerbebetrieb des Lagerhalters" r.applies,
    check.finding supplementarySource [supplementarySource] "Die geprüfte Norm gilt auf dem Weg der besonderen Ergänzungsregel"
      (r.extendsProvision provision),
    check.finding exceptionsSource [exceptionsSource] "Die geprüfte Norm ist von der besonderen Ergänzungsregel ausgenommen"
      (r.excludedFromExtension provision)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "commercial" "Ein wirksamer Lagervertrag im Gewerbebetrieb legt die Vergütung fest." commercial,
  row "private-storage" "Die Verwahrung liegt außerhalb des Gewerbebetriebs." privateStorage,
  row "no-contract" "Der Lagerhalter erbringt Lagerleistungen gewerblich, aber mit diesem Einlagerer besteht kein Vertrag." noStorageContract,
  row "free-storage" "Die Parteien haben keine Zahlung vereinbart." noFee,
  row "fee-open" "Die Vergütungsvereinbarung ist noch ungeklärt." feeOpen,
  row "trade-scope-open" "Die Zuordnung der Lagerung zum Gewerbebetrieb ist streitig." scopeOpen,
  row "small-trade" "Das nicht eingetragene Kleingewerbe prüft § 347 HGB als ergänzende Vorschrift." smallTrade,
  row "registered-small-trade" "Die Firma des Kleingewerbes ist nach § 2 HGB eingetragen." registeredSmallTrade,
  row "registration-open" "Ob die Firma des Kleingewerbes eingetragen ist, steht noch nicht fest." registrationOpen,
  row "provision-348-excluded" "Das nicht eingetragene Kleingewerbe prüft § 348 HGB auf dem besonderen Ergänzungsweg." smallTrade "348",
  row "provision-349-excluded" "Der Lagerhalter beruft sich auf § 349 HGB in einem nicht eingetragenen Kleingewerbe." smallTrade "349",
  row "provision-350-excluded" "Der Lagerhalter beruft sich auf § 350 HGB in einem nicht eingetragenen Kleingewerbe." smallTrade "350",
  row "different-chapter" "Die geprüfte Vorschrift gehört nicht zum Ersten Abschnitt." smallTrade "373"
]

end Examples

def package : BGB.Package := ⟨"storage-contract","Lagervertrag und ergänzende Handelsgeschäftsregeln nach § 467 HGB",Examples.cases⟩

end GermanLegalLean.HGB.StorageContract
