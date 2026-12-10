import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.BrokerStatus

abbrev statusSource := "hgb.93.1.1.commercial-brokerage-without-standing-mandate"
abbrev exclusionSource := "hgb.93.2.1.transactions-outside-commercial-brokerage"
abbrev smallBusinessSource := "hgb.93.3.1.brokerage-without-commercial-organisation"

inductive ContractObject where
  | goods | securities | insurance | buildingSocietySavings | goodsCarriage | shipHire
  | otherCommercial (qualifies : Evidence)
  | immovable | noncommercial
  deriving Repr

def ContractObject.covered : ContractObject → Guard
  | .goods | .securities | .insurance | .buildingSocietySavings | .goodsCarriage | .shipHire => .top
  | .otherCommercial qualifies =>
    .fact "Der sonstige Vertragsgegenstand gehört dem Handelsverkehr an" qualifies [statusSource,exclusionSource]
  | .immovable | .noncommercial => .bottom

structure Review where
  assessment : CompanyRegister.Assessment
  client : String
  object : ContractObject
  conductsBusiness : Evidence
  undertookIntermediation : Evidence
  standingContractWithClient : Evidence
  commercialOrganisationRequired : Evidence
  goodsInRetailTrade : Evidence := .unknown
  deriving Repr

def Review.hasBrokerStatus (r : Review) : Guard := .all [
  r.assessment.scope statusSource,
  .check "Die Vermittlung wird für eine andere Person übernommen"
    (!r.client.isEmpty && r.client != r.assessment.subject),
  .fact "Die Vermittlung wird gewerbsmäßig betrieben" r.conductsBusiness [statusSource],
  .fact "Die Person übernimmt die Vermittlung eines Vertragsabschlusses"
    r.undertookIntermediation [statusSource],
  .deny (.fact "Ein Vertragsverhältnis betraut den Vermittler ständig mit der Vermittlung für diesen Auftraggeber"
    r.standingContractWithClient [statusSource]),
  r.object.covered]

def Review.excludedByObject (r : Review) : Guard := .all [
  r.assessment.scope exclusionSource,
  .fact "Das konkrete Geschäft ist Gegenstand der übernommenen Vermittlung" r.undertookIntermediation [exclusionSource],
  .deny r.object.covered]

def Review.appliesWithoutCommercialOrganisation (r : Review) : Guard := .all [
  r.hasBrokerStatus,
  .deny (.fact "Das Unternehmen erfordert nach Art oder Umfang einen kaufmännisch eingerichteten Geschäftsbetrieb"
    r.commercialOrganisationRequired [smallBusinessSource])]

/-- Sachverhaltsmerkmale für die Ausnahmen des § 104. Die Einordnung als
    Handelsmakler hängt nicht von diesen formbezogenen Ausnahmen ab. -/
def Review.retailGoods (r : Review) : Guard :=
  match r.object with
  | .goods => .fact "Das Warengeschäft wird im Kleinverkehr vermittelt" r.goodsInRetailTrade [statusSource]
  | _ => .bottom

def Review.insuranceOrSavings (r : Review) : Guard :=
  match r.object with
  | .insurance | .buildingSocietySavings => .top
  | _ => .bottom

end GermanLegalLean.HGB.BrokerStatus
