import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.AgencyDerogation

open BGB.AvoidanceGrounds (Observation)

abbrev territorySource := "hgb.92c.1.1.contractual-territory-outside-eea"
abbrev departureSource := "hgb.92c.1.1.section-wide-contractual-departure"
abbrev shippingSource := "hgb.92c.2.1.specified-shipping-transactions"

inductive Territory where
  | europeanCommunity | otherEea | outside | unresolved
  deriving Repr

def Territory.outsideProtectedArea : Territory → Guard
  | .europeanCommunity | .otherEea => .bottom
  | .outside => .top
  | .unresolved => .fact "Räumliche Zuordnung des vertraglichen Tätigkeitsgebiets" .unknown [territorySource]

inductive Business where
  | chartering | shipClearance | equippingShip | bookingShipPassages | other | unresolved
  deriving Repr

structure Mandate where
  id : String
  commercialAgent : Evidence
  /-- Vollständige Gebietsliste für die geprüfte, gegebenenfalls abtrennbare Tätigkeit. -/
  territories : List Territory
  entrustedToMediateOrConclude : Evidence
  business : Business
  deriving Repr

structure Clause where
  mandate : String
  targetParagraph : String
  agreesDifferentTerms : Evidence
  agreedAt : Observation
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  mandate : Mandate
  paragraph : String
  clause : Clause
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.assessment.scope territorySource,
  .check "Das Vertragsmandat ist bestimmt" (!r.mandate.id.isEmpty),
  .fact "Die Tätigkeit ist dem Handelsvertreter für diesen Unternehmer übertragen"
    r.mandate.commercialAgent [territorySource,shippingSource]]

def Review.contractualTerritoryOutside (r : Review) : Guard := .all [
  r.scope,
  match r.mandate.territories with
  | [] => .fact "Der Vertrag weist Tätigkeitspflichten örtlich zu" .unknown [territorySource]
  | regions => .all (regions.map Territory.outsideProtectedArea)]

def Review.shippingMandate (r : Review) : Guard := .all [
  r.scope,
  .fact "Die Vermittlung oder der Abschluss der bezeichneten Geschäfte ist übertragen"
    r.mandate.entrustedToMediateOrConclude [shippingSource],
  match r.mandate.business with
  | .chartering | .shipClearance | .equippingShip | .bookingShipPassages => .top
  | .other => .bottom
  | .unresolved => .fact "Gegenstand des übertragenen Schifffahrtsgeschäfts" .unknown [shippingSource]]

/-- Normtexttragende Paragraphen im Abschnitt 010070 der Prüffassung. -/
def operativeParagraphs : List String := [
  "84","85","86","86a","86b","87","87a","87b","87c","87d","88a",
  "89","89a","89b","90","90a","91","91a","92","92a","92b","92c"]

def Review.mayDepart (r : Review) : Guard := .all [
  .any [r.contractualTerritoryOutside,r.shippingMandate],
  .check "Die bezeichnete HGB-Norm gehört zum Siebenten Abschnitt und enthält geltenden Normtext"
    (operativeParagraphs.contains r.paragraph)]

def Review.agreedDeparture (r : Review) : Guard := .all [
  r.mayDepart,
  .check "Die Abrede gilt für dasselbe Mandat und die geprüfte HGB-Vorschrift"
    (r.clause.mandate == r.mandate.id && r.clause.targetParagraph == r.paragraph),
  .fact "Der konkrete Vertragsinhalt weicht von dieser Vorschrift ab" r.clause.agreesDifferentTerms [departureSource],
  r.clause.agreedAt.seen r.assessment.asOf "Die Parteien haben die Abrede getroffen" [departureSource]]

end GermanLegalLean.HGB.AgencyDerogation
