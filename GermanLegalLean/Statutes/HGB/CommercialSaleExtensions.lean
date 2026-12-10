import GermanLegalLean.Statutes.HGB.CommercialSale

namespace GermanLegalLean.HGB.CommercialSaleExtensions

abbrev securitiesSource := "hgb.381.1.1.rules-extend-to-securities-purchases"
abbrev manufactureSource := "hgb.381.2.1.rules-extend-to-supply-of-movable-goods-to-be-made"

inductive SecurityForm where
  | certificated
  | electronic (legallyIssued : Evidence)
  | otherQualifiedForm
  | unresolved
  deriving Repr

def SecurityForm.eligible : SecurityForm → Guard
  | .certificated | .otherQualifiedForm => .top
  | .electronic issued => .fact "Das elektronische Wertpapier ist nach § 2 eWpG wirksam begeben"
      issued [securitiesSource]
  | .unresolved => .fact "Die rechtlich wirksame Wertpapierform ist ungeklärt" .unknown [securitiesSource]

inductive TargetProvision where
  | section373 | section374 | section375 | section376 | section377 | section379 | section380
  deriving Repr

def TargetProvision.partyRequirement (p : TargetProvision) (r : CommercialSale.Review) (source : String) : Guard :=
  match p with
  | .section377 | .section379 => .all [
    r.sellerBusiness.commercialTransaction source, r.buyerBusiness.commercialTransaction source]
  | _ => r.hasCommercialParty source

structure Review where
  trade : CommercialSale.Review
  securitiesPurchase : Evidence
  securityForm : SecurityForm
  deliveryOfGoodsIsContractualObject : Evidence
  movableWhenDelivered : Evidence
  manufactureOrProductionOwed : Evidence
  deriving Repr

private def subjectOpen (source : String) : Guard :=
  .fact "Die Einordnung des Vertragsgegenstands ist ungeklärt" .unknown [source]

def Review.securitiesObject (r : Review) : Guard :=
  match r.trade.subject with
  | .securities => .all [
    .fact "Der wirksame Vertrag hat den Kauf der bezeichneten Wertpapiere zum Gegenstand"
      r.securitiesPurchase [securitiesSource],
    r.securityForm.eligible]
  | .unresolved => subjectOpen securitiesSource
  | _ => .bottom

def Review.manufactureObject (r : Review) : Guard :=
  match r.trade.subject with
  | .movablesToBeMade => .all [
    .fact "Die Lieferung der herzustellenden oder zu erzeugenden Sachen ist Vertragsgegenstand"
      r.deliveryOfGoodsIsContractualObject [manufactureSource],
    .fact "Die Sachen sind im Zeitpunkt der geschuldeten Lieferung beweglich" r.movableWhenDelivered [manufactureSource],
    .fact "Nach dem Vertrag ist die Sache noch herzustellen oder zu erzeugen"
      r.manufactureOrProductionOwed [manufactureSource]]
  | .unresolved => subjectOpen manufactureSource
  | _ => .bottom

def Review.securitiesExtension (r : Review) : Guard := .all [
  r.trade.scope securitiesSource,
  r.trade.hasCommercialParty securitiesSource,
  r.securitiesObject]

def Review.manufactureExtension (r : Review) : Guard := .all [
  r.trade.scope manufactureSource,
  r.trade.hasCommercialParty manufactureSource,
  r.manufactureObject]

/-- § 381 extends the subject matter. The selected provision retains its own requirements. -/
def Review.coveredFor (r : Review) (target : TargetProvision) : Guard :=
  match r.trade.subject with
  | .goods => .all [r.trade.scope securitiesSource, target.partyRequirement r.trade securitiesSource]
  | .securities => .all [r.securitiesExtension, target.partyRequirement r.trade securitiesSource]
  | .movablesToBeMade => .all [r.manufactureExtension, target.partyRequirement r.trade manufactureSource]
  | .other => .bottom
  | .unresolved => .all [
    r.trade.scope securitiesSource, target.partyRequirement r.trade securitiesSource, subjectOpen securitiesSource]


end GermanLegalLean.HGB.CommercialSaleExtensions
