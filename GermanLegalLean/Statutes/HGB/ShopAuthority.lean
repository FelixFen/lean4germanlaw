import GermanLegalLean.Statutes.HGB.CommercialAuthority

namespace GermanLegalLean.HGB.ShopAuthority

abbrev saleSource := "hgb.56.1.ordinary-sales-of-shop-or-warehouse"
abbrev receiptSource := "hgb.56.1.ordinary-receipts-of-shop-or-warehouse"

inductive Premises where
  | shop (openToCustomers : Evidence)
  | warehouse (openToCustomers : Evidence)
  | other | unresolved
  deriving Repr

def Premises.qualifies (p : Premises) (source : String) : Guard :=
  match p with
  | .shop openToCustomers | .warehouse openToCustomers =>
    .fact "Die Verkaufsstätte oder das Warenlager ist für Kunden geöffnet" openToCustomers [source]
  | .other => .bottom
  | .unresolved => .fact "Einordnung als Laden oder offenes Warenlager ist ungeklärt" .unknown [source]

inductive Act where
  | sale | receivePayment | receiveGoods | receiveBusinessDeclaration | purchase | other | unresolved
  deriving Repr

def Act.isSale : Act → Guard
  | .sale => .top
  | .unresolved => .fact "Einordnung als Verkauf ist ungeklärt" .unknown [saleSource]
  | _ => .bottom

def Act.isReceipt : Act → Guard
  | .receivePayment | .receiveGoods | .receiveBusinessDeclaration => .top
  | .unresolved => .fact "Einordnung als Empfangnahme ist ungeklärt" .unknown [receiptSource]
  | _ => .bottom

structure Review where
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  premises : Premises
  actingFor : String
  employee : String
  thirdParty : String
  placedByOwner : Evidence
  servesCustomersAtPremises : Evidence
  act : Act
  actCustomaryHere : Evidence
  actualRestrictions : List CommercialAuthority.Restriction
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.operation.identityScope source,
  r.merchantBasis.establishes r.operation source,
  r.premises.qualifies source,
  .check "Das Geschäft betrifft den bezeichneten Ladeninhaber, die im Laden tätige Person und einen Dritten"
    (r.actingFor == r.operation.business.operator && !r.employee.isEmpty && r.employee != r.actingFor &&
      !r.thirdParty.isEmpty && r.thirdParty != r.actingFor && r.thirdParty != r.employee),
  .fact "Die Person wird mit Wissen und Willen des Inhabers in der Verkaufsstätte eingesetzt" r.placedByOwner [source],
  .fact "Die Person übt dort nach außen einschlägige Verkaufstätigkeiten oder Empfangnahmen aus"
    r.servesCustomersAtPremises [source],
  .fact "Der Vorgang ist in einer solchen Verkaufsstätte gewöhnlich" r.actCustomaryHere [source]]

def Review.relianceAllowed (r : Review) : Guard :=
  .deny (.any (r.actualRestrictions.map CommercialAuthority.Restriction.opposable))

def Review.apparentSaleAuthority (r : Review) : Guard :=
  .all [r.scope saleSource, r.act.isSale, r.relianceAllowed]

def Review.apparentReceiptAuthority (r : Review) : Guard :=
  .all [r.scope receiptSource, r.act.isReceipt, r.relianceAllowed]

end GermanLegalLean.HGB.ShopAuthority
