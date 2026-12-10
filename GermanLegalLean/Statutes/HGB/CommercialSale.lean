import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialSale

structure Party where
  merchant : Evidence
  pertainsToBusiness : Evidence
  presumptionApplies : Evidence
  deriving Repr

def Party.commercialTransaction (p : Party) (source : String) : Guard :=
  let context := match p.pertainsToBusiness with
  | .unknown => .fact "Bei einem Rechtsgeschäft des Kaufmanns greift die Vermutung des § 344 Abs. 1 HGB im konkreten Fall"
      (if p.presumptionApplies == .yes then .yes else .unknown) [source]
  | proven => .fact "Das Geschäft gehört zum Betrieb des Handelsgewerbes dieser Partei" proven [source]
  .all [.fact "Die Partei ist bei Abschluss des Geschäfts Kaufmann" p.merchant [source], context]

inductive Subject where
  | goods | securities | movablesToBeMade | other | unresolved
  deriving BEq, Repr

def Subject.covered (s : Subject) (source : String) : Guard :=
  match s with
  | .goods | .securities | .movablesToBeMade => .top
  | .other => .bottom
  | .unresolved => .fact "Der Kaufgegenstand oder Herstellungsvertrag fällt in den Anwendungsbereich des Abschnitts"
    .unknown [source]

structure Review where
  assessment : CompanyRegister.Assessment
  id : String
  seller : String
  buyer : String
  sellerBusiness : Party
  buyerBusiness : Party
  subject : Subject
  contractInForce : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.assessment.scope source,
  .check "Kaufvertrag und die beiden verschiedenen Parteien sind bezeichnet"
    (!r.id.isEmpty && !r.seller.isEmpty && !r.buyer.isEmpty && r.seller != r.buyer),
  .fact "Der bezeichnete Vertrag besteht für das geprüfte Geschäft" r.contractInForce [source]]

def Review.hasCommercialParty (r : Review) (source : String) : Guard :=
  .any [r.sellerBusiness.commercialTransaction source, r.buyerBusiness.commercialTransaction source]

def Review.handelskauf (r : Review) (source : String) : Guard :=
  .all [r.scope source, r.subject.covered source, r.hasCommercialParty source]

def Review.bilateral (r : Review) (source : String) : Guard := .all [
  r.scope source, r.subject.covered source,
  r.sellerBusiness.commercialTransaction source, r.buyerBusiness.commercialTransaction source]

def baseline : Review :=
  ⟨⟨"Handelskauf A", CommercialBusiness.Examples.evaluation, .yes⟩,
    "Kauf A", "Verkäuferin A", "Käufer B", ⟨.yes,.yes,.no⟩, ⟨.yes,.yes,.no⟩, .goods, .yes⟩

end GermanLegalLean.HGB.CommercialSale
