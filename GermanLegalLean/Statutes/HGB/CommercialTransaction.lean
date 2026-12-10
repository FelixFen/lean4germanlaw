import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.CommercialTransaction

open BGB.AvoidanceGrounds (Moment Observation)

abbrev definitionSource := "hgb.343.1.1.business-deal-of-a-merchant"

inductive DealKind where
  | legalTransaction | comparableCommercialAct | otherAct | unresolved
  deriving BEq, Repr

structure Party where
  id : String
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  relatesToOperation : Evidence
  deriving Repr

def Party.merchantAt (p : Party) (atTime : Moment) (source : String) : Guard :=
  let assessment := { p.operation with atTime := atTime }
  .all [
    .check "Die Partei ist der bezeichnete Unternehmensträger"
      (!p.id.isEmpty && p.id == assessment.business.operator),
    assessment.identityScope source,
    p.merchantBasis.establishes assessment source]

structure Deal where
  id : String
  kind : DealKind
  made : Observation
  assessment : CompanyRegister.Assessment
  deriving Repr

def Deal.occurred (d : Deal) (source : String) : Guard := .all [
  d.assessment.scope source,
  .check "Der zu beurteilende Vorgang ist bezeichnet" (!d.id.isEmpty),
  d.made.seen d.assessment.asOf "Der Vorgang liegt im Prüfzeitraum" [source]]

def Deal.isBusinessType (d : Deal) : Guard :=
  match d.kind with
  | .legalTransaction | .comparableCommercialAct => .top
  | .otherAct => .bottom
  | .unresolved => .fact "Der Vorgang ist ein Geschäft im Sinne des § 343 HGB" .unknown [definitionSource]

def Deal.partyIsMerchant (d : Deal) (p : Party) (source : String) : Guard := .all [
  d.occurred source,
  match d.made.when? with
  | some time => p.merchantAt time source
  | none => .fact "Kaufmannseigenschaft im Geschäftszeitpunkt ist ungeklärt" .unknown [source]]

def Deal.isCommercialFor (d : Deal) (p : Party) : Guard := .all [
  d.partyIsMerchant p definitionSource,
  d.isBusinessType,
  .fact "Das konkrete Geschäft gehört zum Betrieb des Handelsgewerbes dieser Partei"
    p.relatesToOperation [definitionSource]]

end GermanLegalLean.HGB.CommercialTransaction
