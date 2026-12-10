import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.SilentPartnership

open BGB.AvoidanceGrounds (Observation)

abbrev contributionSource := "hgb.230.1.1.contribution-becomes-proprietors-assets"
abbrev externalSource := "hgb.230.2.1.proprietor-alone-entitled-and-obliged"

structure Participation where
  operation : CommercialBusiness.Assessment
  merchantBasis : CommercialFirm.MerchantBasis
  partner : String
  agreement : Evidence
  contributionPromised : Evidence
  deriving Repr

def Participation.assessment (p : Participation) : CompanyRegister.Assessment :=
  ⟨p.operation.business.operator ++ " · " ++ p.partner,p.operation.atTime,p.operation.pinnedVersionApplies⟩

def Participation.inScope (p : Participation) (source : String) : Guard := .all [
  p.operation.identityScope source,
  p.merchantBasis.establishes p.operation source,
  .fact "Der Inhaber betreibt das bezeichnete Handelsgeschäft"
    p.operation.operatesTrade [source],
  .check "Geschäftsinhaber und stiller Gesellschafter sind bestimmt und voneinander verschieden"
    (!p.partner.isEmpty && p.partner != p.operation.business.operator),
  .fact "Eine wirksame Vereinbarung über die stille Beteiligung an diesem Geschäft liegt vor"
    p.agreement [source],
  .fact "Eine Vermögenseinlage des stillen Gesellschafters in dieses Geschäft ist vereinbart"
    p.contributionPromised [source]]

inductive Destination where
  | proprietor (party : String)
  | pooledPartnershipAssets | partnerRetainsAsset | unrelatedThirdParty | unresolved
  deriving Repr

structure Performance where
  businessId : String
  contributor : String
  assetId : String
  destination : Destination
  performed : Observation
  satisfiesPromisedContribution : Evidence
  vestedInSpecifiedDestination : Evidence
  deriving Repr

def Participation.mustContributeToProprietor (p : Participation) : Guard :=
  p.inScope contributionSource

def Performance.transfersToProprietor (x : Performance) (p : Participation) : Guard := .all [
  p.mustContributeToProprietor,
  .check "Die Leistung ist der geschuldeten Einlage für genau dieses Handelsgeschäft zugeordnet"
    (!x.assetId.isEmpty && x.businessId == p.operation.business.id && x.contributor == p.partner),
  x.performed.seen p.operation.atTime "Die Einlageleistung wurde bis zum Prüfzeitpunkt vorgenommen"
    [contributionSource],
  .fact "Die Leistung entspricht der konkret geschuldeten Vermögenseinlage"
    x.satisfiesPromisedContribution [contributionSource],
  match x.destination with
  | .proprietor party => .check "Der bezeichnete Empfänger ist der Geschäftsinhaber"
      (party == p.operation.business.operator)
  | .unresolved => .fact "In welches Vermögen die Einlage geleistet wurde, steht nicht fest"
      .unknown [contributionSource]
  | _ => .bottom,
  .fact "Die Einlage ist rechtswirksam in das bezeichnete Vermögen gelangt"
    x.vestedInSpecifiedDestination [contributionSource]]

inductive ActingForProprietor where
  | personally | representative (authorised : Evidence) | forOwnAccount | unresolved
  deriving Repr

structure Transaction where
  businessId : String
  proprietor : String
  counterparty : String
  concluded : Observation
  partOfBusiness : Evidence
  action : ActingForProprietor
  deriving Repr

def Transaction.proprietorAloneThroughBusiness (t : Transaction) (p : Participation) : Guard := .all [
  p.inScope externalSource,
  .check "Das Geschäft betrifft diesen Inhaber, den bezeichneten Betrieb und einen Vertragspartner"
    (t.businessId == p.operation.business.id && t.proprietor == p.operation.business.operator &&
      !t.counterparty.isEmpty && t.counterparty != t.proprietor),
  t.concluded.seen p.operation.atTime "Das Geschäft wurde im Prüfzeitraum abgeschlossen" [externalSource],
  .fact "Das Geschäft ist dem Betrieb des Handelsgewerbes zuzuordnen" t.partOfBusiness [externalSource],
  match t.action with
  | .personally => .top
  | .representative authorised => .fact "Der Handelnde hat wirksam im Namen des Inhabers abgeschlossen"
      authorised [externalSource]
  | .forOwnAccount => .bottom
  | .unresolved => .fact "Ob das Geschäft dem Inhaber als Vertragspartei zuzurechnen ist, steht offen"
      .unknown [externalSource]]

end GermanLegalLean.HGB.SilentPartnership
