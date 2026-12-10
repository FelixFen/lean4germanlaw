import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialCareStandard

abbrev careSource := "hgb.347.1.1.care-of-an-ordinarily-prudent-merchant"
abbrev grossSource := "hgb.347.2.1.bgb-gross-negligence-privilege-preserved"
abbrev ownCareSource := "hgb.347.2.1.bgb-own-affairs-standard-preserved"

inductive BGBPrivilege where
  | none | onlyGrossNegligence | careInOwnAffairs | unresolved
  deriving BEq, Repr

structure Review where
  deal : CommercialTransaction.Deal
  debtor : CommercialTransaction.Party
  creditor : String
  owesCareFromDeal : Evidence
  privilege : BGBPrivilege
  fellShortOfPrudentMerchant : Evidence
  grossNegligence : Evidence
  fellShortOfOwnCare : Evidence
  deriving Repr

def Review.dutyInCommercialDeal (r : Review) : Guard := .all [
  r.deal.isCommercialFor r.debtor,
  .check "Die Pflicht wird einer anderen Person geschuldet" (!r.creditor.isEmpty && r.creditor != r.debtor.id),
  .fact "Aus diesem Handelsgeschäft besteht eine Sorgfaltspflicht" r.owesCareFromDeal [careSource]]

def Review.privilegeApplies (r : Review) (expected : BGBPrivilege) (source : String) : Guard :=
  match r.privilege with
  | .unresolved => .fact "Eine Haftungserleichterung des BGB für diese Pflicht ist festgestellt" .unknown [source]
  | other => .check "Der einschlägige Sorgfaltsmaßstab ist festgestellt" (other == expected)

def Review.preservesGrossPrivilege (r : Review) : Guard :=
  .all [r.dutyInCommercialDeal,r.privilegeApplies .onlyGrossNegligence grossSource]

def Review.preservesOwnCare (r : Review) : Guard :=
  .all [r.dutyInCommercialDeal,r.privilegeApplies .careInOwnAffairs ownCareSource]

def Review.requiresPrudentMerchantCare (r : Review) : Guard :=
  .all [r.dutyInCommercialDeal,r.privilegeApplies .none careSource]

def Review.breachesCareStandard (r : Review) : Guard := .any [
  .all [r.requiresPrudentMerchantCare,
    .fact "Die Sorgfalt eines ordentlichen Kaufmanns wurde unterschritten" r.fellShortOfPrudentMerchant [careSource]],
  .all [r.preservesGrossPrivilege, .fact "Der Schuldner handelte grob fahrlässig" r.grossNegligence [grossSource]],
  .all [r.preservesOwnCare, .any [
    .fact "Der Schuldner unterschritt seine eigenübliche Sorgfalt" r.fellShortOfOwnCare [ownCareSource],
    .fact "Der Schuldner handelte grob fahrlässig (§ 277 BGB)" r.grossNegligence [ownCareSource]]]]

end GermanLegalLean.HGB.CommercialCareStandard
