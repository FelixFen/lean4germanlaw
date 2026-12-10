import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.InsuranceAgency

open BGB.AvoidanceGrounds (Observation)

abbrev definitionSource := "hgb.92.1.1.insurance-agency"
abbrev generalSource := "hgb.92.2.1.general-agency-rules-subject-to-commission-exceptions"
abbrev causationSource := "hgb.92.3.1.transaction-attributable-to-agent"
abbrev districtSource := "hgb.92.3.2.no-statutory-district-commission"
abbrev premiumSource := "hgb.92.4.1.payment-of-relevant-premium"
abbrev savingsSource := "hgb.92.5.1.building-society-agents"

inductive Sector where
  | insurance | buildingSociety | other | unresolved
  deriving BEq, Repr

structure Receipt where
  contract : String
  installment : String
  payer : String
  payment : Observation
  deriving Repr

structure Review where
  assessment : CompanyRegister.Assessment
  sector : Sector
  commercialAgent : Evidence
  entrustedToMediate : Evidence
  entrustedToConclude : Evidence
  principalIsSectorProvider : Evidence
  concludedDealInMandate : Evidence
  attributableToAgent : Evidence
  contract : String
  customer : String
  commissionBaseInstallment : String
  receipt : Receipt
  deriving Repr

def Review.representativeIn (r : Review) (sector : Sector) (source : String) : Guard := .all [
  r.assessment.scope source,
  (match r.sector with
   | .unresolved => .fact "Die Sparte der vermittelten Verträge ist ungeklärt" .unknown [source]
   | known => .check "Die übertragenen Geschäfte gehören zur geprüften Vertragssparte" (known == sector)),
  .fact "Die Person ist Handelsvertreter nach § 84 HGB" r.commercialAgent [source],
  .any [.fact "Die Person ist zur Vermittlung entsprechender Verträge betraut" r.entrustedToMediate [source],
        .fact "Die Person ist zum Abschluss entsprechender Verträge betraut" r.entrustedToConclude [source]]]

def Review.insuranceAgent (r : Review) : Guard := r.representativeIn .insurance definitionSource

def Review.savingsAgent (r : Review) : Guard := r.representativeIn .buildingSociety savingsSource

def Review.generalRegime (r : Review) : Guard := .all [
  .any [r.insuranceAgent,r.savingsAgent],
  .fact "Dieser Vertrag besteht mit dem Versicherer oder entsprechend der Bausparkasse"
    r.principalIsSectorProvider [generalSource]]

def Review.causalDeal (r : Review) : Guard := .all [
  r.generalRegime,
  .fact "Das konkrete Geschäft ist im geprüften Mandat zustande gekommen" r.concludedDealInMandate [causationSource],
  .fact "Der Abschluss ist auf die Tätigkeit dieses Vertreters zurückzuführen"
    r.attributableToAgent [causationSource]]

def Review.districtRuleExcluded (r : Review) : Guard := r.generalRegime

def Review.commissionAccrued (r : Review) : Guard := .all [
  r.causalDeal,
  .check "Die Zahlung betrifft den Kunden, den Vertrag und die vertragliche Provisionsgrundlage"
    (!r.contract.isEmpty && !r.customer.isEmpty && !r.commissionBaseInstallment.isEmpty &&
      r.receipt.contract == r.contract && r.receipt.payer == r.customer &&
      r.receipt.installment == r.commissionBaseInstallment),
  r.receipt.payment.seen r.assessment.asOf "Die für die Provision maßgebende Zahlung ist erfolgt" [premiumSource]]

end GermanLegalLean.HGB.InsuranceAgency
