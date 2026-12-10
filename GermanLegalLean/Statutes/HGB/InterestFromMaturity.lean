import GermanLegalLean.Statutes.HGB.CommercialInterestRate

namespace GermanLegalLean.HGB.InterestFromMaturity

open BGB.AvoidanceGrounds (Moment Observation)
open CommercialTransaction (Deal Party)

abbrev maturitySource := "hgb.353.1.interest-from-maturity"
abbrev compoundSource := "hgb.353.2.no-interest-on-interest"

structure Review where
  assess : CompanyRegister.Assessment
  deal : Deal
  creditor : Party
  debtor : Party
  claimFromDeal : Evidence
  maturity : Observation
  isInterestClaim : Evidence
  excludedByAgreement : Evidence
  deriving Repr

def Review.matureBusinessClaim (r : Review) : Guard := .all [
  r.assess.scope maturitySource,
  .check "Gläubiger und Schuldner sind verschiedene Parteien" (r.creditor.id != r.debtor.id),
  r.deal.isCommercialFor r.creditor,
  r.deal.isCommercialFor r.debtor,
  .fact "Die Forderung besteht aus genau diesem Handelsgeschäft" r.claimFromDeal [maturitySource],
  r.maturity.seen r.assess.asOf "Fälligkeit" [maturitySource],
  match r.deal.made.when?, r.maturity.when? with
  | some transactionTime, some maturityTime =>
    .check "Die Fälligkeit folgt auf das begründende Geschäft" (transactionTime.noLaterThan maturityTime)
  | _, _ => .top]

def Review.compoundInterestBar (r : Review) : Guard := .all [
  r.matureBusinessClaim,
  .fact "Die zu verzinsende Forderung ist eine Zinsforderung" r.isInterestClaim [compoundSource]]

def Review.interestFromMaturity (r : Review) : Guard := .all [
  r.matureBusinessClaim,
  .deny (.fact "Die zu verzinsende Forderung ist eine Zinsforderung" r.isInterestClaim [compoundSource]),
  .deny (.fact "Der Anspruch ist wirksam vertraglich ausgeschlossen" r.excludedByAgreement [maturitySource])]

def Review.accrualStart (r : Review) : Option Moment :=
  if r.interestFromMaturity.established then
    r.maturity.when?.map fun time => ⟨time.day, 0⟩
  else none

end GermanLegalLean.HGB.InterestFromMaturity
