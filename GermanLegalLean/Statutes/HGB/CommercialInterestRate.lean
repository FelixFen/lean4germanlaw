import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialInterestRate

open CommercialTransaction (Deal Party)

abbrev statutorySource := "hgb.352.1.1.statutory-interest-rate"
abbrev promiseSource := "hgb.352.1.2.promised-interest-rate"
abbrev codeSource := "hgb.352.2.1.hgb-unspecified-interest-rate"

def annualBasisPoints : Nat := 500

inductive Basis where
  | statutory | defaultInterest | promised | thisCode | other | unresolved
  deriving BEq, Repr

structure Review where
  deal : Deal
  creditor : Party
  debtor : Party
  basis : Basis
  interestOwed : Evidence
  rateSpecified : Evidence
  deriving Repr

def Review.bilateral (r : Review) : Guard := .all [
  .check "Gläubiger und Schuldner sind verschiedene Parteien" (r.creditor.id != r.debtor.id),
  r.deal.isCommercialFor r.creditor,
  r.deal.isCommercialFor r.debtor]

private def Review.hasBasis (r : Review) (basis : Basis) (source : String) : Guard :=
  match r.basis with
  | .unresolved => .fact "Der Grund der Zinsverpflichtung ist offen" .unknown [source]
  | actual => .check "Der bezeichnete Zinsgrund liegt vor" (actual == basis)

private def Review.owed (r : Review) (source : String) : Guard := .all [
  r.deal.assessment.scope source,
  .fact "Die bezeichnete Zinsverpflichtung besteht dem Grunde nach" r.interestOwed [source]]

def Review.statutoryRate (r : Review) : Guard := .all [
  r.owed statutorySource, r.hasBasis .statutory statutorySource, r.bilateral]

def Review.promisedRate (r : Review) : Guard := .all [
  r.owed promiseSource, r.hasBasis .promised promiseSource, r.bilateral,
  .deny (.fact "Das Zinsversprechen bestimmt einen Zinsfuß" r.rateSpecified [promiseSource])]

def Review.codeRate (r : Review) : Guard := .all [
  r.owed codeSource, r.hasBasis .thisCode codeSource,
  .deny (.fact "Die HGB-Zinsvorschrift bestimmt die Höhe" r.rateSpecified [codeSource])]

def Review.applies (r : Review) : Guard :=
  .any [r.statutoryRate, r.promisedRate, r.codeRate]

def Review.basisPoints (r : Review) : Option Nat :=
  if r.applies.established then some annualBasisPoints else none

end GermanLegalLean.HGB.CommercialInterestRate
