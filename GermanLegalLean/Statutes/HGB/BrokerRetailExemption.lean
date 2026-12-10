import GermanLegalLean.Statutes.HGB.BrokerStatus

namespace GermanLegalLean.HGB.BrokerRetailExemption

abbrev retailSource := "hgb.104.1.retail-goods-exempt-from-closing-notes-and-diaries"
abbrev insuranceSavingsSource := "hgb.104.2.insurance-and-building-society-savings-exempt-from-diaries"

inductive Duty where
  | closingNote | diary | other
  deriving Repr

def retailExclusion (r : BrokerStatus.Review) (duty : Duty) : Guard :=
  .all [r.hasBrokerStatus, r.retailGoods, match duty with
    | .closingNote | .diary => .top
    | .other => .bottom]

def insuranceSavingsExclusion (r : BrokerStatus.Review) (duty : Duty) : Guard :=
  .all [r.hasBrokerStatus, r.insuranceOrSavings, match duty with
    | .diary => .top
    | .closingNote | .other => .bottom]

def provisionApplies (r : BrokerStatus.Review) (duty : Duty) : Guard := .all [
  r.hasBrokerStatus,
  .deny (retailExclusion r duty),
  .deny (insuranceSavingsExclusion r duty)]

end GermanLegalLean.HGB.BrokerRetailExemption
