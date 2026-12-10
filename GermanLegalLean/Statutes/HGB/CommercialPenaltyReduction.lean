import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialPenaltyReduction

abbrev exclusionSource := "hgb.348.1.no-reduction-of-commercial-contractual-penalty-under-bgb-343"

structure Review where
  promise : CommercialTransaction.Deal
  promisor : CommercialTransaction.Party
  isContractualPenalty : Evidence
  becamePayable : Evidence
  paymentMade : Evidence
  applicationForReduction : Evidence
  disproportionate : Evidence
  extraordinaryDisproportion : Evidence
  deriving Repr

def Review.penaltyPromised (r : Review) : Guard := .all [
  r.promise.occurred exclusionSource,
  .fact "Der Schuldner versprach in diesem Geschäft eine Vertragsstrafe" r.isContractualPenalty [exclusionSource]]

def Review.reductionExcluded (r : Review) : Guard :=
  .all [r.penaltyPromised,r.promise.isCommercialFor r.promisor]

def Review.reductionUnderBgb343 (r : Review) : Guard := .all [
  r.penaltyPromised,
  .deny r.reductionExcluded,
  .fact "Die Vertragsstrafe ist verwirkt" r.becamePayable [exclusionSource],
  .fact "Der Schuldner hat die Herabsetzung beantragt" r.applicationForReduction [exclusionSource],
  .fact "Die Forderung ist unverhältnismäßig hoch" r.disproportionate [exclusionSource],
  .deny (.fact "Der Schuldner hat die Vertragsstrafe bereits entrichtet" r.paymentMade [exclusionSource])]

def Review.furtherControlUnderGoodFaith (r : Review) : Guard := .all [
  r.reductionExcluded,
  .fact "Die Vertragsstrafe ist verwirkt" r.becamePayable [exclusionSource],
  .fact "Zwischen Vertragsstrafe und Bedeutung der Zuwiderhandlung besteht ein außerordentliches Missverhältnis"
    r.extraordinaryDisproportion [exclusionSource]]

end GermanLegalLean.HGB.CommercialPenaltyReduction
