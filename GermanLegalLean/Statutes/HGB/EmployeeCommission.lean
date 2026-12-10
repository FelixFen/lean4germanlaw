import GermanLegalLean.Statutes.HGB.CommercialEmployeeTerms

namespace GermanLegalLean.HGB.EmployeeCommission

abbrev agreementSource := "hgb.65.1.commission-for-concluded-or-brokered-transactions"
abbrev referralSource := "hgb.65.1.selected-commercial-agent-commission-provisions"

inductive PayBasis where
  | concludedTransactions | brokeredTransactions | companyTurnoverOnly | other | unresolved
  deriving BEq, Repr

inductive Provision where
  | entitlementDuringContract | assignedTerritory | entitlementAfterContract
  | collectionCommission | accrualAndMaturity | amount | accounting
  deriving BEq, Repr

def Provision.referred : Provision → Bool
  | .entitlementDuringContract | .entitlementAfterContract | .accrualAndMaturity | .amount | .accounting => true
  | .assignedTerritory | .collectionCommission => false

structure Arrangement where
  employee : CommercialEmployeeTerms.Relationship
  agreed : Evidence
  basis : PayBasis
  deriving Repr

def Arrangement.qualifies (a : Arrangement) : Guard := .all [
  a.employee.qualifies,
  .fact "Eine Provisionsvergütung ist vereinbart" a.agreed [agreementSource],
  match a.basis with
  | .concludedTransactions | .brokeredTransactions =>
    .fact "Die Abrede knüpft an den Abschluss oder die Vermittlung von Geschäften durch den Gehilfen an"
      .yes [agreementSource]
  | .unresolved => .fact "Geschäftsbezogener Inhalt der Provisionsabrede ist offen" .unknown [agreementSource]
  | _ => .check "Die Abrede knüpft an Abschluss oder Vermittlung durch den Gehilfen an" false]

def Arrangement.refers (a : Arrangement) (provision : Provision) : Guard := .all [
  a.qualifies, .check "Diese Provisionsregel gehört zu den in § 65 ausdrücklich bezeichneten Vorschriften"
    provision.referred]

structure Transaction where
  arrangement : Arrangement
  coveredByAgreement : Evidence
  concludedDuringEmployment : Evidence
  concludedAfterEmployment : Evidence
  attributableToEmployee : Evidence
  repeatFromRecruitedCustomerSameKind : Evidence
  precedingEmployeeHasExclusiveEntitlement : Evidence
  mediatedOrPredominantlyPrepared : Evidence
  timelyAfterEnd : Evidence
  coveredOfferReceivedBeforeEnd : Evidence
  deriving Repr

def Transaction.qualifiesDuring (t : Transaction) : Guard := .all [
  t.arrangement.refers .entitlementDuringContract,
  .fact "Das Geschäft fällt in den Gegenstand der Provisionsvereinbarung" t.coveredByAgreement [referralSource],
  .fact "Das Geschäft wurde im Vertragsverhältnis abgeschlossen" t.concludedDuringEmployment [referralSource],
  .any [.fact "Das Geschäft ist auf die Tätigkeit des Gehilfen zurückzuführen"
      t.attributableToEmployee [referralSource],
    .fact "Es handelt sich um ein gleichartiges Geschäft mit einem vom Gehilfen geworbenen Kunden"
      t.repeatFromRecruitedCustomerSameKind [referralSource]],
  .deny (.fact "Die Provision steht für den geprüften Anteil einer ausgeschiedenen Person zu"
    t.precedingEmployeeHasExclusiveEntitlement [referralSource])]

def Transaction.qualifiesAfter (t : Transaction) : Guard := .all [
  t.arrangement.refers .entitlementAfterContract,
  .fact "Das Geschäft fällt in den Gegenstand der Provisionsvereinbarung" t.coveredByAgreement [referralSource],
  .fact "Das Geschäft wurde nach Beendigung des Vertragsverhältnisses abgeschlossen"
    t.concludedAfterEmployment [referralSource],
  .any [.all [
    .fact "Das Geschäft wurde vermittelt oder eingeleitet und überwiegend für den Abschluss vorbereitet"
      t.mediatedOrPredominantlyPrepared [referralSource],
    .fact "Der Abschluss folgte innerhalb angemessener Frist auf die Beendigung"
      t.timelyAfterEnd [referralSource]],
    .fact "Ein qualifizierendes Drittangebot ging dem Gehilfen oder Prinzipal noch vor Beendigung zu"
      t.coveredOfferReceivedBeforeEnd [referralSource]]]

end GermanLegalLean.HGB.EmployeeCommission
