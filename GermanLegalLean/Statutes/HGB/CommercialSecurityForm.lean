import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialSecurityForm

abbrev guaranteeSource := "hgb.350.1.form-exception-for-commercial-guarantee"
abbrev promiseSource := "hgb.350.1.form-exception-for-commercial-debt-promise"
abbrev acknowledgementSource := "hgb.350.1.form-exception-for-commercial-debt-acknowledgement"

inductive Instrument where
  | guarantee | abstractPromise | abstractAcknowledgement | other | unresolved
  deriving BEq, Repr

structure Review where
  deal : CommercialTransaction.Deal
  declarant : CommercialTransaction.Party
  instrument : Instrument
  instrumentAgreedApartFromForm : Evidence
  otherFormRequired : Evidence
  otherFormSatisfied : Evidence
  deriving Repr

def Review.kindMatches (r : Review) (expected : Instrument) (source : String) : Guard :=
  match r.instrument with
  | .unresolved => .fact "Die rechtliche Art der abgegebenen Erklärung ist festgestellt" .unknown [source]
  | kind => .check "Die Erklärung ist das bezeichnete Sicherungs- oder Verpflichtungsgeschäft" (kind == expected)

def Review.specialFormWaived (r : Review) (expected : Instrument) (source : String) : Guard := .all [
  r.kindMatches expected source,
  r.deal.isCommercialFor r.declarant]

def Review.guaranteeFormWaived (r : Review) : Guard :=
  r.specialFormWaived .guarantee guaranteeSource

def Review.promiseFormWaived (r : Review) : Guard :=
  r.specialFormWaived .abstractPromise promiseSource

def Review.acknowledgementFormWaived (r : Review) : Guard :=
  r.specialFormWaived .abstractAcknowledgement acknowledgementSource

def Review.noBarrierUnderCheckedFormRules (r : Review) : Guard := .all [
  .any [r.guaranteeFormWaived,r.promiseFormWaived,r.acknowledgementFormWaived],
  .fact "Das erklärte Geschäft ist von den Beteiligten unabhängig von der Form vereinbart"
    r.instrumentAgreedApartFromForm [guaranteeSource,promiseSource,acknowledgementSource],
  .any [
    .deny (.fact "Ein eigenständiges Formerfordernis gilt" r.otherFormRequired [guaranteeSource,promiseSource,acknowledgementSource]),
    .fact "Das eigenständige Formerfordernis ist erfüllt" r.otherFormSatisfied [guaranteeSource,promiseSource,acknowledgementSource]]]

end GermanLegalLean.HGB.CommercialSecurityForm
