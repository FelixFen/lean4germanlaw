import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialGuaranteeDefence

abbrev guaranteeSource := "hgb.349.1.no-prior-enforcement-defence-for-commercial-guarantor"
abbrev creditOrderSource := "hgb.349.2.no-prior-enforcement-defence-for-commercial-credit-order"

inductive Basis where
  | guarantee | creditOrder | other | unresolved
  deriving BEq, Repr

structure Review where
  deal : CommercialTransaction.Deal
  guarantor : CommercialTransaction.Party
  basis : Basis
  guaranteeObligationExists : Evidence
  underAktg303 : Evidence
  generalDefenceAvailable : Evidence
  deriving Repr

def Review.guaranteeBasis (r : Review) (expected : Basis) (source : String) : Guard :=
  match r.basis with
  | .unresolved => .fact "Der Rechtsgrund der Bürgenhaftung ist festgestellt" .unknown [source]
  | basis => .check "Die Bürgenhaftung beruht auf dem für diesen Satz maßgeblichen Rechtsgrund" (basis == expected)

def Review.commonScope (r : Review) (source : String) : Guard := .all [
  r.deal.isCommercialFor r.guarantor,
  .fact "Die geprüfte Person haftet als Bürge für die Forderung" r.guaranteeObligationExists [source],
  .deny (.fact "Die Bürgschaft wurde anstelle der Sicherheitsleistung nach § 303 Abs. 3 AktG übernommen"
    r.underAktg303 [source])]

def Review.guaranteeDefenceExcluded (r : Review) : Guard :=
  .all [r.commonScope guaranteeSource,r.guaranteeBasis .guarantee guaranteeSource]

def Review.creditOrderDefenceExcluded (r : Review) : Guard :=
  .all [r.commonScope creditOrderSource,r.guaranteeBasis .creditOrder creditOrderSource]

def Review.mayRaiseDefence (r : Review) : Guard := .all [
  r.deal.occurred guaranteeSource,
  .fact "Die Bürgenhaftung besteht" r.guaranteeObligationExists [guaranteeSource,creditOrderSource],
  .any [r.guaranteeBasis .guarantee guaranteeSource,r.guaranteeBasis .creditOrder creditOrderSource],
  .fact "Die Einrede ist nach den allgemeinen Voraussetzungen der §§ 771 bis 773 BGB möglich"
    r.generalDefenceAvailable [guaranteeSource,creditOrderSource],
  .deny (.any [r.guaranteeDefenceExcluded,r.creditOrderDefenceExcluded])]

end GermanLegalLean.HGB.CommercialGuaranteeDefence
