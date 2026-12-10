import GermanLegalLean.Statutes.HGB.CommercialTransaction

namespace GermanLegalLean.HGB.CommercialTransactionPresumptions

abbrev generalSource := "hgb.344.1.1.presumption-for-merchant-legal-transactions"
abbrev debtSource := "hgb.344.2.1.presumption-for-signed-debt-instrument"

inductive Context where
  | commercialClassification | consumerClassification | unresolved
  deriving Repr

structure DebtInstrument where
  dealId : String
  signedBy : String
  evidencesDebt : Evidence
  documentShowsNonBusiness : Evidence
  undisputedKnownNonBusiness : Evidence
  deriving Repr

structure Review where
  deal : CommercialTransaction.Deal
  party : CommercialTransaction.Party
  context : Context
  commercialConnectionInDoubt : Evidence
  debtInstrument : Option DebtInstrument
  deriving Repr

def Context.commercialScope (ctx : Context) (source : String) : Guard :=
  match ctx with
  | .commercialClassification => .top
  | .consumerClassification => .bottom
  | .unresolved => .fact "Gegenstand der Prüfung ist die handelsrechtliche Betriebszuordnung" .unknown [source]

def Review.presumptionForLegalTransaction (r : Review) : Guard := .all [
  r.deal.partyIsMerchant r.party generalSource,
  r.context.commercialScope generalSource,
  match r.deal.kind with
  | .legalTransaction => .top
  | .unresolved => .fact "Die geprüfte Handlung ist ein Rechtsgeschäft" .unknown [generalSource]
  | _ => .bottom,
  .fact "Nach Würdigung der Tatsachen bestehen Zweifel über die Betriebszugehörigkeit"
    r.commercialConnectionInDoubt [generalSource],
  match r.party.relatesToOperation with
  | .yes | .no => .bottom
  | .unknown | .disputed => .top]

def Review.presumptionForDebtInstrument (r : Review) : Guard := .all [
  r.deal.partyIsMerchant r.party debtSource,
  r.context.commercialScope debtSource,
  match r.debtInstrument with
  | none => .bottom
  | some instrument => .all [
    .check "Die Urkunde betrifft denselben Vorgang und ist dem geprüften Unterzeichner zugeordnet"
      (instrument.dealId == r.deal.id && instrument.signedBy == r.party.id),
    .fact "Die gezeichnete Urkunde dient dem Nachweis einer Schuld"
      instrument.evidencesDebt [debtSource],
    .deny (.fact "Aus der Urkunde ergibt sich ihr außerbetrieblicher Charakter"
      instrument.documentShowsNonBusiness [debtSource]),
    .deny (.fact "Der außerbetriebliche Charakter ist unstreitig und dem Gläubiger bekannt"
      instrument.undisputedKnownNonBusiness [debtSource])]]

def Review.classifiedCommercial (r : Review) : Guard := .all [
  r.context.commercialScope generalSource,
  .any [r.deal.isCommercialFor r.party, r.presumptionForLegalTransaction, r.presumptionForDebtInstrument]]

end GermanLegalLean.HGB.CommercialTransactionPresumptions
