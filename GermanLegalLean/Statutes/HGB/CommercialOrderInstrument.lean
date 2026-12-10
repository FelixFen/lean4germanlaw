import GermanLegalLean.Statutes.HGB.CompanyRegister

namespace GermanLegalLean.HGB.CommercialOrderInstrument

abbrev directionSource := "hgb.363.1.1.merchant-direction-to-order"
abbrev promiseSource := "hgb.363.1.2.merchant-undertaking-to-order"
abbrev documentSource := "hgb.363.2.specified-documents-to-order"

inductive Subject where
  | money | securities | otherFungible | nonfungible | unresolved
  deriving Repr

inductive DocumentKind where
  | direction | undertaking | billOfLading | consignmentBill | warehouseWarrant
  | transportInsurancePolicy | other | unresolved
  deriving Repr

inductive Medium where
  | physical | electronic (equivalence : Guard)
  deriving Repr

structure Instrument where
  assessment : CompanyRegister.Assessment
  kind : DocumentKind
  toOrder : Evidence
  addresseeMerchant : Evidence := .unknown
  issuerMerchant : Evidence := .unknown
  subject : Subject := .unresolved
  dependsOnCounterperformance : Evidence := .unknown
  medium : Medium := .physical
  deriving Repr

def Subject.eligible (subject : Subject) (source : String) : Guard :=
  match subject with
  | .money | .securities | .otherFungible => .top
  | .nonfungible => .bottom
  | .unresolved => .fact "Geld, Wertpapiere oder andere vertretbare Sachen sind Gegenstand" .unknown [source]

def Instrument.toOrderGuard (i : Instrument) (source : String) : Guard := .all [
  i.assessment.scope source,
  match i.medium with
  | .physical => .top
  | .electronic equivalence => equivalence,
  .fact "Die Urkunde lautet an Order" i.toOrder [source]]

def Instrument.eligiblePayment (i : Instrument) (source : String) : Guard := .all [
  i.toOrderGuard source, i.subject.eligible source,
  .deny (.fact "Die Urkunde macht die Leistung von einer Gegenleistung abhängig"
    i.dependsOnCounterperformance [source])]

def Instrument.directionTransferable (i : Instrument) : Guard :=
  match i.kind with
  | .direction => .all [
    i.eligiblePayment directionSource,
    .fact "Die Anweisung ist auf einen Kaufmann ausgestellt" i.addresseeMerchant [directionSource]]
  | .unresolved => .all [i.eligiblePayment directionSource, .fact "Es handelt sich um eine Anweisung" .unknown [directionSource]]
  | _ => .bottom

def Instrument.undertakingTransferable (i : Instrument) : Guard :=
  match i.kind with
  | .undertaking => .all [
    i.eligiblePayment promiseSource,
    .fact "Ein Kaufmann hat den Verpflichtungsschein ausgestellt" i.issuerMerchant [promiseSource]]
  | .unresolved => .all [i.eligiblePayment promiseSource, .fact "Es handelt sich um einen Verpflichtungsschein" .unknown [promiseSource]]
  | _ => .bottom

def Instrument.specifiedDocumentTransferable (i : Instrument) : Guard :=
  match i.kind with
  | .billOfLading | .consignmentBill | .warehouseWarrant | .transportInsurancePolicy => i.toOrderGuard documentSource
  | .unresolved => .all [
    i.toOrderGuard documentSource,
    .fact "Die Urkunde ist eine der in § 363 Abs. 2 HGB genannten Urkunden" .unknown [documentSource]]
  | _ => .bottom

def Instrument.transferable (i : Instrument) : Guard :=
  .any [i.directionTransferable, i.undertakingTransferable, i.specifiedDocumentTransferable]

end GermanLegalLean.HGB.CommercialOrderInstrument
