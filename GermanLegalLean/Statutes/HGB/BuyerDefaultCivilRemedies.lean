import GermanLegalLean.Statutes.HGB.SelfHelpSale
import GermanLegalLean.Statutes.BGB.CreditorDefaultEffects

namespace GermanLegalLean.HGB.BuyerDefaultCivilRemedies

open BGB.AvoidanceGrounds (Moment)
open BGB.CreditorDefault (Performance)

abbrev preservationSource := "hgb.374.1.civil-law-powers-unaffected"

structure OtherCivilPower where
  performance : Performance
  time : Tick
  asOf : Tick
  basis : String
  establishedUnderBGB : Evidence
  deriving Repr

inductive CivilPower where
  | deposit (facts : BGB.PerformanceDeposit.Facts)
  | selfHelpSale (realisation : BGB.SelfHelpSale.Realisation)
  | extraExpense (facts : BGB.CreditorDefaultEffects.ExtraExpense)
  | other (facts : OtherCivilPower)
  deriving Repr

structure Review where
  sale : CommercialSale.Review
  performance : Performance
  buyerDefault : SelfHelpSale.BuyerDefault
  actAt : Moment
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.sale.handelskauf preservationSource,
  r.performance.scope,
  .check "Die Leistungsposition gehört zu diesem Handelskauf und zu diesen Parteien"
    (r.performance.obligation == r.sale.id && r.performance.debtor == r.sale.seller &&
      r.performance.creditor == r.sale.buyer),
  r.buyerDefault.active r.sale r.performance.item r.actAt preservationSource]

def Review.matches (r : Review) (performance : Performance) (time asOf : Tick) : Guard :=
  match r.actAt.tick?, r.sale.assessment.asOf.tick? with
  | some act, some cutoff => .check "Die bürgerlichrechtliche Befugnis betrifft dieselbe Leistung, Zeit und denselben Bewertungsstand"
      (performance == r.performance && time == act && asOf == cutoff)
  | _, _ => .fact "Zeitlicher Abgleich mit der bürgerlichrechtlichen Prüfung ist ungeklärt" .unknown [preservationSource]

def CivilPower.supportedFor (p : CivilPower) (r : Review) : Guard :=
  match p with
  | .deposit f => .all [
    r.matches f.matter.key f.submission.reachedOffice.atTime f.matter.asOf,
    f.valid BGB.PerformanceDeposit.throughDefault]
  | .selfHelpSale sale =>
    let grounds := sale.grounds
    .all [r.matches grounds.sale.debt grounds.sale.when grounds.matter.asOf,
      match sale with
      | .auction auction => auction.allowed
      | .directSale freeSale => freeSale.allowed]
  | .extraExpense f => .all [
    r.matches f.defaultCase.key f.expense.event.atTime f.defaultCase.asOf,
    ((BGB.CreditorDefaultEffects.expenseRules f).head?.map (·.guard)).getD .bottom]
  | .other f => .all [r.matches f.performance f.time f.asOf,
    .fact "Eine bürgerlichrechtliche Rechtsgrundlage für diese Befugnis ist bezeichnet"
      (if f.basis.isEmpty then .unknown else .yes) [preservationSource],
    .fact "Die konkrete Befugnis wurde nach den Voraussetzungen des Bürgerlichen Gesetzbuchs geprüft"
      f.establishedUnderBGB [preservationSource]]

def Review.preserves (r : Review) (p : CivilPower) : Guard := .all [r.scope, p.supportedFor r]

end GermanLegalLean.HGB.BuyerDefaultCivilRemedies
