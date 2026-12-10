import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission403

abbrev ordinaryCommissionSource := "hgb.403.1.ordinary-commission-after-self-entry"
abbrev regularCostsSource := "hgb.403.1.customary-costs-after-self-entry"

inductive Execution where
  | suppliesAsSeller | takesAsBuyer | withThirdParty | unknown
  deriving Repr

structure Invoice where
  contract : Commission383.Contract
  execution : Execution
  authorisedSelfEntry : Evidence
  performanceConcernsCommissionedGoods : Evidence
  commissionCents : Option Nat
  ordinaryCommissionCents : Option Nat
  billedCostCents : Option Nat
  ordinaryCostUnderComparableCommission : Evidence
  customaryCostLimitCents : Option Nat
  deriving Repr

def Invoice.selfEntry (i : Invoice) (source : String) : Guard := .all [
  i.contract.qualifies,
  .fact "Der konkrete Selbsteintritt ist wirksam" i.authorisedSelfEntry [source],
  .fact "Die Ausführung erfasst das Kommissionsgut" i.performanceConcernsCommissionedGoods [source],
  .fact "Der Kommissionär lieferte als Verkäufer oder übernahm als Käufer"
    (match i.execution, i.contract.direction with
     | .suppliesAsSeller, .purchase | .takesAsBuyer, .sale => .yes
     | .unknown, _ | _, .unresolved => .unknown
     | _, _ => .no) [source]]

def Invoice.ordinaryCommission (i : Invoice) : Guard := .all [
  i.selfEntry ordinaryCommissionSource,
  match i.commissionCents, i.ordinaryCommissionCents with
  | some charge, some usual => .check "Die abgerechnete Provision geht nicht über die gewöhnliche Provision hinaus"
      (charge ≤ usual)
  | _, _ => .fact "Abgerechnete oder gewöhnliche Provision ist nicht beziffert"
      .unknown [ordinaryCommissionSource]]

def Invoice.regularCosts (i : Invoice) : Guard := .all [
  i.selfEntry regularCostsSource,
  .fact "Der Kostenposten kommt bei vergleichbaren Kommissionsgeschäften regelmäßig vor"
    i.ordinaryCostUnderComparableCommission [regularCostsSource],
  match i.billedCostCents, i.customaryCostLimitCents with
  | some charge, some usual => .check "Der Kostenposten bleibt im nachgewiesenen üblichen Betrag"
      (charge ≤ usual)
  | _, _ => .fact "Der berechnete oder der vergleichbare Kostenbetrag ist nicht beziffert"
      .unknown [regularCostsSource]]

end GermanLegalLean.HGB.Commission403
