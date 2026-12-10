import GermanLegalLean.Statutes.HGB.Commission403
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission403
namespace Examples

def authority := Commission383.Examples.contract
def ownPurchase : Invoice := ⟨authority,.takesAsBuyer,.yes,.yes,some 2000,some 2000,some 750,.yes,some 750⟩
def ownSale : Invoice :=
  { ownPurchase with contract := { authority with direction := .purchase }, execution := .suppliesAsSeller }
def excessCommission : Invoice := { ownPurchase with commissionCents := some 2001 }
def unknownCommission : Invoice := { ownPurchase with ordinaryCommissionCents := none }
def unusualCost : Invoice := { ownSale with ordinaryCostUnderComparableCommission := .no }
def excessCost : Invoice := { ownSale with billedCostCents := some 751 }
def disputedCost : Invoice := { ownSale with ordinaryCostUnderComparableCommission := .disputed }
def ordinaryExecution : Invoice := { ownPurchase with execution := .withThirdParty, authorisedSelfEntry := .no }
def unauthorised : Invoice := { ownPurchase with authorisedSelfEntry := .no }
def differentGoods : Invoice := { ownPurchase with performanceConcernsCommissionedGoods := .no }

theorem ordinary_commission_stays_with_effective_self_entry :
    ownPurchase.ordinaryCommission.established ∧ ownSale.ordinaryCommission.established ∧
    excessCommission.ordinaryCommission.established false ∧ ordinaryExecution.ordinaryCommission.established false ∧
    !(unknownCommission.ordinaryCommission.established || unknownCommission.ordinaryCommission.established false) := by decide

theorem customary_cost_kind_and_amount_are_checked_separately :
    ownSale.regularCosts.established ∧ unusualCost.regularCosts.established false ∧
    excessCost.regularCosts.established false ∧
    !(disputedCost.regularCosts.established || disputedCost.regularCosts.established false) := by decide

theorem self_entry_and_subject_match_are_preconditions :
    unauthorised.ordinaryCommission.established false ∧ unauthorised.regularCosts.established false ∧
    differentGoods.ordinaryCommission.established false ∧ differentGoods.regularCosts.established false := by decide

private def row (id description : String) (i : Invoice) : BGB.PackageCase :=
  let a := i.contract.assessment
  ⟨"hgb-commission-403-" ++ id,description,[
    a.finding ordinaryCommissionSource [ordinaryCommissionSource]
      "Der Kommissionär ist beim Selbsteintritt zu der abgerechneten gewöhnlichen Provision berechtigt" i.ordinaryCommission,
    a.finding regularCostsSource [regularCostsSource]
      "Der Kommissionär darf den bei vergleichbaren Kommissionsgeschäften üblichen Kostenposten berechnen" i.regularCosts],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "takes-as-buyer" "Der Kommissionär übernimmt die Ware selbst als Käufer und stellt gewöhnliche Provision und übliche Kosten in Rechnung." ownPurchase,
  row "supplies-as-seller" "Der Kommissionär liefert selbst als Verkäufer zu den gewöhnlichen Konditionen." ownSale,
  row "excess-commission" "Die Provision um einen Cent über dem gewöhnlichen Betrag wird nach § 403 geprüft." excessCommission,
  row "commission-unquantified" "Die gewöhnliche Provision ist der Höhe nach ungeklärt." unknownCommission,
  row "unusual-cost" "Der berechnete Kostenposten kommt bei vergleichbaren Kommissionen nicht regelmäßig vor." unusualCost,
  row "excess-cost" "Ein üblicher Kostenposten wird oberhalb des branchentypischen Betrags abgerechnet." excessCost,
  row "cost-custom-disputed" "Die Branchenüblichkeit des berechneten Kostenpostens ist streitig." disputedCost,
  row "third-party-execution" "Ein außenstehender Dritter führt das Ausführungsgeschäft mit dem Kommissionär durch." ordinaryExecution,
  row "unauthorised-self-entry" "Der Kommissionär übernimmt die Ware trotz ausgeschlossenen Selbsteintritts." unauthorised,
  row "different-goods" "Der Selbsteintritt betrifft ein anderes Gut als den Gegenstand des Auftrags." differentGoods
]

end Examples

def package : BGB.Package :=
  ⟨"commission-403","Gewöhnliche Provision und regelmäßige Kosten beim Selbsteintritt nach § 403 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission403
