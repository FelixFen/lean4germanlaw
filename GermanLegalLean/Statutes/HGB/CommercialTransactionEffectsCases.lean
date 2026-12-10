import GermanLegalLean.Statutes.HGB.CommercialTransactionEffects
import GermanLegalLean.Statutes.HGB.CommercialTransactionPresumptionsCases

namespace GermanLegalLean.HGB.CommercialTransactionEffects
namespace Examples

def base := CommercialTransaction.Examples.deal
def first := CommercialTransactionPresumptions.Examples.businessProved
def customer := CommercialTransactionPresumptions.Examples.nonMerchant
def unilateral : Transaction := ⟨base,first,customer⟩
def secondMerchant := { customer with party := CommercialTransaction.Examples.secondMerchant }
def bilateral : Transaction := { unilateral with second := secondMerchant }
def neither : Transaction := { unilateral with first := CommercialTransactionPresumptions.Examples.privateProved }
def inverse : Transaction := { unilateral with first := customer, second := first }
def bothSameParty : Transaction := { unilateral with second := first }
def nonLegalAct : Transaction := { unilateral with deal := CommercialTransaction.Examples.relatedAct }
def mixedUnresolved := { unilateral with first := CommercialTransactionPresumptions.Examples.doubtOpen }
def basedOnPresumption := { unilateral with first := CommercialTransactionPresumptions.Examples.doubted }

set_option maxHeartbeats 600000

theorem general_rule_applies_symmetrically_if_either_side_has_commercial_transaction :
    (unilateral.ruleApplies .extendsToBoth .first).established ∧
    (unilateral.ruleApplies .extendsToBoth .second).established ∧
    (inverse.ruleApplies .extendsToBoth .first).established ∧
    (basedOnPresumption.ruleApplies .extendsToBoth .second).established ∧
    (neither.ruleApplies .extendsToBoth .first).established false ∧
    (bothSameParty.ruleApplies .extendsToBoth .first).established false ∧
    (nonLegalAct.ruleApplies .extendsToBoth .first).established false := by decide

theorem contrary_special_scope_remains_effective_under_unilateral_transaction :
    (unilateral.displacesGeneralExtension .bilateralCommercial).established ∧
    (unilateral.ruleApplies .bilateralCommercial .first).established false ∧
    (bilateral.ruleApplies .bilateralCommercial .second).established ∧
    (unilateral.ruleApplies .commercialForAffectedParty .first).established ∧
    (unilateral.ruleApplies .commercialForAffectedParty .second).established false ∧
    (unilateral.ruleApplies .excluded .first).established false ∧
    !((unilateral.ruleApplies .unresolved .first).established ||
      (unilateral.ruleApplies .unresolved .first).established false) := by decide

private def row (id details : String) (t : Transaction) (scope : Scope := .extendsToBoth) : BGB.PackageCase :=
  let check := t.deal.assessment
  ⟨"hgb-commercial-transaction-effects-" ++ id,details,[
    check.finding extensionSource [extensionSource] "Das Rechtsgeschäft ist mindestens für einen Teil ein Handelsgeschäft"
      t.atLeastOne,
    check.finding exceptionSource [exceptionSource] "Die Sondervorschrift geht der Erstreckung nach § 345 HGB vor"
      (t.displacesGeneralExtension scope),
    check.finding "applies-first" [extensionSource,exceptionSource] "Die bezeichnete Handelsgeschäftsvorschrift gilt für den ersten Teil"
      (t.ruleApplies scope .first),
    check.finding "applies-second" [extensionSource,exceptionSource] "Die bezeichnete Handelsgeschäftsvorschrift gilt für den zweiten Teil"
      (t.ruleApplies scope .second)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "one-side-first" "Das Geschäft gehört allein für den ersten Teil zum Betrieb seines Handelsgewerbes." unilateral,
  row "one-side-second" "Das Geschäft ist nur für den zweiten Teil ein Handelsgeschäft." inverse,
  row "both-sides" "Beide Teile schließen ein Handelsgeschäft." bilateral,
  row "neither-side" "Die Parteien schließen kein Handelsgeschäft." neither,
  row "same-actor" "Es sind zwei Rollen derselben Person bezeichnet." bothSameParty,
  row "unilateral-act" "Der Vorgang ist kein von § 345 erfasstes zweiseitiges Rechtsgeschäft." nonLegalAct,
  row "merchant-status-open" "Die Betriebszugehörigkeit für die möglicherweise kaufmännische Partei ist ungeklärt." mixedUnresolved,
  row "merchant-presumed" "Das Handelsgeschäft einer Partei beruht auf einer anwendbaren Vermutung nach § 344 HGB." basedOnPresumption,
  row "bilateral-rule-unilateral-deal" "Beim einseitigen Handelsgeschäft wird die Rügeobliegenheit nach § 377 HGB geprüft." unilateral .bilateralCommercial,
  row "bilateral-rule-bilateral-deal" "Der Anwendungsbereich einer Vorschrift für beiderseitige Handelsgeschäfte ist eröffnet." bilateral .bilateralCommercial,
  row "side-specific" "Die Sondervorschrift verlangt das Handelsgeschäft auf der jeweils betroffenen Seite." unilateral .commercialForAffectedParty,
  row "no-extension" "Die konkret maßgebliche Sondervorschrift schließt die Erstreckung aus." unilateral .excluded,
  row "special-scope-open" "Die Reichweite der geprüften Vorschrift ist ungeklärt." unilateral .unresolved
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-transaction-effects","Einseitige und beiderseitige Handelsgeschäfte nach § 345 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialTransactionEffects
