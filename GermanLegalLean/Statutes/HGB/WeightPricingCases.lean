import GermanLegalLean.Statutes.HGB.WeightPricing

namespace GermanLegalLean.HGB.WeightPricing
namespace Examples

def regular : Review :=
  ⟨CommercialSale.baseline,"Los 10",.yes,some "Duisburg",⟨.absent,.absent⟩,some 10050,some 500,
    ⟨.absent,.absent⟩,⟨.absent,.absent⟩,.yes⟩
def expectedNet : Fraction := ⟨9550,1⟩
def byPieces : Review := {regular with priceByWeight := .no}
def missingTare : Review := {regular with packageGrams := none}
def excessiveWeight : Review := {regular with packageGrams := some 11000}
def usageFixed : Review := {regular with tare := ⟨.absent,.established "Duisburg" (.fixed 400) .yes⟩}
def usageElsewhere : Review := {regular with tare := ⟨.absent,.established "Köln" (.fixed 400) .yes⟩}
def usageIrrelevant : Review := {regular with tare := ⟨.absent,.established "Duisburg" (.fixed 400) .no⟩}
def placeUnknown : Review := {usageFixed with sellerPerformancePlace := none}
def disputedContract : Review := {usageFixed with tare := {usageFixed.tare with contract := .disputed}}
def contractualGross : Review := {usageFixed with tare := {usageFixed.tare with contract := .known .gross}}
def byProportion : Review := {regular with tare := ⟨.known (.proportional ⟨1,4⟩),.absent⟩}
def invalidProportion : Review := {regular with tare := ⟨.known (.proportional ⟨3,0⟩),.absent⟩}
def extraWeight : Review := {regular with weightAllowanceGrams := ⟨.absent,.established "Duisburg" 30 .yes⟩}
def extraWeightWrongLoc : Review := {extraWeight with sellerPerformancePlace := some "Berlin"}
def extraWeightOpen : Review := {extraWeight with weightAllowanceGrams := ⟨.unknown,extraWeight.weightAllowanceGrams.usage⟩}
def fixedCompensation : Review := {regular with compensationCents := ⟨.known 120,.established "Duisburg" 50 .yes⟩}
def soundGoods : Review := {fixedCompensation with defectiveOrUnusableParts := .no}
def disputedDefect : Review := {fixedCompensation with defectiveOrUnusableParts := .disputed}
def unilateral : Review :=
  {regular with sale := {regular.sale with buyerBusiness := ⟨.no,.no,.no⟩}}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem standard_tare_uses_actual_packaging_weight_when_weight_determines_price :
    regular.exactTare.established ∧ (regular.billableWeight expectedNet).established ∧
    unilateral.exactTare.established ∧ byPieces.exactTare.established false ∧
    (regular.billableWeight ⟨10050,1⟩).established false ∧
    (excessiveWeight.billableWeight ⟨0,1⟩).established false ∧
    !((missingTare.billableWeight expectedNet).established || (missingTare.billableWeight expectedNet).established false) := by decide

theorem valid_contract_controls_before_usage_at_sellers_place :
    contractualGross.exactTare.established false ∧ (contractualGross.billableWeight ⟨10050,1⟩).established ∧
    usageFixed.fixedOrProportionalTare.established ∧ (usageFixed.billableWeight ⟨9650,1⟩).established ∧
    usageElsewhere.exactTare.established ∧ usageIrrelevant.exactTare.established ∧
    !(placeUnknown.exactTare.established || placeUnknown.exactTare.established false) ∧
    !(disputedContract.exactTare.established || disputedContract.exactTare.established false) := by decide

theorem proportional_deduction_is_exact_and_requires_a_valid_share :
    byProportion.fixedOrProportionalTare.established ∧
    (byProportion.tareMethod (.proportional ⟨2,8⟩) fixedTareSource).established ∧
    (byProportion.billableWeight ⟨15075,2⟩).established ∧
    (byProportion.billableWeight ⟨7537,1⟩).established false ∧
    (byProportion.billableWeight ⟨30150,4⟩).established ∧
    invalidProportion.fixedOrProportionalTare.established false ∧
    (invalidProportion.billableWeight ⟨0,1⟩).established false := by decide

theorem buyer_allowance_requires_a_governing_term_and_the_exact_positive_amount :
    (extraWeight.buyerWeightAllowance 30).established ∧ (extraWeight.buyerWeightAllowance 31).established false ∧
    (regular.buyerWeightAllowance 30).established false ∧ (extraWeight.buyerWeightAllowance 0).established false ∧
    (extraWeightWrongLoc.buyerWeightAllowance 30).established false ∧
    !((extraWeightOpen.buyerWeightAllowance 30).established ||
      (extraWeightOpen.buyerWeightAllowance 30).established false) := by decide

theorem compensation_requires_a_governing_term_and_affected_goods :
    (fixedCompensation.compensation 120).established ∧ (fixedCompensation.compensation 50).established false ∧
    (soundGoods.compensation 120).established false ∧ (regular.compensation 120).established false ∧
    !((disputedDefect.compensation 120).established || (disputedDefect.compensation 120).established false) := by decide

private def row (id description : String) (r : Review := regular) (net : Fraction := expectedNet) : BGB.PackageCase :=
  let check := r.sale.assessment
  ⟨"hgb-weight-pricing-" ++ id,description,[
    check.finding exactTareSource [exactTareSource] "Das tatsächliche Verpackungsgewicht ist abzuziehen" r.exactTare,
    check.finding (exactTareSource ++ ".billable") [exactTareSource,fixedTareSource]
      s!"Nach Taraabzug sind {net.numerator}/{net.denominator} Gramm anzusetzen" (r.billableWeight net),
    check.finding fixedTareSource [exactTareSource,fixedTareSource]
      "Die Tara bestimmt sich nach einem festen Ansatz oder einem Verhältnis" r.fixedOrProportionalTare,
    check.finding allowanceSource [allowanceSource] "Dem Käufer sind 30 Gramm als Gutgewicht gutzuschreiben"
      (r.buyerWeightAllowance 30),
    check.finding compensationSource [compensationSource] "Der Käufer kann 120 Cent als Refaktie beanspruchen"
      (r.compensation 120)],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "measured-tare" "Vom Bruttogewicht wird das gemessene Verpackungsgewicht abgezogen.",
  row "piece-pricing" "Der Kaufpreis ist nach Stückzahl bestimmt." byPieces,
  row "tare-unmeasured" "Das tatsächliche Verpackungsgewicht ist noch ungeklärt." missingTare,
  row "impossible-measurement" "Das genannte Verpackungsgewicht übersteigt das Bruttogewicht." excessiveWeight ⟨0,1⟩,
  row "local-fixed-tare" "Am Erfüllungsort des Verkäufers gilt ein fester Abzug von 400 Gramm." usageFixed ⟨9650,1⟩,
  row "other-town" "Nur am Wohnort des Käufers besteht ein Handelsgebrauch zur Tara." usageElsewhere,
  row "different-trade" "Eine andere Branche am Erfüllungsort verwendet einen festen Abzug." usageIrrelevant,
  row "place-open" "Der Erfüllungsort des Verkäufers lässt sich noch nicht feststellen." placeUnknown,
  row "contract-disputed" "Eine vorrangige Vertragsregel ist streitig." disputedContract,
  row "contract-gross" "Ein wirksamer vertraglicher Bruttoansatz geht dem örtlichen Taraansatz vor."
    contractualGross ⟨10050,1⟩,
  row "proportional-tare" "Die vereinbarte Tara beträgt exakt ein Viertel des Bruttogewichts." byProportion ⟨15075,2⟩,
  row "rounded-fraction" "Preisgewicht nach Rundung auf ganze Gramm ohne ermittelte Rundungsregel." byProportion ⟨7537,1⟩,
  row "invalid-proportion" "Der Nenner des angefragten Taraanteils ist null." invalidProportion ⟨0,1⟩,
  row "weight-allowance" "Der örtliche Handelsgebrauch gewährt dem Käufer 30 Gramm Gutgewicht." extraWeight,
  row "allowance-wrong-town" "Der geltend gemachte Gutgewichtsbrauch besteht an einem anderen Ort." extraWeightWrongLoc,
  row "allowance-open" "Es ist offen, ob ein Vertrag das Gutgewicht anders bestimmt." extraWeightOpen,
  row "compensation-agreed" "Der wirksame Vertrag gewährt 120 Cent Vergütung für schadhafte Teile." fixedCompensation,
  row "sound-goods" "Die Ware weist keine schadhaften oder unbrauchbaren Teile auf." soundGoods,
  row "defect-disputed" "Das Vorliegen schadhafter oder unbrauchbarer Teile ist streitig." disputedDefect,
  row "one-commercial-party" "Nur für den Verkäufer gehört der Kauf zu seinem Handelsgewerbe." unilateral
]

end Examples

def package : BGB.Package := ⟨"weight-pricing","§ 380 HGB – Tara, Gutgewicht und Refaktie beim Kauf nach Gewicht",Examples.cases⟩

end GermanLegalLean.HGB.WeightPricing
