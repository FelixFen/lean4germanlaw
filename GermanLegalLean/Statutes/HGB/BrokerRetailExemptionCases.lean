import GermanLegalLean.Statutes.HGB.BrokerRetailExemption
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerRetailExemption
namespace Examples

def wholesale := BrokerStatus.Examples.goods
def retail : BrokerStatus.Review := { wholesale with goodsInRetailTrade := .yes }
def classificationOpen : BrokerStatus.Review := { wholesale with goodsInRetailTrade := .unknown }
def insurance : BrokerStatus.Review := { wholesale with object := .insurance }
def savings : BrokerStatus.Review := { wholesale with object := .buildingSocietySavings }
def smallBusiness := BrokerStatus.Examples.small
def land := BrokerStatus.Examples.land

theorem retail_goods_exclude_both_documentary_duties_only :
    (retailExclusion retail .closingNote).established ∧ (retailExclusion retail .diary).established ∧
    (provisionApplies retail .other).established ∧ (retailExclusion wholesale .diary).established false ∧
    (provisionApplies smallBusiness .closingNote).established := by decide

theorem insurance_and_building_society_savings_exempt_only_diaries :
    (insuranceSavingsExclusion insurance .diary).established ∧ (insuranceSavingsExclusion savings .diary).established ∧
    (provisionApplies insurance .closingNote).established ∧ (provisionApplies savings .other).established ∧
    (insuranceSavingsExclusion wholesale .diary).established false := by decide

theorem unknown_retail_classification_keeps_affected_duties_open :
    !((provisionApplies classificationOpen .diary).established || (provisionApplies classificationOpen .diary).established false) ∧
    (provisionApplies classificationOpen .other).established ∧ (provisionApplies land .other).established false := by decide

private def row (id details : String) (r : BrokerStatus.Review) (d : Duty) : BGB.PackageCase :=
  let a := r.assessment
  ⟨"hgb-broker-retail-exemption-" ++ id, details, [
    a.finding retailSource [retailSource] "Die Bestimmung entfällt für diese Vermittlung von Warengeschäften im Kleinverkehr" (retailExclusion r d),
    a.finding insuranceSavingsSource [insuranceSavingsSource] "Die Tagebuchbestimmung entfällt für diesen Versicherungs- oder Bausparvertrag" (insuranceSavingsExclusion r d),
    a.finding "provision-applicable" [retailSource,insuranceSavingsSource] "Die geprüfte Vorschrift bleibt für dieses Geschäft anwendbar" (provisionApplies r d)
  ], a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "retail-note" "Die Vermittlung eines Warengeschäfts im Kleinverkehr betrifft die Schlußnote." retail .closingNote,
  row "retail-diary" "Der Makler vermittelt dieses Warengeschäft im Kleinverkehr." retail .diary,
  row "retail-fee" "Der Anspruch auf Maklerlohn betrifft eine andere Vorschrift des Abschnitts." retail .other,
  row "wholesale" "Derselbe Makler vermittelt diesmal ein Warengeschäft außerhalb des Kleinverkehrs." wholesale .diary,
  row "small-business" "Der Maklerbetrieb ist klein. Das vermittelte Warengeschäft liegt außerhalb des Kleinverkehrs." smallBusiness .closingNote,
  row "classification-open" "Die Einordnung als Warengeschäft im Kleinverkehr bleibt ungeklärt." classificationOpen .diary,
  row "insurance-diary" "Die Vermittlung eines Versicherungsvertrags betrifft die Tagebuchführung." insurance .diary,
  row "insurance-note" "Die Vermittlung eines Versicherungsvertrags betrifft die Schlußnote." insurance .closingNote,
  row "savings-diary" "Der Makler vermittelt einen Bausparvertrag." savings .diary,
  row "savings-other" "Eine andere Bestimmung des Abschnitts betrifft die Bausparvermittlung." savings .other,
  row "excluded-real-estate" "Bei einer Grundstücksvermittlung greift bereits § 93 Abs. 2 HGB." land .other
]

end Examples

def package : BGB.Package :=
  ⟨"broker-retail-exemption","Ausnahmen für Kleinverkehr, Versicherungs- und Bausparverträge nach § 104 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerRetailExemption
