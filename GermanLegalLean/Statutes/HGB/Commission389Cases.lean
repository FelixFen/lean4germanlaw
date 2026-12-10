import GermanLegalLean.Statutes.HGB.Commission389
import GermanLegalLean.Statutes.HGB.Commission383Cases

namespace GermanLegalLean.HGB.Commission389
namespace Examples

def commission := Commission383.Examples.contract
def omission : Review := ⟨commission,commission.subjectId,.yes,.yes⟩
def complied : Review := { omission with omittedDueDirections := .no }
def noDuty : Review := { omission with principalMustGiveDirections := .no }
def dutyDisputed : Review := { omission with principalMustGiveDirections := .disputed }
def wrongGoods : Review := { omission with goods := "Warenlos 2" }
def publicAuction : Sale := ⟨.publicAuction,.yes,.no,.no,.no⟩
def unannouncedAuction : Sale := { publicAuction with warned := .no }
def urgentAuction : Sale := { unannouncedAuction with perishable := .yes, imminentDanger := .yes }
def negotiatedSale : Sale := { publicAuction with method := .privateSale .yes .yes .yes }
def noMarketPrice : Sale := { publicAuction with method := .privateSale .no .yes .yes }

theorem right_requires_duty_and_omission_for_same_goods :
    omission.remedies.established ∧ complied.remedies.established false ∧ noDuty.remedies.established false ∧
    wrongGoods.remedies.established false ∧
    !(dutyDisputed.remedies.established || dutyDisputed.remedies.established false) := by decide

theorem deposit_and_self_help_have_distinct_requirements :
    (omission.canDeposit .yes).established ∧ (omission.canDeposit .no).established false ∧
    (publicAuction.allowed omission).established ∧ (unannouncedAuction.allowed omission).established false ∧
    (urgentAuction.allowed omission).established ∧ (negotiatedSale.allowed omission).established ∧
    (noMarketPrice.allowed omission).established false := by decide

private def row (id description : String) (r : Review) (deposit : Evidence := .yes)
    (sale : Sale := publicAuction) : BGB.PackageCase :=
  let a := r.commission.assessment
  ⟨"hgb-commission-389-" ++ id,description,[
    a.finding remedySource [remedySource] "Dem Kommissionär stehen die Verkäuferrechte nach § 373 HGB zu" r.remedies,
    a.finding "deposit" [remedySource] "Das Gut kann auf Gefahr und Kosten des Kommittenten sicher hinterlegt werden"
      (r.canDeposit deposit),
    a.finding "self-help-sale" [remedySource] "Der vorgesehene Selbsthilfeverkauf ist nach § 373 HGB zulässig"
      (sale.allowed r)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "directions-omitted" "Der Kommittent lässt die fällige Verfügung zum Gut aus. Hinterlegung und angedrohte Versteigerung werden geprüft." omission,
  row "directions-issued" "Der Kommittent hat rechtzeitig über dieses Gut verfügt." complied,
  row "no-duty" "Für dieses Gut musste der Kommittent noch keine Verfügung treffen." noDuty,
  row "duty-disputed" "Die Pflicht zur Verfügung ist streitig." dutyDisputed,
  row "another-lot" "Die unterlassene Verfügung betrifft ein anderes Gut." wrongGoods,
  row "insecure-deposit" "Der vorgesehene Lagerplatz ist nicht sicher." omission (deposit := .no),
  row "auction-unannounced" "Die angekündigte Maßnahme wäre eine Versteigerung ohne vorherige Androhung oder Ausnahmegrund." omission (sale := unannouncedAuction),
  row "urgent-auction" "Bei drohendem Verderb und Gefahr im Verzug kann ohne vorherige Androhung versteigert werden." omission (sale := urgentAuction),
  row "authorised-market-sale" "Ein ermächtigter Handelsmakler soll das Gut zum laufenden Marktpreis freihändig verkaufen." omission (sale := negotiatedSale),
  row "private-sale-without-market-price" "Das freihändig anzubietende Gut hat keinen Börsen- oder Marktpreis." omission (sale := noMarketPrice)
]

end Examples

def package : BGB.Package :=
  ⟨"commission-389","Unterlassene Verfügung des Kommittenten und Verkäuferrechte nach § 389 HGB",Examples.cases⟩

end GermanLegalLean.HGB.Commission389
