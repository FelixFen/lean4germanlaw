import GermanLegalLean.Statutes.HGB.CommercialGenericQuality
import GermanLegalLean.Statutes.HGB.CommercialTransactionEffectsCases

namespace GermanLegalLean.HGB.CommercialGenericQuality
namespace Examples

open CommercialTransactionEffects.Examples (unilateral)

def generic : Review := ⟨unilateral,.first,.byGenus "Speisehafer",.yes,.no⟩
def consumerDebtor : Review := { generic with debtor := .second }
def specificItem : Review := { generic with subject := .individuallyIdentified }
def service : Review := { generic with subject := .service }
def specialQualityAgreed : Review := { generic with moreSpecificTermsGovern := .yes }
def classificationOpen : Review := { generic with subject := .unresolved }
def noObligation : Review := { generic with goodsObligationExists := .no }

def satisfactory : OfferedGoods := ⟨unilateral.deal.id,"Speisehafer",.yes,.yes,.yes⟩
def wrongGenus : OfferedGoods := { satisfactory with genus := "Speisegerste" }
def unsuitableKind : OfferedGoods := { satisfactory with meetsAverageKind := .no }
def inadequateQuality : OfferedGoods := { satisfactory with meetsAverageQuality := .no }
def doesNotTrade : OfferedGoods := { satisfactory with inRelevantTrade := .no }
def qualityDisputed : OfferedGoods := { satisfactory with meetsAverageQuality := .disputed }
def wrongOffer : OfferedGoods := { satisfactory with dealId := "Vertrag B" }

set_option maxHeartbeats 600000

theorem standard_targets_commercial_debtor_of_generic_goods :
    generic.standardApplies.established ∧ consumerDebtor.standardApplies.established false ∧
    specificItem.standardApplies.established false ∧ service.standardApplies.established false ∧
    specialQualityAgreed.standardApplies.established false ∧ noObligation.standardApplies.established false ∧
    !(classificationOpen.standardApplies.established || classificationOpen.standardApplies.established false) := by decide

theorem offer_must_match_deal_and_genus_and_meet_each_commercial_criterion :
    (generic.offeredGoodsMeetStandard satisfactory).established ∧
    (generic.offeredGoodsMeetStandard wrongOffer).established false ∧
    (generic.offeredGoodsMeetStandard wrongGenus).established false ∧
    (generic.offeredGoodsMeetStandard unsuitableKind).established false ∧
    (generic.offeredGoodsMeetStandard inadequateQuality).established false ∧
    (generic.offeredGoodsMeetStandard doesNotTrade).established false ∧
    !((generic.offeredGoodsMeetStandard qualityDisputed).established ||
      (generic.offeredGoodsMeetStandard qualityDisputed).established false) := by decide

private def row (id details : String) (r : Review) (o : OfferedGoods := satisfactory) : BGB.PackageCase :=
  let a := r.transaction.deal.assessment
  ⟨"hgb-commercial-generic-quality-" ++ id,details,[
    a.finding standardSource [standardSource] "Die Schuld richtet sich auf Handelsgut mittlerer Art und Güte"
      r.standardApplies,
    a.finding "matches-commercial-average" [standardSource] "Die angebotene Ware entspricht dem handelsrechtlichen Maßstab"
      (r.offeredGoodsMeetStandard o)],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "average" "Der kaufmännische Schuldner bietet Handelsgut der geschuldeten Gattung mittlerer Art und Güte an." generic,
  row "wrong-deal" "Das identische Warenangebot gehört zu einem anderen Vertrag." generic wrongOffer,
  row "wrong-genus" "Die angebotene Ware gehört zu einer anderen Gattung." generic wrongGenus,
  row "wrong-kind" "Die Ware entspricht der geschuldeten Gattung und Güte, verfehlt aber den Maßstab mittlerer Art." generic unsuitableKind,
  row "low-quality" "Das Handelsgut unterschreitet die mittlere Güte." generic inadequateQuality,
  row "noncommercial-stock" "Die angebotene Ware ist in den einschlägigen Verkehrskreisen kein Handelsgut." generic doesNotTrade,
  row "individual-item" "Der Vertrag betrifft eine individuell bestimmte Sache." specificItem,
  row "service" "Der Schuldner schuldet eine Dienstleistung." service,
  row "other-standard" "Für die Art und Güte gilt eine vorrangige konkrete Vereinbarung." specialQualityAgreed,
  row "customer-debtor" "Der Schuldner ist kein Kaufmann. Nur der Gläubiger handelt kaufmännisch." consumerDebtor,
  row "no-current-obligation" "Die kaufmännische Partei schuldet die Ware aus diesem Geschäft nachweislich nicht." noObligation,
  row "classification-open" "Es ist ungeklärt, ob die Leistung ausschließlich der Gattung nach bestimmt ist." classificationOpen,
  row "quality-disputed" "Die Parteien streiten, ob das angebotene Handelsgut den Maßstab mittlerer Güte erreicht." generic qualityDisputed
]

end Examples

def package : BGB.Package :=
  ⟨"commercial-generic-quality","Handelsgut mittlerer Art und Güte bei Gattungsschulden nach § 360 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialGenericQuality
