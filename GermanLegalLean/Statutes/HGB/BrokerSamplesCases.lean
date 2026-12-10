import GermanLegalLean.Statutes.HGB.BrokerSamples
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerSamples
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)
def status := BrokerStatus.Examples.goods
def beforeSale : Observation := .occurred ⟨date("2026-06-03"),0⟩
def sale : Observation := .occurred ⟨date("2026-06-04"),0⟩
def later : Observation := .occurred ⟨date("2026-06-08"),0⟩
def receipt : Receipt := ⟨"Probe 27","Verkauf 15",status.assessment.subject,beforeSale⟩
def mark : Mark := ⟨"Probe 27","R-27/15",.yes,sale⟩
def pending : Review := ⟨status,"Verkauf 15",sale,.yes,"Probe 27",receipt,⟨.no,.no,.no⟩,
  ⟨"Verkauf 15",.absent,.no⟩,⟨"Verkauf 15",.absent,.no⟩,.yes,some mark⟩
def noSale : Review := { pending with soldByItsIntermediation := .absent }
def notBySample : Review := { pending with soldBySample := .no }
def noHandover : Review := { pending with receipt := { receipt with handedOver := .absent } }
def wrongSample : Review := { pending with receipt := { receipt with sampleId := "Probe 28" } }
def afterSale : Review := { pending with receipt := { receipt with handedOver := later } }
def retail : Review := { pending with status := { status with goodsInRetailTrade := .yes } }
def waiver : Review := { pending with dispensation := ⟨.yes,.yes,.no⟩ }
def localRelease : Review := { pending with dispensation := ⟨.no,.no,.yes⟩ }
def accepted : Review := { pending with acceptance := ⟨pending.saleId,later,.no⟩ }
def objected : Review := { pending with acceptance := ⟨pending.saleId,later,.yes⟩ }
def objectionOpen : Review := { pending with acceptance := ⟨pending.saleId,later,.unknown⟩ }
def otherSaleAccepted : Review := { pending with acceptance := ⟨"Verkauf 16",later,.no⟩ }
def settled : Review := { objected with otherSettlement := ⟨pending.saleId,later,.yes⟩ }
def futureSettlement : Review := { pending with otherSettlement := ⟨pending.saleId,.occurred ⟨date("2026-06-16"),0⟩,.yes⟩ }
def lost : Review := { pending with sampleInCustody := .no }
def unmarked : Review := { pending with mark := none }
def wrongMark : Review := { pending with mark := some { mark with sampleId := "Probe 28" } }
def nondescript : Review := { pending with mark := some { mark with identifiesThisSample := .no } }
def markOpen : Review := { pending with mark := some { mark with identifiesThisSample := .unknown } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem custody_requires_a_brokered_sample_sale_handover_and_no_release :
    pending.custodyDue.established ∧ afterSale.custodyDue.established ∧ retail.custodyDue.established ∧
    noSale.custodyDue.established false ∧ notBySample.custodyDue.established false ∧
    noHandover.custodyDue.established false ∧ wrongSample.custodyDue.established false ∧
    waiver.custodyDue.established false ∧ localRelease.custodyDue.established false := by decide

theorem only_unobjected_acceptance_or_other_resolution_ends_custody :
    accepted.custodyDue.established false ∧ objected.custodyDue.established ∧
    otherSaleAccepted.custodyDue.established ∧ settled.custodyDue.established false ∧
    futureSettlement.custodyDue.established ∧ lost.custodyDue.established ∧ lost.custodyAtReview.established false ∧
    !(objectionOpen.custodyDue.established || objectionOpen.custodyDue.established false) := by decide

theorem retained_sample_needs_a_mark_identifying_that_sample :
    pending.identifiablyMarked.established ∧ unmarked.custodyAtReview.established ∧ unmarked.identifiablyMarked.established false ∧
    wrongMark.identifiablyMarked.established false ∧ nondescript.identifiablyMarked.established false ∧
    !(markOpen.identifiablyMarked.established || markOpen.identifiablyMarked.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-samples-" ++ id,details,[
    a.finding custodySource [custodySource] "Die konkrete Probe ist zum Prüfzeitpunkt aufzubewahren" r.custodyDue,
    a.finding "in-custody" [custodySource] "Der Makler bewahrt die aufbewahrungspflichtige Probe auf" r.custodyAtReview,
    a.finding markingSource [markingSource] "Die aufzubewahrende Probe ist durch ein ihr zuordenbares Zeichen kenntlich gemacht" r.identifiablyMarked],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "pending" "Der Makler verwahrt die vor dem Verkauf übergebene, gekennzeichnete Probe." pending,
  row "handover-after-sale" "Der Makler erhält die Probe erst nach Abschluss des noch unerledigten Geschäfts." afterSale,
  row "retail" "Die im Kleinverkehr nach Probe verkaufte Ware ist noch nicht angenommen." retail,
  row "no-sale" "Die Verhandlungen haben nicht zum Verkauf geführt." noSale,
  row "not-by-sample" "Eine vorhandene Probe hat beim vermittelten Verkauf nicht als Verkaufsprobe gedient." notBySample,
  row "no-handover" "Die Verkaufsprobe ist beim Verkäufer verblieben." noHandover,
  row "other-sample" "Dem Makler wurde eine andere Probe übergeben." wrongSample,
  row "joint-release" "Die Parteien erlassen dem Makler die Aufbewahrung." waiver,
  row "usage-release" "Ein für die Gattung einschlägiger Ortsgebrauch entbindet von der Aufbewahrung." localRelease,
  row "accepted-unconditionally" "Die Ware wurde ohne Einwendung gegen ihre Beschaffenheit angenommen." accepted,
  row "quality-objection" "Der Käufer nimmt die Ware unter Einwendung gegen ihre Beschaffenheit an." objected,
  row "objection-open" "Ob bei Annahme Einwendungen gegen die Beschaffenheit erhoben wurden, ist ungeklärt." objectionOpen,
  row "acceptance-of-other-sale" "Eine vorbehaltlose Annahme betrifft die Ware aus einem anderen Verkauf." otherSaleAccepted,
  row "otherwise-settled" "Das Geschäft erledigt sich nach einem Qualitätseinwand durch einverständliche Aufhebung." settled,
  row "future-settlement" "Die anderweitige Erledigung liegt erst nach dem Stichtag." futureSettlement,
  row "lost" "Die weiter aufzubewahrende Probe ist verloren gegangen." lost,
  row "unmarked" "Die vorhandene Probe trägt kein Zeichen." unmarked,
  row "wrong-mark" "Der Makler kennzeichnet eine andere Probe." wrongMark,
  row "insufficient-mark" "Das Zeichen ermöglicht keine Zuordnung der Probe." nondescript,
  row "meaning-open" "Ob das Zeichen die Probe kenntlich macht, ist streitig." markOpen
]
end Examples

def package : BGB.Package :=
  ⟨"broker-samples","Aufbewahrung und Kennzeichnung von Verkaufsproben nach § 96 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerSamples
