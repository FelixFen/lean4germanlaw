import GermanLegalLean.Statutes.HGB.CommercialOrderInstrument

namespace GermanLegalLean.HGB.CommercialOrderInstrument
namespace Examples

def assess : CompanyRegister.Assessment := ⟨"order-17",⟨date("2026-03-10"),0⟩,.yes⟩
def direction : Instrument := ⟨assess,.direction,.yes,.yes,.no,.money,.no,.physical⟩
def undertaking : Instrument := { direction with kind := .undertaking, issuerMerchant := .yes, addresseeMerchant := .no }
def shippingDocument : Instrument := ⟨assess,.billOfLading,.yes,.unknown,.unknown,.unresolved,.unknown,.physical⟩
def conditional := { direction with dependsOnCounterperformance := .yes }
def nonfungible := { direction with subject := .nonfungible }
def nonmerchantAddressee := { direction with addresseeMerchant := .no, issuerMerchant := .yes }
def nonmerchantIssuer := { undertaking with issuerMerchant := .no, addresseeMerchant := .yes }
def uncertainInstrument := { direction with kind := .unresolved }

theorem payment_directions_and_undertakings_require_the_correct_merchant_role :
    direction.directionTransferable.established ∧ undertaking.undertakingTransferable.established ∧
    nonmerchantAddressee.directionTransferable.established false ∧ nonmerchantIssuer.undertakingTransferable.established false ∧
    conditional.directionTransferable.established false ∧ nonfungible.directionTransferable.established false := by decide

theorem only_listed_documents_to_order_use_the_special_route :
    shippingDocument.specifiedDocumentTransferable.established ∧
    ({ shippingDocument with kind := .consignmentBill }.specifiedDocumentTransferable).established ∧
    ({ shippingDocument with kind := .warehouseWarrant }.specifiedDocumentTransferable).established ∧
    ({ shippingDocument with kind := .transportInsurancePolicy }.specifiedDocumentTransferable).established ∧
    ({ shippingDocument with kind := .other }.transferable).established false ∧
    ({ shippingDocument with toOrder := .no }.transferable).established false := by decide

private def row (id text : String) (i : Instrument) : BGB.PackageCase :=
  let check := i.assessment
  ⟨"hgb-commercial-order-instrument-" ++ id,text,[
    check.finding directionSource [directionSource] "Die Anweisung kann durch Indossament übertragen werden"
      i.directionTransferable,
    check.finding promiseSource [promiseSource] "Der Verpflichtungsschein kann durch Indossament übertragen werden"
      i.undertakingTransferable,
    check.finding documentSource [documentSource] "Die bezeichnete Urkunde kann durch Indossament übertragen werden"
      i.specifiedDocumentTransferable],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "direction" "Die unbedingte Geldanweisung an Order lautet auf einen Kaufmann." direction,
  row "promissory-note" "Ein Kaufmann stellt einen Verpflichtungsschein über Wertpapiere an Order aus."
    { undertaking with subject := .securities },
  row "fungible-goods" "Die unbedingte Anweisung betrifft andere vertretbare Sachen." { direction with subject := .otherFungible },
  row "conditional" "Die Anweisung macht die Leistung von einer Gegenleistung abhängig." conditional,
  row "condition-open" "Beim Verpflichtungsschein steht der Gegenleistungsvorbehalt noch nicht fest."
    { undertaking with dependsOnCounterperformance := .unknown },
  row "nonfungible" "Die Anweisung betrifft einen einzeln bestimmten und nicht vertretbaren Gegenstand." nonfungible,
  row "wrong-addressee" "Die Anweisung ist auf einen Nichtkaufmann ausgestellt." nonmerchantAddressee,
  row "wrong-issuer" "Der Aussteller des Verpflichtungsscheins ist kein Kaufmann." nonmerchantIssuer,
  row "bill-of-lading" "Ein Konnossement lautet an Order." shippingDocument,
  row "consignment-bill" "Ein Ladeschein lautet an Order." { shippingDocument with kind := .consignmentBill },
  row "warehouse-warrant" "Ein Lagerschein lautet an Order." { shippingDocument with kind := .warehouseWarrant },
  row "insurance" "Eine Transportversicherungspolice lautet an Order." { shippingDocument with kind := .transportInsurancePolicy },
  row "electronic-equivalence-missing" "Der Ladeschein lautet an Order. Die elektronische Aufzeichnung ist der Urkunde nicht gleichgestellt."
    { shippingDocument with kind := .consignmentBill, medium := .electronic .bottom },
  row "no-order" "Der Ladeschein enthält keine Orderklausel." { shippingDocument with kind := .consignmentBill, toOrder := .no },
  row "order-open" "Die Orderklausel des Konnossements ist ungeklärt." { shippingDocument with toOrder := .unknown },
  row "other" "Eine nicht in § 363 genannte Urkunde lautet an Order." { shippingDocument with kind := .other },
  row "instrument-open" "Die Art der Urkunde ist ungeklärt." uncertainInstrument
]
end Examples

def package : BGB.Package :=
  ⟨"commercial-order-instrument","Übertragbare Orderpapiere nach § 363 HGB",Examples.cases⟩

end GermanLegalLean.HGB.CommercialOrderInstrument
