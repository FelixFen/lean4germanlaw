import GermanLegalLean.Statutes.HGB.WarehouseReceiptDelivery
import GermanLegalLean.Statutes.HGB.WarehouseReceiptEffectCases

namespace GermanLegalLean.HGB.WarehouseReceiptDelivery
namespace Examples

def holder := WarehouseReceiptEffect.Examples.orderChain
def regular : Request := ⟨holder,20,20,.yes,.no,.no⟩
def partialRequest : Request := { regular with requestedUnits := 7 }
def overrequest : Request := { regular with requestedUnits := 21 }
def knownNonowner : Request := { regular with recipientEntitled := .no, keeperKnowsRecipientNotEntitled := .yes }
def negligence : Request := { regular with recipientEntitled := .no, keeperGrosslyNegligentlyUnaware := .yes }
def uncertainAuthority : Request := { knownNonowner with keeperKnowsRecipientNotEntitled := .unknown }
def nonownerUnknown : Request := { regular with recipientEntitled := .no }
def noHolder : Request := { regular with holder := WarehouseReceiptEffect.Examples.lostTitle }
def surrender : Surrender := ⟨"L-815",.yes,.yes⟩
def missingSurrender : Surrender := { surrender with returned := .no, certifiesDelivery := .no }
def uncertified : Surrender := { surrender with certifiesDelivery := .no }
def wrongReceipt : Surrender := { surrender with receiptId := "L-816" }
def deduction : Deduction := ⟨"L-815",7,.yes,.yes⟩
def wrongQuantity : Deduction := { deduction with deductedUnits := 6 }
def unsigned : Deduction := { deduction with signedByKeeper := .no }
def missingDeduction : Deduction := { deduction with entered := .no, signedByKeeper := .no }
def loss : Loss :=
  ⟨regular,missingSurrender,deduction,.occurred ⟨date("2026-07-07"),0⟩,"Anna",.yes,some 10000,.yes⟩
def partialLoss : Loss := { loss with request := partialRequest, deduction := missingDeduction }
def timelySurrender : Loss := { loss with surrender := surrender }
def remoteLoss : Loss := { loss with lossFromOmittedSurrenderOrEntry := .no }
def possibleLoss : Loss := { loss with causedDamageCents := none }

theorem demand_requires_formal_legitimation_and_existing_quantity :
    regular.mayDemand.established ∧ partialRequest.mayDemand.established ∧ noHolder.mayDemand.established false ∧
    overrequest.mayDemand.established false := by decide

theorem full_delivery_requires_return_and_certification_of_the_same_receipt :
    (surrender.permitsFullDelivery regular).established ∧
    (missingSurrender.permitsFullDelivery regular).established false ∧
    (uncertified.permitsFullDelivery regular).established false ∧
    (wrongReceipt.permitsFullDelivery regular).established false ∧
    (surrender.permitsFullDelivery partialRequest).established false := by decide

theorem no_authentication_duty_but_known_or_grossly_negligent_nonentitlement_bars :
    regular.noAuthenticityCheckObligation.established ∧
    ({ regular with holder := WarehouseReceiptEffect.Examples.bearer }).noAuthenticityCheckObligation.established false ∧
    knownNonowner.deliveryBarred.established ∧ negligence.deliveryBarred.established ∧
    nonownerUnknown.deliveryBarred.established false ∧
    (surrender.permitsFullDelivery nonownerUnknown).established ∧
    (surrender.permitsFullDelivery knownNonowner).established false ∧
    !(uncertainAuthority.deliveryBarred.established || uncertainAuthority.deliveryBarred.established false) := by decide

theorem part_delivery_needs_a_correct_and_signed_entry :
    (deduction.recorded partialRequest).established ∧
    (deduction.keeperSigned partialRequest).established ∧
    (deduction.permitsPartialDelivery partialRequest).established ∧
    (wrongQuantity.recorded partialRequest).established false ∧
    (unsigned.recorded partialRequest).established ∧ (unsigned.keeperSigned partialRequest).established false ∧
    (missingDeduction.recorded partialRequest).established false := by decide

theorem omitted_surrender_or_entry_must_have_caused_damage_to_entitled_party :
    loss.keeperLiable.established ∧ partialLoss.keeperLiable.established ∧
    timelySurrender.keeperLiable.established false ∧ remoteLoss.keeperLiable.established false ∧
    ({ loss with injuredPartyEntitled := .no }).keeperLiable.established false ∧
    !(possibleLoss.keeperLiable.established || possibleLoss.keeperLiable.established false) := by decide

def row (id details : String) (r : Request := regular)
    (s : Surrender := surrender) (d : Deduction := deduction) (l : Loss := timelySurrender) : BGB.PackageCase :=
  let a := r.holder.receipt.issue.assessment
  ⟨"hgb-warehouse-receipt-delivery-" ++ id,details,[
    a.finding demandSource [demandSource] "Die formell legitimierte Person kann die begehrte Menge verlangen" r.mayDemand,
    a.finding returnSource [returnSource] "Die vollständige Auslieferung kann gegen Rückgabe des bescheinigten Lagerscheins erfolgen"
      (s.permitsFullDelivery r),
    a.finding noExaminationSource [noExaminationSource] "Der Lagerhalter muss die Echtheit der Indossamente nicht prüfen"
      r.noAuthenticityCheckObligation,
    a.finding refusalSource [refusalSource] "Die Auslieferung an den formell legitimierten Besitzer ist untersagt"
      r.deliveryBarred,
    a.finding partialSource [partialSource] "Die richtige Teilmenge ist auf dem Lagerschein abzuschreiben und abgeschrieben"
      (.all [r.holder.receipt.scope,r.partial,d.recorded r]),
    a.finding signatureSource [signatureSource] "Der Lagerhalter hat den Abschreibungsvermerk unterschrieben"
      (d.keeperSigned r),
    a.finding liabilitySource [liabilitySource] "Der Lagerhalter haftet für den kausalen Schaden des materiell Berechtigten"
      l.keeperLiable],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "full-surrender" "Eine formell legitimierte Person erhält gegen Rückgabe des mit der Auslieferungsbescheinigung versehenen Lagerscheins das gesamte Restgut.",
  row "no-surrender" "Die formell legitimierte Person verlangt die gesamte Restmenge ohne Rückgabe des Lagerscheins." (s := missingSurrender),
  row "not-certified" "Das richtige Dokument wird zurückgegeben, enthält jedoch keine Auslieferungsbescheinigung." (s := uncertified),
  row "different-surrendered-receipt" "Für die vollständige Auslieferung legt der Besitzer einen anderen Lagerschein vor." (s := wrongReceipt),
  row "excessive-request" "Der Besitzer verlangt mehr als die unter diesem Lagerschein geschuldete Restmenge." (r := overrequest),
  row "holder-lost-document" "Die Legitimationsurkunde befindet sich nicht mehr im Besitz der antragstellenden Person." (r := noHolder),
  row "known-nonentitlement" "Die Empfangsperson ist formell legitimiert. Dem Lagerhalter ist ihre fehlende materielle Berechtigung bekannt." (r := knownNonowner),
  row "grossly-negligent-unawareness" "Der Lagerhalter verkennt die fehlende materielle Berechtigung aus grober Fahrlässigkeit." (r := negligence),
  row "knowledge-unresolved" "Ob der Lagerhalter von der nachgewiesenen Nichtberechtigung wusste, ist offen." (r := uncertainAuthority),
  row "nonentitlement-undetectable" "Der Lagerhalter konnte die fehlende materielle Berechtigung ohne grobe Fahrlässigkeit nicht erkennen." (r := nonownerUnknown),
  row "partial-entry" "Bei Auslieferung von sieben der zwanzig Einheiten wird die Teilmenge auf der Urkunde vermerkt und unterschrieben." (r := partialRequest),
  row "incorrect-partial-entry" "Der Abschreibungsvermerk erfasst sechs statt der gelieferten sieben Einheiten." (r := partialRequest) (d := wrongQuantity),
  row "unsigned-partial-entry" "Der Lagerhalter vermerkt sieben ausgelieferte Einheiten, unterschreibt den Vermerk aber nicht." (r := partialRequest) (d := unsigned),
  row "liability-without-surrender" "Die Auslieferung des gesamten Restguts ohne Rückgabe der Urkunde schädigt deren Berechtigte." (l := loss),
  row "liability-without-deduction" "Die Auslieferung einer Teilmenge ohne Abschreibung auf der Urkunde schädigt deren Berechtigte." (r := partialRequest) (d := missingDeduction) (l := partialLoss),
  row "damage-unrelated" "Die behauptete Ersatzposition beruht nicht auf der unterbliebenen Rückgabe der Urkunde." (l := remoteLoss),
  row "damage-open" "Die Rückgabe wurde versäumt. Ob hierdurch ein Schaden entstand, ist ungeklärt." (l := possibleLoss)
]

end Examples

def package : BGB.Package :=
  ⟨"warehouse-receipt-delivery","Auslieferungsverlangen, Rückgabe, Teilabschreibung und Haftung nach § 475e HGB",Examples.cases⟩

end GermanLegalLean.HGB.WarehouseReceiptDelivery
