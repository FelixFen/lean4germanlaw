import GermanLegalLean.Statutes.HGB.BrokerClosingNote
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerClosingNote
namespace Examples

open BGB.AvoidanceGrounds (Moment Observation)
def status := BrokerStatus.Examples.goods
def sale : SaleTerms := ⟨"Roggen","24 t","4.800 Euro","12. Juni"⟩
def deal : Deal := ⟨status.client,"Mühle Tal","Roggen","Lieferung frei Mühle",some sale⟩
def plain : Deal := { deal with subject := "Güterbeförderung", terms := "Fracht frei Lager", sale := none }
def note : Note := ⟨deal,status.assessment.subject⟩
def concluded : Observation := .occurred ⟨date("2026-06-08"),0⟩
def served : Observation := .occurred ⟨date("2026-06-09"),0⟩
def forwarded : Observation := .occurred ⟨date("2026-06-10"),0⟩
def firstCopy : Copy := ⟨note,deal.left,served,.yes,.yes⟩
def secondCopy : Copy := { firstCopy with toParty := deal.right }
def toLeft : Forwarding := ⟨note,deal.left,deal.right,served,forwarded⟩
def toRight : Forwarding := ⟨note,deal.right,deal.left,served,forwarded⟩
def complete : Review :=
  ⟨status,deal,concluded,⟨.no,.no,.no⟩,.no,[firstCopy,secondCopy],[toLeft,toRight],none⟩
def oneWaiver : Review := { complete with dispensation := ⟨.yes,.no,.no⟩ }
def waived : Review := { complete with dispensation := ⟨.yes,.yes,.no⟩ }
def localRelease : Review := { complete with dispensation := ⟨.no,.no,.yes⟩ }
def retail : Review := { complete with status := { status with goodsInRetailTrade := .yes } }
def notConcluded : Review := { complete with concluded := .absent }
def oneCopy : Review := { complete with copies := [firstCopy] }
def wrongSigner : Review := { complete with copies := [{ firstCopy with note := { note with signedBy := deal.left } },secondCopy] }
def delayOpen : Review := { complete with copies := [{ firstCopy with withoutCulpableDelay := .unknown },secondCopy] }
def late : Review := { complete with copies := [{ firstCopy with withoutCulpableDelay := .no },secondCopy] }
def wrongTerms : Note := { note with contents := { deal with terms := "Abholung ab Hof" } }
def wrongConditions : Review := { complete with copies := [{ firstCopy with note := wrongTerms },secondCopy] }
def wrongPrice : SaleTerms := { sale with price := "5.400 Euro" }
def mispriced : Note := { note with contents := { deal with sale := some wrongPrice } }
def priceDiscrepancy : Review := { complete with copies := [{ firstCopy with note := mispriced },secondCopy] }
def noQuantity : SaleTerms := { sale with quantity := "" }
def incompleteNote : Note := { note with contents := { deal with sale := some noQuantity } }
def missingQuantity : Review := { complete with copies := [{ firstCopy with note := incompleteNote },secondCopy] }
def promptDeal : Review := { complete with immediatePerformanceAgreed := .yes }
def copyOnly : Review := { complete with copies := [{ firstCopy with forSignature := .no },secondCopy] }
def wrongExchange : Review := { complete with forwardings := [{ toLeft with signedByParty := deal.left },toRight] }
def refusal : Refusal := ⟨deal.left,.acceptance,.yes,served,deal.right,forwarded,.yes⟩
def acceptanceRefused : Review := { complete with refusal := some refusal }
def signatureRefused : Review := { complete with refusal := some { refusal with kind := .signature } }
def wrongAddressee : Review := { complete with refusal := some { refusal with notifiedParty := deal.left } }
def delayedMessage : Review := { complete with refusal := some { refusal with notifiedWithoutCulpableDelay := .no } }
def unrelatedRefusal : Review := { complete with refusal := some { refusal with concernsNote := .no } }

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem statutory_duty_and_exemptions_are_distinct_from_actual_delivery :
    complete.deliveredBoth.established ∧ oneWaiver.noteDue.established ∧ waived.noteDue.established false ∧
    localRelease.noteDue.established false ∧ retail.noteDue.established false ∧ notConcluded.noteDue.established false ∧
    oneCopy.deliveredBoth.established false ∧ wrongSigner.deliveredBoth.established false ∧ late.deliveredBoth.established false ∧
    !(delayOpen.deliveredBoth.established || delayOpen.deliveredBoth.established false) := by decide

theorem each_copy_must_record_the_deal_and_all_applicable_sale_particulars :
    complete.recordsAllTerms.established ∧ wrongConditions.recordsAllTerms.established false ∧
    priceDiscrepancy.recordsAllTerms.established false ∧ missingQuantity.recordsAllTerms.established false ∧
    ((Note.mk plain status.assessment.subject).recordsDeal plain).established := by decide

theorem deferred_performance_requires_signatures_and_reciprocal_forwarding :
    complete.submittedForSignatures.established ∧ complete.exchangedSignedNotes.established ∧
    promptDeal.signatureExchangeDue.established false ∧ copyOnly.submittedForSignatures.established false ∧
    wrongExchange.exchangedSignedNotes.established false := by decide

theorem actual_refusal_requires_prompt_notice_to_the_other_party :
    acceptanceRefused.notifiedOtherParty.established ∧ signatureRefused.notifiedOtherParty.established ∧
    complete.refusalNoticeDue.established false ∧ unrelatedRefusal.refusalNoticeDue.established false ∧
    wrongAddressee.notifiedOtherParty.established false ∧ delayedMessage.notifiedOtherParty.established false := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.status.assessment
  ⟨"hgb-broker-closing-note-" ++ id,details,[
    a.finding dutySource [dutySource] "Der Handelsmakler schuldet die Zustellung der Schlußnote" r.noteDue,
    a.finding "signed-delivery" [dutySource,contentSource] "Beide Parteien haben rechtzeitig eine unterzeichnete Schlußnote erhalten" r.deliveredBoth,
    a.finding contentSource [contentSource] "Die für die Parteien bestimmten Ausfertigungen geben die vorgeschriebenen Angaben wieder" r.recordsAllTerms,
    a.finding signatureSource [signatureSource] "Die vorgesehenen Ausfertigungen wurden beiden Parteien zur Unterschrift zugestellt" r.submittedForSignatures,
    a.finding "mutual-forwarding" [signatureSource] "Jeder Partei wurde die von der anderen unterzeichnete Schlußnote übersandt" r.exchangedSignedNotes,
    a.finding refusalSource [refusalSource] "Der Makler muss der anderen Partei die Verweigerung anzeigen" r.refusalNoticeDue,
    a.finding "notice-to-other-party" [refusalSource] "Die andere Partei wurde unverzüglich von der Verweigerung unterrichtet" r.notifiedOtherParty],
    a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "ordinary-sale" "Beim Warenverkauf mit späterer Erfüllung werden vollständige Schlußnoten zugestellt, unterzeichnet und ausgetauscht." complete,
  row "single-waiver" "Nur eine Partei hat einen Erlass der Schlußnoten für beide Parteien erklärt." oneWaiver,
  row "joint-waiver" "Beide Parteien erlassen dem Makler die Schlußnotenpflicht." waived,
  row "trade-usage" "Für diese Warengattung entbindet der einschlägige Ortsgebrauch von der Schlußnote." localRelease,
  row "retail" "Der Makler vermittelt ein Warengeschäft im Kleinverkehr." retail,
  row "not-concluded" "Die Verhandlungen haben noch zu keinem Geschäftsabschluss geführt." notConcluded,
  row "one-copy" "Es gibt nur eine an den Auftraggeber zugestellte Ausfertigung." oneCopy,
  row "wrong-signature" "Die an eine Partei geschickte Ausfertigung trägt statt der Maklerunterschrift deren eigenen Namen." wrongSigner,
  row "delay-unknown" "Ob eine Partei ihre Ausfertigung ohne schuldhaftes Zögern erhielt, ist offen." delayOpen,
  row "late-service" "Eine der Ausfertigungen wurde schuldhaft verzögert zugestellt." late,
  row "wrong-conditions" "Die Ausfertigung enthält eine andere Lieferbedingung als vereinbart." wrongConditions,
  row "wrong-price" "In der Schlußnote steht ein abweichender Kaufpreis." priceDiscrepancy,
  row "missing-quantity" "Die Schlußnote lässt beim Warenkauf die Menge aus." missingQuantity,
  row "immediate" "Die Parteien sollen das Geschäft sofort erfüllen." promptDeal,
  row "informational-copy" "Eine der Ausfertigungen wird lediglich zur Information versandt." copyOnly,
  row "wrong-countersignature" "Die unterschriebene Note geht an ihren eigenen Unterzeichner zurück." wrongExchange,
  row "acceptance-refused" "Eine Partei verweigert die Annahme der Schlußnote. Der Makler unterrichtet unverzüglich die andere Partei." acceptanceRefused,
  row "signature-refused" "Eine Partei verweigert die Unterschrift. Der Makler unterrichtet unverzüglich die andere Partei." signatureRefused,
  row "wrong-recipient" "Die Nachricht über die Verweigerung geht an die verweigernde Partei zurück." wrongAddressee,
  row "delayed-notice" "Der Makler verzögert die Nachricht über die Verweigerung schuldhaft." delayedMessage,
  row "unrelated-refusal" "Die erklärte Ablehnung bezieht sich auf ein anderes Schriftstück." unrelatedRefusal
]
end Examples

def package : BGB.Package :=
  ⟨"broker-closing-note","Zustellung, Inhalt und Austausch der Schlußnote nach § 94 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerClosingNote
