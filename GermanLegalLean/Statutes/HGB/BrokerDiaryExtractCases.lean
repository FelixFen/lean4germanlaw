import GermanLegalLean.Statutes.HGB.BrokerDiaryExtract
import GermanLegalLean.Statutes.HGB.BrokerStatusCases

namespace GermanLegalLean.HGB.BrokerDiaryExtract
namespace Examples

open BGB.AvoidanceGrounds (Moment)

def broker := BrokerStatus.Examples.goods
def concluded : Moment := ⟨date("2026-03-01"),30000⟩
def demand : Moment := ⟨date("2026-06-10"),32000⟩
def delivery : Moment := ⟨date("2026-06-11"),29000⟩
def first := broker.client
def second := "Nordhandel AG"
def request : Request := ⟨broker,"Kauf 7",first,second,.yes,.occurred concluded,first,broker.assessment.subject,.occurred demand⟩
def entry : BrokerDiary.Entry := {
  transactionId := request.transactionId, broker := broker.assessment.subject, firstParty := first,
  secondParty := second, closedAt := concluded, enteredAt := concluded, terms := [("Menge","7 Kisten"),("Zoll","ab Werk")] }
def laterEntry : BrokerDiary.Entry :=
  { entry with enteredAt := demand, terms := [("Liefertag","15. März")] }
def foreignEntry : BrokerDiary.Entry := { entry with transactionId := "Kauf 8" }
def futureEntry : BrokerDiary.Entry := { entry with enteredAt := ⟨date("2026-06-12"),0⟩ }
def extract : Extract :=
  ⟨broker.assessment.subject,request.transactionId,first,.occurred delivery,broker.assessment.subject,.yes,
    [ExtractLine.ofEntry laterEntry,ExtractLine.ofEntry entry]⟩
def valid : Review := ⟨request,[entry,laterEntry,foreignEntry,futureEntry],.yes,extract⟩
def otherParty : Review :=
  { valid with request := { request with requester := second }, extract := { extract with recipient := second } }
def stranger : Review := { valid with request := { request with requester := "Dritter" } }
def noDemand : Review := { valid with request := { request with demanded := .absent } }
def unknownDemand : Review := { valid with request := { request with demanded := .unknown } }
def wrongBroker : Review := { valid with request := { request with addressedBroker := "Maklerin West" } }
def wrongRecipient : Review := { valid with extract := { extract with recipient := second } }
def missingLine : Review := { valid with extract := { extract with lines := [ExtractLine.ofEntry entry] } }
def sameCountWrongContent : Review := { valid with extract := { extract with lines := [ExtractLine.ofEntry entry,ExtractLine.ofEntry entry] } }
def inventedPrice := ExtractLine.ofEntry { entry with terms := [("Preis","500 EUR")] }
def inventedAddition : Review := { valid with extract := { extract with lines := inventedPrice :: extract.lines } }
def foreignAddition : Review := { valid with extract := { extract with lines := ExtractLine.ofEntry foreignEntry :: extract.lines } }
def repeatedAddition : Review := { valid with extract := { extract with lines := ExtractLine.ofEntry entry :: extract.lines } }
def genuineRepeat : Review := { repeatedAddition with diary := entry :: valid.diary }
def partialSource : Review := { inventedAddition with diaryEvidenceComplete := .no }
def unsigned : Review := { valid with extract := { extract with signer := "" } }
def disputedSignature : Review := { valid with extract := { extract with authenticSignature := .disputed } }
def unknownDiary : Review := { valid with diaryEvidenceComplete := .unknown }
def insurance : Review := { valid with request := { request with status := { broker with object := .insurance } } }

set_option maxHeartbeats 600000

theorem each_party_can_demand_its_own_extract_without_transaction_deadline :
    valid.request.entitled.established ∧ otherParty.request.entitled.established ∧
    stranger.request.entitled.established false ∧ noDemand.request.entitled.established false ∧
    wrongBroker.request.entitled.established false ∧ insurance.request.entitled.established false ∧
    !(unknownDemand.request.entitled.established || unknownDemand.request.entitled.established false) := by decide

theorem broker_signature_and_delivery_are_independent_requirements :
    valid.signed.established ∧ unsigned.complete.established ∧ unsigned.signed.established false ∧
    wrongRecipient.provided.established false ∧
    !(disputedSignature.signed.established || disputedSignature.signed.established false) := by decide

theorem extract_preserves_all_entries_and_their_content_at_time_of_issue :
    valid.fulfilled.established ∧ otherParty.fulfilled.established ∧ missingLine.complete.established false ∧
    sameCountWrongContent.complete.established false ∧ missingLine.signed.established ∧
    !(unknownDiary.complete.established || unknownDiary.complete.established false) := by decide

theorem each_reported_diary_line_has_one_matching_entry :
    inventedAddition.fulfilled.established false ∧ foreignAddition.complete.established false ∧
    repeatedAddition.complete.established false ∧ genuineRepeat.complete.established ∧
    !(partialSource.complete.established || partialSource.complete.established false) := by decide

private def row (id details : String) (r : Review) : BGB.PackageCase :=
  let a := r.request.status.assessment
  ⟨"hgb-broker-diary-extract-" ++ id,details,[
    a.finding requestSource [requestSource] "Die verlangende Partei hat Anspruch auf einen Auszug zum Geschäft" r.request.entitled,
    a.finding signatureSource [signatureSource] "Der erteilte Auszug trägt die Unterschrift des Maklers" r.signed,
    a.finding completeSource [completeSource] "Der Auszug gibt sämtliche Eintragungen zum Geschäft wieder" r.complete,
    a.finding "fulfilled" [requestSource,signatureSource,completeSource] "Die Auszugspflicht wurde erfüllt" r.fulfilled
  ],a.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "complete" "Die erste Partei verlangt Monate nach Abschluss den Auszug. Er enthält alle einschlägigen Eintragungen." valid,
  row "other-party" "Die andere Partei verlangt und erhält selbst einen Auszug." otherParty,
  row "outsider" "Ein am Geschäft unbeteiligter Dritter verlangt einen Auszug." stranger,
  row "no-demand" "Eine Partei verlangt keinen Auszug." noDemand,
  row "request-unresolved" "Der Zugang des Verlangens ist ungeklärt." unknownDemand,
  row "other-broker" "Die Anfrage richtet sich an ein anderes Maklerhaus." wrongBroker,
  row "wrong-recipient" "Die Übergabe erfolgt an die andere Partei als diejenige, die den Auszug verlangt hat." wrongRecipient,
  row "unsigned" "Das zutreffende Dokument trägt keine Maklerunterschrift." unsigned,
  row "signature-disputed" "Die Echtheit der Unterschrift ist streitig." disputedSignature,
  row "missing-line" "Die ergänzende Tagebucheintragung zum Liefertag fehlt." missingLine,
  row "changed-content" "Eine Verdoppelung der ersten Eintragung ersetzt die ergänzte Lieferabrede." sameCountWrongContent,
  row "invented-price" "Zusätzlich zu sämtlichen echten Einträgen weist der Auszug einen erfundenen Preis als Tagebucheintrag aus." inventedAddition,
  row "unrelated-entry" "Eine zusätzliche Zeile stammt aus einem anderen Geschäft desselben Maklers." foreignAddition,
  row "spurious-duplicate" "Der Auszug weist eine einzige Tagebucheintragung zweimal aus." repeatedAddition,
  row "genuine-repeat" "Zwei gleichlautende Einträge stehen tatsächlich im Tagebuch und werden beide im Auszug wiedergegeben." genuineRepeat,
  row "partial-source" "Die vorgelegten Tagebuchunterlagen sind lückenhaft. Ob eine zusätzliche Preiszeile darin belegt war, bleibt offen." partialSource,
  row "diary-open" "Die Vollständigkeit des zugrunde gelegten Tagebuchbestands ist ungeklärt." unknownDiary,
  row "insurance" "Der Auftrag bezog sich auf die Vermittlung eines Versicherungsvertrags." insurance
]

end Examples

def package : BGB.Package :=
  ⟨"broker-diary-extract","Auszug aus dem Tagebuch nach § 101 HGB",Examples.cases⟩

end GermanLegalLean.HGB.BrokerDiaryExtract
