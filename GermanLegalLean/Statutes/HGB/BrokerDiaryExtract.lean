import GermanLegalLean.Statutes.HGB.BrokerDiary

namespace GermanLegalLean.HGB.BrokerDiaryExtract

open BGB.AvoidanceGrounds (Moment Observation)

abbrev requestSource := "hgb.101.1.extract-on-each-partys-demand"
abbrev signatureSource := "hgb.101.1.extract-signed-by-the-broker"
abbrev completeSource := "hgb.101.1.all-recorded-content-for-the-transaction"

structure Request where
  status : BrokerStatus.Review
  transactionId : String
  firstParty : String
  secondParty : String
  brokerMediated : Evidence
  concluded : Observation
  requester : String
  addressedBroker : String
  demanded : Observation
  deriving Repr

def Request.entitled (r : Request) : Guard := .all [
  r.status.hasBrokerStatus, .deny r.status.retailGoods, .deny r.status.insuranceOrSavings,
  .check "Das Geschäft, sein Makler und seine beiden Vertragsparteien sind bestimmt"
    (!r.transactionId.isEmpty && !r.firstParty.isEmpty && !r.secondParty.isEmpty && r.firstParty != r.secondParty &&
      r.addressedBroker == r.status.assessment.subject),
  .check "Die verlangende Person ist Partei dieses Geschäfts" (r.requester == r.firstParty || r.requester == r.secondParty),
  .fact "Der Makler hat dieses Geschäft vermittelt" r.brokerMediated [requestSource],
  r.concluded.seen r.status.assessment.asOf "Das vermittelte Geschäft ist abgeschlossen" [requestSource],
  r.demanded.seen r.status.assessment.asOf "Das Auszugsverlangen hat den Makler erreicht" [requestSource],
  match r.concluded.when?, r.demanded.when? with
  | some closed, some demand => .check "Das Verlangen betrifft ein bereits abgeschlossenes Geschäft" (closed.noLaterThan demand)
  | _, _ => .fact "Die zeitliche Reihenfolge von Abschluss und Verlangen ist offen" .unknown [requestSource]]

/-- Wiedergabe einer Eintragung einschließlich der konkret aufgezeichneten Zusatzangaben. -/
structure ExtractLine where
  broker : String
  transactionId : String
  firstParty : String
  secondParty : String
  closedAt : String
  enteredAt : String
  terms : List (String × String)
  deriving BEq, Repr

def ExtractLine.ofEntry (e : BrokerDiary.Entry) : ExtractLine :=
  ⟨e.broker,e.transactionId,e.firstParty,e.secondParty,e.closedAt.display,e.enteredAt.display,e.terms⟩

structure Extract where
  broker : String
  transactionId : String
  recipient : String
  delivered : Observation
  signer : String
  authenticSignature : Evidence
  lines : List ExtractLine
  deriving Repr

structure Review where
  request : Request
  diary : List BrokerDiary.Entry
  diaryEvidenceComplete : Evidence
  extract : Extract
  deriving Repr

def Review.provided (r : Review) : Guard := .all [
  r.request.entitled,
  .check "Der Makler erteilt dem Antragsteller einen Auszug zum verlangten Geschäft"
    (r.extract.broker == r.request.addressedBroker && r.extract.transactionId == r.request.transactionId &&
      r.extract.recipient == r.request.requester),
  r.extract.delivered.seen r.request.status.assessment.asOf "Der Auszug ist dem Verlangenden zugegangen" [requestSource],
  match r.request.demanded.when?, r.extract.delivered.when? with
  | some demand, some delivery => .check "Der Auszug wird auf das Verlangen hin gegeben" (demand.noLaterThan delivery)
  | _, _ => .fact "Die Reihenfolge von Verlangen und Übergabe ist ungeklärt" .unknown [requestSource]]

def Review.signed (r : Review) : Guard := .all [
  r.provided,
  .check "Der Auszug ist vom vermittelnden Handelsmakler unterzeichnet" (r.extract.signer == r.request.addressedBroker),
  .fact "Die Unterschrift unter dem erteilten Auszug ist echt" r.extract.authenticSignature [signatureSource]]

private def includesEntries (copies : List ExtractLine) : List ExtractLine → Bool
  | [] => true
  | entry :: rest => copies.contains entry && includesEntries (copies.erase entry) rest

def Review.complete (r : Review) : Guard := .all [
  r.provided,
  match r.extract.delivered.when? with
  | none => .fact "Tagebuchstand bei Übergabe des Auszugs ist ungeklärt" .unknown [completeSource]
  | some delivery =>
    let relevant := r.diary.filter fun e => e.broker == r.request.addressedBroker &&
      e.transactionId == r.request.transactionId && e.enteredAt.noLaterThan delivery
    .all [
      .check "Sämtliche belegten Eintragungen zum Geschäft werden inhaltlich richtig wiedergegeben"
        (includesEntries r.extract.lines (relevant.map ExtractLine.ofEntry)),
      match r.diaryEvidenceComplete with
      | .yes => .check "Jede als Tagebucheintragung ausgewiesene Zeile entspricht einer Eintragung im vollständigen Bestand"
          (r.extract.lines.length == relevant.length)
      | .disputed => .fact "Der Tagebuchbestand zum Zeitpunkt der Ausgabe ist streitig" .disputed [completeSource]
      | .no | .unknown => .fact "Der vollständige Tagebuchbestand zum Zeitpunkt der Ausgabe ist nicht festgestellt"
          .unknown [completeSource]]]

def Review.fulfilled (r : Review) : Guard := .all [r.signed,r.complete]

end GermanLegalLean.HGB.BrokerDiaryExtract
