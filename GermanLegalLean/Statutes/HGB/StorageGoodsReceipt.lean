import GermanLegalLean.Statutes.HGB.StorageContract

namespace GermanLegalLean.HGB.StorageGoodsReceipt

open BGB.AvoidanceGrounds (Moment Observation)

abbrev rightsSource := "hgb.470.1.1.safeguard-depositor-damage-claims"
abbrev noticeSource := "hgb.470.1.1.prompt-notice-of-apparent-receipt-defect"

structure Receipt where
  contract : StorageContract.Review
  sentToWarehouse : Evidence
  received : Observation
  damagedAtReceipt : Evidence
  defectiveAtReceipt : Evidence
  externallyApparentAtReceipt : Evidence
  deriving Repr

def Receipt.dutiesTriggered (r : Receipt) (source : String) : Guard := .all [
  r.contract.contractScope source,
  .fact "Das Gut wurde dem Lagerhalter zugesandt" r.sentToWarehouse [source],
  r.received.seen r.contract.assessment.asOf "Der Lagerhalter hat das zugesandte Gut empfangen" [source],
  .any [.fact "Das Gut war beim Empfang beschädigt" r.damagedAtReceipt [source],
    .fact "Das Gut war beim Empfang mangelhaft" r.defectiveAtReceipt [source]],
  .fact "Der beschädigte oder mangelhafte Zustand war beim Empfang äußerlich erkennbar"
    r.externallyApparentAtReceipt [source]]

structure Safeguards where
  steps : Observation
  rightsPreserved : Evidence
  evidencePreserved : Evidence
  deriving Repr

def occurredAfterReceipt (r : Receipt) (occurred : Observation) (topic source : String) : Guard := .all [
  occurred.seen r.contract.assessment.asOf topic [source],
  match r.received.when?, occurred.when? with
  | some received, some atTime =>
      .check "Die Maßnahme wurde beim Empfang oder danach getroffen" (received.noLaterThan atTime)
  | _, _ => .fact "Der Zeitpunkt der Maßnahme in Bezug auf den Empfang ist ungeklärt" .unknown [source]]

def Safeguards.complies (s : Safeguards) (r : Receipt) : Guard := .all [
  r.dutiesTriggered rightsSource,
  occurredAfterReceipt r s.steps "Maßnahmen zur Sicherung der Schadensersatzansprüche wurden getroffen" rightsSource,
  .fact "Die erforderlichen Schritte zur Wahrung der Ansprüche des Einlagerers wurden vorgenommen"
    s.rightsPreserved [rightsSource],
  .fact "Die erforderlichen Nachweise zum Empfangszustand wurden gesichert" s.evidencePreserved [rightsSource]]

structure Notice where
  recipient : String
  sent : Observation
  describesApparentCondition : Evidence
  withoutCulpableDelay : Evidence
  deriving Repr

def Notice.complies (n : Notice) (r : Receipt) : Guard := .all [
  r.dutiesTriggered noticeSource,
  .check "Die Nachricht ist an den Einlagerer gerichtet" (n.recipient == r.contract.depositor),
  occurredAfterReceipt r n.sent "Der Einlagerer erhielt Nachricht über den Zustand" noticeSource,
  .fact "Die Nachricht beschreibt den äußerlich erkennbaren Zustand" n.describesApparentCondition [noticeSource],
  .fact "Der Lagerhalter benachrichtigt den Einlagerer ohne schuldhaftes Zögern"
    n.withoutCulpableDelay [noticeSource]]

end GermanLegalLean.HGB.StorageGoodsReceipt
