import GermanLegalLean.Statutes.HGB.CurrentAccount

namespace GermanLegalLean.HGB.CurrentAccountAttachment

open BGB.AvoidanceGrounds (Moment Observation)
open CurrentAccount (Relation)

abbrev debitSource := "hgb.357.1.post-attachment-new-debit-excluded"
abbrev existingSource := "hgb.357.2.prior-right-or-obligation"

structure Review where
  account : Relation
  enforcementCreditor : String
  attachingDebtor : String
  thirdPartyDebtor : String
  attachmentServed : Observation
  transferEffective : Observation
  effectiveOrderCoversBalance : Evidence
  debitAgainstAttachingDebtor : Evidence
  transaction : Observation
  debitArose : Observation
  basedOnEarlierRight : Evidence
  basedOnEarlierThirdPartyDuty : Evidence
  deriving Repr

private def strictOrder (first second : Observation) (description : String) : Guard :=
  match first.when?, second.when? with
  | some early, some late => .check description (!late.noLaterThan early)
  | _, _ => .top

private def Review.attachmentScope (r : Review) : Guard := .all [
  r.account.eventInAccount r.attachmentServed "Zustellung der Pfändung an den Drittschuldner" debitSource,
  r.transferEffective.seen r.account.assess.asOf "Wirksame Überweisung des Anspruchs" [debitSource],
  match r.attachmentServed.when?, r.transferEffective.when? with
  | some seized, some transferred =>
    .check "Die Überweisung wurde frühestens mit der Pfändung wirksam" (seized.noLaterThan transferred)
  | _, _ => .top,
  .check "Vollstreckungsschuldner und Drittschuldner sind verschiedene Kontokorrentbeteiligte"
    (r.account.hasParticipant r.attachingDebtor && r.account.hasParticipant r.thirdPartyDebtor &&
      r.attachingDebtor != r.thirdPartyDebtor),
  .check "Der Vollstreckungsgläubiger ist bezeichnet"
    (!r.enforcementCreditor.isEmpty && r.enforcementCreditor != r.attachingDebtor &&
      r.enforcementCreditor != r.thirdPartyDebtor),
  .fact "Pfändung und Überweisung erfassen den Überschussanspruch aus genau dieser Rechnung"
    r.effectiveOrderCoversBalance [debitSource]]

private def Review.afterAttachment (r : Review) : Guard := .all [
  r.attachmentScope,
  r.transaction.seen r.account.assess.asOf "Das Geschäft, auf dem der Posten beruht" [debitSource],
  strictOrder r.attachmentServed r.transaction "Das Geschäft wurde nach der Pfändung vorgenommen"]

private def Review.priorBasis (r : Review) : Guard := .any [
  .fact "Das Geschäft beruht auf einem bereits vor der Pfändung bestehenden Recht"
    r.basedOnEarlierRight [existingSource],
  .fact "Das Geschäft beruht auf einer bereits vor der Pfändung bestehenden Verpflichtung des Drittschuldners"
    r.basedOnEarlierThirdPartyDuty [existingSource]]

def Review.notNewDespiteTiming (r : Review) : Guard := .all [
  r.afterAttachment, r.priorBasis]

def Review.excludedAgainstCreditor (r : Review) : Guard := .all [
  r.afterAttachment,
  .fact "Der Posten belastet den Kontokorrentbeteiligten, dessen Überschussanspruch gepfändet ist"
    r.debitAgainstAttachingDebtor [debitSource],
  r.debitArose.seen r.account.assess.asOf "Entstehung des Schuldpostens" [debitSource],
  strictOrder r.attachmentServed r.debitArose "Der Schuldposten entstand nach der Pfändung",
  match r.transaction.when?, r.debitArose.when? with
  | some transactionTime, some debitTime =>
    .check "Der Schuldposten entstand frühestens durch das bezeichnete Geschäft"
      (transactionTime.noLaterThan debitTime)
  | _, _ => .top,
  .deny r.priorBasis]

end GermanLegalLean.HGB.CurrentAccountAttachment
