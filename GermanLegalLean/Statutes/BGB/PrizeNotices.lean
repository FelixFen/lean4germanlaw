import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.PublicReward

namespace GermanLegalLean.BGB.PrizeNotices

open ConsumerContractScope (RoleEvidence)
open PublicReward (Reward)
open PerformanceBreach (Occurrence)

abbrev dispatchSource := "bgb.661a.1.trader-sends-prize-promise-or-comparable-notice-to-consumer"
abbrev impressionSource := "bgb.661a.1.design-creates-impression-of-prize-already-won"
abbrev deliverySource := "bgb.661a.1.trader-owes-the-prize-identified-by-notice"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

inductive NoticeKind where
  | prizePromise | comparableNotice | other | unknown | disputed
  deriving Repr

def NoticeKind.covered : NoticeKind → Guard
  | .prizePromise => fact dispatchSource "Inhalt der konkreten Zusendung ist rechtlich eine Gewinnzusage" .yes
  | .comparableNotice => fact dispatchSource "Inhalt der konkreten Zusendung ist rechtlich eine vergleichbare Mitteilung" .yes
  | .other => fact dispatchSource "Die konkrete Zusendung ist eine Gewinnzusage oder vergleichbare Mitteilung" .no
  | .unknown => gap dispatchSource "Rechtliche Einordnung der Gewinnmitteilung"
  | .disputed => fact dispatchSource "Rechtliche Einordnung dieser Zusendung ist streitig" .disputed

inductive CommunicationPath where
  | received (receipt : Occurrence) (legallyAttributedToThisDispatch : Evidence)
      (receiptFollowsSendingAtSameTime : Evidence := .unknown)
  | otherwiseLegallyAssessed (transmissionRelevantDespiteMissingReceipt : Evidence)
  | unknown | disputed
  deriving Repr

structure Notice where
  id : String
  trader : String
  recipient : String
  dispatch : Occurrence
  senderRole : RoleEvidence
  recipientRole : RoleEvidence
  normVersionApplies : Evidence := .unknown
  legallySentByThisTraderToThisRecipient : Evidence := .unknown
  communication : CommunicationPath
  kind : NoticeKind
  appearanceOfExistingWinForThisRecipient : Evidence := .unknown
  sendsPreciselyThisPrizeInTheImpression : Evidence := .unknown
  statedPrize : Reward
  actualWinConfirmed : Evidence := .unknown
  deriving Repr

def CommunicationPath.matches (p : CommunicationPath) (n : Notice) (asOf : Tick) : Guard :=
  match p with
  | .received stamp assigned atSameTime => .all [
    .check "Der tatsächliche Empfang der bezeichneten Sendung ist bestimmt" !stamp.name.isEmpty,
    stamp.observed asOf "Diese Mitteilung ist dem konkreten Adressaten tatsächlich zugegangen" [dispatchSource],
    fact dispatchSource "Dieser Empfang entspricht rechtlich genau der Sendung dieses Unternehmers an diesen Verbraucher" assigned,
    if stamp.name == n.dispatch.name then
      fact dispatchSource "Absendung und gesonderter Empfang tragen dieselbe Ereigniskennung" .disputed
    else if stamp.atTime == n.dispatch.atTime then
      fact dispatchSource "Empfang folgt bei gleicher Zeitmarke auf die Absendung" atSameTime
    else .check "Tatsächlicher Empfang folgt auf die Absendung" (n.dispatch.atTime < stamp.atTime)]
  | .otherwiseLegallyAssessed legallyEnough =>
    fact dispatchSource "Die Sendung genügt für den konkreten Adressaten trotz fehlenden gesonderten Empfangsbelegs"
      legallyEnough
  | .unknown => gap dispatchSource "Empfang oder gesondert beurteilte rechtliche Wirkung dieser Sendung"
  | .disputed => fact dispatchSource "Rechtliche Zuordnung der Sendung ist streitig" .disputed

def Notice.qualifies (n : Notice) (asOf : Tick) : Guard := .all [
  .check "Sendung, Absendung und beide Beteiligten der Gewinnmitteilung sind bestimmt"
    (!n.id.isEmpty && !n.dispatch.name.isEmpty && !n.trader.isEmpty && !n.recipient.isEmpty && n.trader != n.recipient),
  fact dispatchSource "Die gepinnte Normfassung ist auf den bezeichneten Vorgang anwendbar" n.normVersionApplies,
  n.dispatch.observed asOf "Der Unternehmer hat die Sendung tatsächlich abgesendet" [dispatchSource],
  fact dispatchSource "Die Absendung ist rechtlich diesem Unternehmer und genau diesem Empfänger zugeordnet"
    n.legallySentByThisTraderToThisRecipient,
  n.senderRole.guard n.trader n.dispatch.name n.dispatch.atTime asOf false,
  n.recipientRole.guard n.recipient n.dispatch.name n.dispatch.atTime asOf true,
  n.communication.matches n asOf,
  n.kind.covered,
  fact impressionSource "Die Gestaltung vermittelt nach rechtlicher Prüfung gerade diesem Verbraucher den Eindruck eines bereits gewonnenen Preises"
    n.appearanceOfExistingWinForThisRecipient]

def Notice.prizeOwed (n : Notice) (asOf : Tick) : Guard := .all [
  n.qualifies asOf,
  fact deliverySource "Die Eindruck erweckende Gestaltung bezieht sich auf genau diesen Preis"
    n.sendsPreciselyThisPrizeInTheImpression,
  n.statedPrize.specified deliverySource]

def Notice.moneyOwed (n : Notice) (asOf : Tick) : Option Nat :=
  if (n.prizeOwed asOf).established then
    match n.statedPrize with | .money cents => cents.value? | _ => none
  else none

end GermanLegalLean.BGB.PrizeNotices
