import GermanLegalLean.Statutes.HGB.StorageInsurance

namespace GermanLegalLean.HGB.StorageDuration

open BGB.AvoidanceGrounds (Moment Observation)
open StorageInsurance (Storage reachedInOrder)

abbrev retrievalSource := "hgb.473.1.1.depositor-retrieval"
abbrev depositorTerminationSource := "hgb.473.1.2.month-or-important-reason"
abbrev keeperRecallSource := "hgb.473.2.1.keeper-recall"
abbrev earlyRecallSource := "hgb.473.2.2.early-recall-for-important-reason"
abbrev receiptAddresseeSource := "hgb.473.3.1.latest-known-legitimate-holder"

inductive Duration where
  | fixed (lastStorageDay : BGB.Deadlines.Date)
  | indefinite | unresolved
  deriving Repr

inductive Receipt where
  | none
  | issued (latestKnownHolder : String) (legitimate : Evidence)
  | unresolved
  deriving Repr

def Receipt.addressee (receipt : Receipt) (to : String) (source : String) : Guard :=
  match receipt with
  | .none => .top
  | .issued holder legitimate => .all [
    .check "Erklärung ist an den letzten dem Lagerhalter bekannt gewordenen Inhaber gerichtet"
      (!holder.isEmpty && to == holder),
    .fact "Dieser Lagerscheinbesitzer ist legitimiert" legitimate [source]]
  | .unresolved => .fact "Ausstellung eines Lagerscheins oder Adressat ungeklärt" .unknown [source]

structure Notice where
  sender : String
  receiver : String
  received : Observation
  effectiveAt : Moment
  importantReason : Evidence
  deriving Repr

def Notice.afterOneMonth (n : Notice) (source : String) : Guard :=
  match n.received.when? with
  | some received => .check "Die Kündigung wirkt frühestens nach Ablauf eines Kalendermonats"
      (compare ((received.day.addMonthsClip 1).addDays 1) n.effectiveAt.day != .gt)
  | none => .fact "Der Beginn der Monatsfrist bleibt offen" .unknown [source]

structure Review where
  storage : Storage
  duration : Duration
  receipt : Receipt
  demandBy : String
  termination : Notice
  recall : Notice
  deriving Repr

def Review.depositorMayDemand (r : Review) : Guard := .all [
  r.storage.scope retrievalSource,
  .check "Das Herausgabeverlangen stammt vom Einlagerer" (r.demandBy == r.storage.depositor)]

def Review.directed (r : Review) (n : Notice) (source : String) : Guard :=
  .all [r.storage.scope source,
    .check "Erklärender und Empfänger sind bezeichnet" (!n.sender.isEmpty && !n.receiver.isEmpty),
    r.receipt.addressee n.receiver source]

def Review.keeperNotice (r : Review) (n : Notice) (source : String) : Guard := .all [
  r.directed n source,
  .check "Die Erklärung stammt vom Lagerhalter" (n.sender == r.storage.assessment.subject),
  match r.receipt with
  | .none => .check "Ohne Lagerschein richtet sich die Erklärung an den Einlagerer"
      (n.receiver == r.storage.depositor)
  | _ => .top,
  n.received.seen r.storage.assessment.asOf "Erklärung ist zugegangen" [source],
  reachedInOrder n.received (.occurred n.effectiveAt) source,
  .check "Der bezeichnete Zeitpunkt ist erreicht" (n.effectiveAt.noLaterThan r.storage.assessment.asOf)]

def Review.depositorTermination (r : Review) : Guard :=
  let n := r.termination
  .all [
    r.storage.scope depositorTerminationSource,
    .check "Der Einlagerer kündigt gegenüber dem Lagerhalter"
      (n.sender == r.storage.depositor && n.receiver == r.storage.assessment.subject),
    n.received.seen r.storage.assessment.asOf "Die Kündigung ist dem Lagerhalter zugegangen" [depositorTerminationSource],
    reachedInOrder n.received (.occurred n.effectiveAt) depositorTerminationSource,
    match r.duration with
    | .indefinite => .top
    | .fixed _ => .bottom
    | .unresolved => .fact "Unbestimmte Vertragsdauer ungeklärt" .unknown [depositorTerminationSource],
    .any [n.afterOneMonth depositorTerminationSource,
      .fact "Wichtiger Grund für eine fristlose Kündigung liegt vor" n.importantReason [depositorTerminationSource]]]

def Review.ordinaryRecall (r : Review) : Guard :=
  let source := keeperRecallSource
  .all [r.keeperNotice r.recall source,
    match r.duration with
    | .fixed lastDay => .check "Bei Rücknahme ist die vereinbarte Lagerzeit abgelaufen"
        (compare lastDay r.recall.effectiveAt.day == .lt)
    | .indefinite => .all [
      r.keeperNotice r.termination source, r.termination.afterOneMonth source,
      .check "Rücknahme wird erst ab Wirksamwerden der Kündigung verlangt"
        (r.termination.effectiveAt.noLaterThan r.recall.effectiveAt)]
    | .unresolved => .fact "Die Lagerdauer ist ungeklärt" .unknown [source]]

def Review.immediateRecall (r : Review) : Guard := .all [
  r.keeperNotice r.recall earlyRecallSource,
  .fact "Wichtiger Grund für das sofortige Rücknahmeverlangen besteht"
    r.recall.importantReason [earlyRecallSource]]

def Review.receiptNoticesDirected (r : Review) : Guard :=
  let source := receiptAddresseeSource
  match r.receipt with
  | .none => .bottom
  | _ => .all [r.directed r.termination source,r.directed r.recall source,
    .check "Der Lagerhalter erklärt Kündigung und Rücknahmeverlangen"
      (r.termination.sender == r.storage.assessment.subject && r.recall.sender == r.storage.assessment.subject)]

end GermanLegalLean.HGB.StorageDuration
