import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.SecuritiesOrderFinality

open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev participantSource := "bgb.675b.1.participant-order-transfers-securities-or-their-delivery-claims"
abbrev cutoffSource := "bgb.675b.1.no-revocation-from-cutoff-fixed-by-the-governing-system-rules"

inductive SubjectMatter where
  | securities (position : String) | claimsToDeliveryOfSecurities (position : String)
  | other | unknown | disputed
  deriving Repr

def SubjectMatter.covered : SubjectMatter → Guard
  | .securities who => .check "Zu übertragende Wertpapierposition ist im Auftrag bestimmt" !who.isEmpty
  | .claimsToDeliveryOfSecurities claim => .check "Anspruch auf Herausgabe von Wertpapieren ist im Auftrag bestimmt" !claim.isEmpty
  | .other => fact participantSource "Gegenstand ist Übertragung von Wertpapieren oder ihres Herausgabeanspruchs" .no
  | .unknown => gap participantSource "Wertpapier oder Anspruch auf Herausgabe von Wertpapieren des Auftrags"
  | .disputed => fact participantSource "Rechtliche Einordnung des Gegenstands ist streitig" .disputed

inductive TransferRoute where
  | byAccountEntry | otherTransfer | noTransfer | unknown | disputed
  deriving Repr

def TransferRoute.covered : TransferRoute → Guard
  | .byAccountEntry => fact participantSource "Die Übertragung wird im Wege der Verbuchung durchgeführt" .yes
  | .otherTransfer => fact participantSource "Die Übertragung erfolgt auf andere rechtlich einschlägige Weise" .yes
  | .noTransfer => fact participantSource "Der Auftrag betrifft eine Übertragung" .no
  | .unknown => gap participantSource "Der konkrete Auftrag betrifft die Übertragung durch Buchung oder auf andere Weise"
  | .disputed => fact participantSource "Übertragungsgegenstand oder Abwicklung ist streitig" .disputed

structure Order where
  system : String
  participant : String
  id : String
  subjectMatter : SubjectMatter
  through : TransferRoute
  submitted : Occurrence
  asOf : Tick
  sourceVersionApplies : Evidence := .unknown
  qualifiesAsSecuritiesSettlementSystem : Evidence := .unknown
  personIsRelevantParticipantForThisSystem : Evidence := .unknown
  effectiveOrderInThisSystem : Evidence := .unknown
  deriving Repr

def Order.applies (o : Order) : Guard := .all [
  .check "System, Teilnehmer, betroffener Auftrag und Einreichung sind bezeichnet"
    (!o.system.isEmpty && !o.participant.isEmpty && !o.id.isEmpty && !o.submitted.name.isEmpty),
  o.submitted.observed o.asOf "Der konkrete Auftrag des Teilnehmers ist im System tatsächlich erteilt" [participantSource],
  fact participantSource "Gepinnte Normfassung ist für den im System geprüften Auftrag zeitlich maßgeblich"
    o.sourceVersionApplies,
  fact participantSource "Das bezeichnete System ist rechtlich ein Wertpapierlieferungs- und Abrechnungssystem"
    o.qualifiesAsSecuritiesSettlementSystem,
  fact participantSource "Die bezeichnete Person ist bei diesem Auftrag Teilnehmer genau dieses Systems"
    o.personIsRelevantParticipantForThisSystem,
  fact participantSource "Der untersuchte Auftrag ist von diesem Teilnehmer in dieses System eingebracht und rechtlich zugeordnet"
    o.effectiveOrderInThisSystem,
  o.subjectMatter.covered,o.through.covered]

structure SystemCutoff where
  system : String
  order : String
  ruleDocument : String
  finalityFrom : Datum Tick := .unknown
  governsThisOrderAtItsIssue : Evidence := .unknown
  deriving Repr

def SystemCutoff.binds (s : SystemCutoff) (o : Order) : Guard := .all [
  .check "Maßgebliche Systemregel gehört zu genau diesem System und Auftrag"
    (s.system == o.system && s.order == o.id && !s.ruleDocument.isEmpty),
  fact cutoffSource "Die bezeichnete Regel bestimmt für diesen Vorgang den maßgeblichen Widerrufsausschluss"
    s.governsThisOrderAtItsIssue]

structure WithdrawalAttempt where
  system : String
  order : String
  participant : String
  submitted : Occurrence
  reviewTime : Datum Occurrence
  legallyLinkedToThisOrder : Evidence := .unknown
  legallyRelevantTimeForThisAttemptAndSystem : Evidence := .unknown
  afterOriginalOrderAtSharedTime : Evidence := .unknown
  deriving Repr

def WithdrawalAttempt.considered (w : WithdrawalAttempt) (o : Order) (test : Tick → Guard) : Guard := .all [
  o.applies,
  .check "Widerrufsversuch stammt von diesem Teilnehmer und betrifft genau den ursprünglichen Auftrag im selben System"
    (w.system == o.system && w.order == o.id && w.participant == o.participant && !w.submitted.name.isEmpty &&
      w.submitted.name != o.submitted.name),
  w.submitted.observed o.asOf "Der Teilnehmer beantragt den Widerruf dieses Auftrags tatsächlich" [cutoffSource],
  fact cutoffSource "Der Vorgang ist diesem Auftrag als Widerrufsversuch rechtlich zugeordnet" w.legallyLinkedToThisOrder,
  if w.submitted.atTime == o.submitted.atTime then
    fact cutoffSource "Bei gleicher Zeitmarke ist der Widerrufsversuch nach dem ursprünglichen Auftrag eingereicht"
      w.afterOriginalOrderAtSharedTime
  else .check "Widerrufsversuch folgt auf den ursprünglichen Auftrag" (o.submitted.atTime < w.submitted.atTime),
  fact cutoffSource "Der behauptete Prüfzeitpunkt ist für den konkreten Widerrufsversuch rechtlich maßgeblich"
    w.legallyRelevantTimeForThisAttemptAndSystem,
  w.reviewTime.checked "Tatsächlich rechtlich maßgeblicher Zeitpunkt für diesen Versuch" [cutoffSource] fun operative => .all [
    operative.observed o.asOf "Rechtlich maßgebliches Ereignis des Widerrufsversuchs ist festgestellt" [cutoffSource],
    .check "Der Prüfzeitpunkt ist identifiziert und liegt bei oder nach Abgabe des Widerrufsversuchs"
      (!operative.name.isEmpty && w.submitted.atTime ≤ operative.atTime),
    chronology cutoffSource [o.submitted,w.submitted,operative],test operative.atTime]]

def WithdrawalAttempt.barred (w : WithdrawalAttempt) (o : Order) (s : SystemCutoff) : Guard := .all [
  s.binds o,
  w.considered o fun time => s.finalityFrom.checked "Zeitpunkt des gesetzlichen Ausschlusses nach der belegten Systemregel"
    [cutoffSource] (fun cutoff => .check "Der rechtlich maßgebliche Widerrufsversuch liegt am oder nach dem Grenzzeitpunkt"
      (cutoff ≤ time))]

end GermanLegalLean.BGB.SecuritiesOrderFinality
