import GermanLegalLean.Statutes.HGB.ProcurationGrant

namespace GermanLegalLean.HGB.ProcurationLifecycle

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Representation (Recipient permissibleRecipient)

abbrev revokeSource := "hgb.52.1.1.revocable-independently-of-contract"
abbrev paySource := "hgb.52.1.1.agreed-remuneration-unaffected"
abbrev transferSource := "hgb.52.2.1.procuration-not-transferable"
abbrev deathSource := "hgb.52.3.1.procuration-survives-death-of-principal"

inductive Notice where
  | addressed (recipient : Recipient)
  | publiclyDeclared (effectiveAsDeclaration : Evidence)
  deriving Repr

def Notice.permitted (n : Notice) : Guard :=
  match n with
  | .addressed recipient => permissibleRecipient revokeSource recipient
  | .publiclyDeclared effectiveAsDeclaration =>
    .fact "Eine öffentliche Erklärung ist als Widerruf dieser Prokura wirksam" effectiveAsDeclaration [revokeSource]

structure Revocation where
  representedHolder : String
  declarant : String
  authorised : Evidence
  lawfulSuccessor : Evidence
  concernsSelectedProcuration : Evidence
  notice : Notice
  declared : Observation
  effective : Observation
  deriving Repr

structure OtherEnd where
  occurred : Observation
  independentCauseTerminates : Evidence
  deriving Repr

structure Review where
  grant : ProcurationGrant.Grant
  procurist : String
  asOf : Moment
  contractualBar : Evidence
  contractualPayDue : Evidence
  revocation : Option Revocation
  originalHolderDeath : Observation
  procuristDeath : Observation
  independentEnd : OtherEnd
  deriving Repr

def Review.wasGranted (r : Review) : Guard := .all [
  r.grant.effective,
  r.grant.received.seen r.asOf "Die Erteilung lag bis zum Prüfzeitpunkt vor" [revokeSource],
  match r.grant.mode with
  | .individual person => .check "Die geprüfte Person erhielt Einzelprokura" (person == r.procurist)
  | .collective persons => .check "Die geprüfte Person gehört zur erteilten Gesamtprokura" (persons.contains r.procurist)
  | .unresolved => .fact "Bestellung gerade der geprüften Person ist ungeklärt" .unknown [revokeSource]]

def Review.afterGrant (r : Review) (event : Observation) (source : String) : Guard :=
  match r.grant.received.when?, event.when? with
  | some granted, some occurred =>
    .check "Das Ereignis liegt ab der wirksamen Erteilung" (granted.noLaterThan occurred)
  | _, _ => .fact "Zeitliche Reihenfolge von Erteilung und Ereignis ist ungeklärt" .unknown [source]

def Review.revocableByLaw (r : Review) : Guard := r.wasGranted

def Review.contractCannotPreventRevocation (r : Review) : Guard := .all [
  r.revocableByLaw,
  .fact "Das Grundverhältnis sieht einen Ausschluss des Widerrufs vor" r.contractualBar [revokeSource]]

def Review.revokerRepresentsHolder (r : Review) (n : Revocation) (whenDeclared : Moment) : Guard :=
  let original := r.grant.operation.business.operator
  let died := r.originalHolderDeath.seen whenDeclared "Der ursprüngliche Inhaber ist bei Abgabe der Erklärung bereits verstorben" [deathSource]
  .all [
    .check "Widerrufender und vertretener Inhaber sind bezeichnet"
      (!n.declarant.isEmpty && !n.representedHolder.isEmpty),
    .fact "Der Erklärende ist zur Rücknahme dieser Prokura befugt" n.authorised [revokeSource],
    .any [
      .all [.check "Der Widerruf wird dem ursprünglichen Inhaber zugerechnet" (n.representedHolder == original), .deny died],
      .all [.check "Der Widerruf betrifft den vom ursprünglichen Inhaber verschiedenen Nachfolger" (n.representedHolder != original),
        died, .fact "Der bezeichnete Nachfolger ist in die Position als Inhaber eingetreten" n.lawfulSuccessor [deathSource]]]]

def Review.effectivelyRevoked (r : Review) : Guard :=
  match r.revocation with
  | none => .bottom
  | some n => .all [
    r.revocableByLaw,
    .fact "Die Erklärung widerruft gerade die geprüfte Prokura" n.concernsSelectedProcuration [revokeSource],
    n.notice.permitted,
    n.effective.seen r.asOf "Der Widerruf wurde bis zum Prüfzeitpunkt wirksam" [revokeSource],
    n.declared.seen r.asOf "Die Widerrufserklärung wurde abgegeben" [revokeSource],
    r.afterGrant n.declared revokeSource,
    match n.declared.when?, n.effective.when? with
    | some declared, some effective => .all [
      .check "Die Erklärung wurde spätestens mit ihrem Wirksamwerden abgegeben" (declared.noLaterThan effective),
      r.revokerRepresentsHolder n declared]
    | _, _ => .fact "Berechtigung bei Abgabe und Reihenfolge der Widerrufserklärung sind offen" .unknown [revokeSource]]

def Review.remunerationUnaffected (r : Review) : Guard := .all [
  r.effectivelyRevoked,
  .fact "Die vertragliche Vergütung ist nach dem Grundverhältnis geschuldet" r.contractualPayDue [paySource]]

def Review.extinguished (r : Review) : Guard := .all [
  r.wasGranted,
  .any [
    r.effectivelyRevoked,
    .all [
      r.procuristDeath.seen r.asOf "Die ursprünglich zum Prokuristen bestellte Person ist verstorben" [transferSource],
      r.afterGrant r.procuristDeath transferSource],
    .all [
      r.independentEnd.occurred.seen r.asOf "Der selbständige Erlöschensgrund ist eingetreten" [deathSource],
      r.afterGrant r.independentEnd.occurred deathSource,
      .fact "Der vom Tod des Inhabers unabhängige Grund lässt die Prokura erlöschen"
        r.independentEnd.independentCauseTerminates [deathSource]]]]

def Review.continues (r : Review) : Guard := .all [r.wasGranted,.deny r.extinguished]

def Review.survivesHolderDeath (r : Review) : Guard := .all [
  r.continues,
  r.originalHolderDeath.seen r.asOf "Der Inhaber des Handelsgeschäfts ist verstorben" [deathSource],
  r.afterGrant r.originalHolderDeath deathSource]

structure AssignmentAttempt where
  assignor : String
  assignee : String
  attempted : Observation
  deriving Repr

def AssignmentAttempt.transferBarred (t : AssignmentAttempt) (r : Review) : Guard := .all [
  r.wasGranted,
  .check "Die bestellte Vertretungsperson will ihre Prokura einem anderen übertragen"
    (t.assignor == r.procurist && !t.assignee.isEmpty && t.assignee != t.assignor),
  t.attempted.seen r.asOf "Der Versuch betrifft die Übertragung der bestehenden Bestellung" [transferSource],
  match t.attempted.when? with
  | some moment => ({ r with asOf := moment }).continues
  | none => .fact "Bestand der Prokura beim Übertragungsversuch ist ungeklärt" .unknown [transferSource]]

end GermanLegalLean.HGB.ProcurationLifecycle
