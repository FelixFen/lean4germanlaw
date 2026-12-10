import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission405

open BGB.AvoidanceGrounds (Moment Observation)

abbrev thirdPartyDeclarationSource := "hgb.405.1.1.notice-without-express-self-entry"
abbrev lateAgreementSource := "hgb.405.2.1.later-declaration-clause-void"
abbrev priorRevocationSource := "hgb.405.3.1.received-revocation-cuts-off-self-entry"

structure Notice where
  contract : Commission383.Contract
  notified : Observation
  expresslyDeclaresSelfEntry : Evidence
  submittedForDispatch : Observation
  deriving Repr

def Notice.indicatesThirdPartyTransaction (n : Notice) : Guard := .all [
  n.contract.qualifies,
  n.notified.seen n.contract.assessment.asOf "Die Ausführung der bezeichneten Kommission wurde angezeigt"
    [thirdPartyDeclarationSource],
  .deny (.fact "Die Ausführungsanzeige enthält die ausdrückliche Erklärung des Selbsteintritts"
    n.expresslyDeclaresSelfEntry [thirdPartyDeclarationSource])]

inductive DeferralTiming where
  | specifiedDay (day : BGB.Deadlines.Date)
  | daysAfterNotice (days : Nat)
  | unknown
  deriving Repr

structure DeferralClause where
  agreedByBothParties : Evidence
  concernsModeOfExecution : Evidence
  timing : DeferralTiming
  deriving Repr

def DeferralClause.voidUnder405 (clause : DeferralClause) (notice : Notice) : Guard := .all [
  notice.contract.qualifies,
  .fact "Die Abrede wurde zwischen Kommittent und Kommissionär geschlossen" clause.agreedByBothParties
    [lateAgreementSource],
  .fact "Die Abrede betrifft die Erklärung, ob durch Selbsteintritt oder durch Drittgeschäft ausgeführt wird"
    clause.concernsModeOfExecution [lateAgreementSource],
  match clause.timing with
  | .daysAfterNotice days =>
    .check "Die Abrede erlaubt einen späteren Kalendertag als den Tag der Ausführungsanzeige" (days > 0)
  | .specifiedDay allowed =>
    match notice.notified.when? with
    | some announced => .all [
        notice.notified.seen notice.contract.assessment.asOf "Die Ausführungsanzeige wurde abgegeben"
          [lateAgreementSource],
        .check "Der festgelegte Erklärungstag liegt nach dem Tag der Ausführungsanzeige"
          (compare announced.day allowed == .lt)]
    | none => .fact "Der Tag der Ausführungsanzeige steht für den Vergleich der Kalendertage nicht fest"
        .unknown [lateAgreementSource]
  | .unknown => .fact "Der vertraglich gestattete Erklärungstag ist ungeklärt"
      .unknown [lateAgreementSource]]

structure Revocation where
  commissionId : String
  declaredBy : String
  receivedBy : String
  legallyEffectiveDeclaration : Evidence
  received : Observation
  deriving Repr

def Revocation.beforeDispatch (r : Revocation) (n : Notice) : Guard :=
  match r.received, n.submittedForDispatch with
  | .occurred receipt, .occurred dispatch =>
    .check "Der Widerruf ging zeitlich vor der Abgabe der Ausführungsanzeige zur Absendung zu"
      (receipt.noLaterThan dispatch && !(dispatch.noLaterThan receipt))
  | .occurred _, .absent =>
    .fact "Bei erwiesenem Zugang ist die Ausführungsanzeige bis zum Prüfzeitpunkt noch nicht zur Absendung abgegeben"
      .yes [priorRevocationSource]
  | _, _ => .fact "Die zeitliche Reihenfolge von Zugang und Abgabe zur Absendung bleibt offen"
      .unknown [priorRevocationSource]

def Revocation.cutsOffSelfEntry (r : Revocation) (n : Notice) : Guard := .all [
  n.contract.qualifies,
  .check "Der Widerruf stammt vom Kommittenten, betrifft denselben Auftrag und geht an den Kommissionär"
    (r.commissionId == n.contract.id && r.declaredBy == n.contract.principal &&
      r.receivedBy == n.contract.agent),
  .fact "Die Erklärung ist ein wirksamer Widerruf der Kommission" r.legallyEffectiveDeclaration
    [priorRevocationSource],
  r.received.seen n.contract.assessment.asOf "Widerrufszugang beim Kommissionär" [priorRevocationSource],
  r.beforeDispatch n]

end GermanLegalLean.HGB.Commission405
