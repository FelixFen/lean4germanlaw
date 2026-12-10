import GermanLegalLean.Statutes.HGB.Commission383

namespace GermanLegalLean.HGB.Commission384

open BGB.AvoidanceGrounds (Moment Observation)

abbrev careSource := "hgb.384.1.1.care-of-ordinary-merchant"
abbrev interestSource := "hgb.384.1.1.principals-interests"
abbrev instructionSource := "hgb.384.1.1.principals-instructions"
abbrev informationSource := "hgb.384.2.1.necessary-information"
abbrev executionNoticeSource := "hgb.384.2.1.prompt-execution-notice"
abbrev accountingSource := "hgb.384.2.1.accounting"
abbrev surrenderSource := "hgb.384.2.1.surrender-of-proceeds"
abbrev performanceSource := "hgb.384.3.1.liability-without-disclosure"

structure Execution where
  commission : Commission383.Contract
  transaction : String
  actualThirdParty : String
  concluded : Observation
  ordinaryMerchantCare : Evidence
  safeguardedInterest : Evidence
  fulfilledApplicableInstructions : Evidence
  necessaryInformationGiven : Evidence
  accountingComplete : Evidence
  surrenderComplete : Evidence
  deriving Repr

structure Notice where
  transaction : String
  addressee : String
  received : Observation
  withoutCulpableDelay : Evidence
  identifiedThirdParty : Option String
  reportComplete : Evidence
  deriving Repr

def Execution.scope (r : Execution) (source : String) : Guard := .all [
  r.commission.qualifies,
  .check "Das Ausführungsgeschäft und der Vertragspartner sind identifiziert"
    (!r.transaction.isEmpty && !r.actualThirdParty.isEmpty),
  r.concluded.seen r.commission.assessment.asOf "Das Ausführungsgeschäft ist abgeschlossen" [source]]

def Execution.withCare (r : Execution) : Guard := .all [r.scope careSource,
  .fact "Die Ausführung entspricht der Sorgfalt eines ordentlichen Kaufmanns" r.ordinaryMerchantCare [careSource]]

def Execution.protectsInterest (r : Execution) : Guard := .all [r.scope interestSource,
  .fact "Die Ausführung wahrt die Interessen des Kommittenten" r.safeguardedInterest [interestSource]]

def Execution.followsInstructions (r : Execution) : Guard := .all [r.scope instructionSource,
  .fact "Der Kommissionär befolgt die maßgeblichen Weisungen" r.fulfilledApplicableInstructions [instructionSource]]

def Execution.gaveInformation (r : Execution) : Guard := .all [r.commission.qualifies,
  .fact "Der Kommittent erhält die im konkreten Vorgang erforderlichen Nachrichten"
    r.necessaryInformationGiven [informationSource]]

def Execution.accounts (r : Execution) : Guard := .all [r.commission.qualifies,
  .fact "Der Kommissionär legt für dieses Geschäft vollständig Rechenschaft ab" r.accountingComplete [accountingSource]]

def Execution.surrenders (r : Execution) : Guard := .all [r.commission.qualifies,
  .fact "Der Kommissionär gibt das aus der Geschäftsbesorgung Erlangte vollständig heraus"
    r.surrenderComplete [surrenderSource]]

def noEarlier (earlier later : Observation) (source : String) : Guard :=
  match earlier.when?, later.when? with
  | some a, some b => .check "Die erforderliche zeitliche Reihenfolge ist gewahrt" (a.noLaterThan b)
  | _, _ => .fact "Die erforderliche zeitliche Reihenfolge ist ungeklärt" .unknown [source]

def Notice.valid (n : Notice) (r : Execution) (source : String) : Guard := .all [
  r.scope source,
  .check "Die Ausführungsanzeige betrifft das Geschäft und erreicht den Kommittenten"
    (n.transaction == r.transaction && n.addressee == r.commission.principal),
  n.received.seen r.commission.assessment.asOf "Die Ausführungsanzeige ist zugegangen" [source],
  noEarlier r.concluded n.received source]

def Notice.prompt (n : Notice) (r : Execution) : Guard := .all [
  n.valid r executionNoticeSource,
  .fact "Die Anzeige ist unverzüglich erfolgt" n.withoutCulpableDelay [executionNoticeSource]]

def Notice.namedCounterparty (n : Notice) (r : Execution) : Guard := .all [
  n.valid r performanceSource,
  .fact "Der Inhalt der maßgeblichen Ausführungsanzeige ist vollständig festgestellt"
    n.reportComplete [performanceSource],
  .check "Die Anzeige macht gerade den tatsächlichen Dritten namhaft"
    (n.identifiedThirdParty == some r.actualThirdParty)]

def Execution.liableForPerformance (r : Execution) (n : Notice) (disclosureHistoryComplete : Evidence) : Guard := .all [
  r.scope performanceSource,
  .fact "Bis zum Prüfzeitpunkt ist die maßgebliche Benennungsgeschichte vollständig festgestellt"
    disclosureHistoryComplete [performanceSource],
  .deny (n.namedCounterparty r)]

end GermanLegalLean.HGB.Commission384
