import GermanLegalLean.Statutes.BGB.ConsumerCreditMandatoryProtection
import GermanLegalLean.Statutes.BGB.ConsumerFinancingAidScope

namespace GermanLegalLean.BGB.StartupCreditProtection

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerFinancingAidScope (Money)
open ConsumerCreditMandatoryProtection (CreditProvision sameTime)
open LoanObligations (LoanRef)

abbrev extensionSource := "bgb.513.1.natural-person-starting-business-or-profession"
abbrev instrumentSource := "bgb.513.1.eligible-grant-or-instalment-delivery-agreement"
abbrev amountSource := "bgb.513.1.exception-above-seventy-five-thousand-euros"
abbrev crowdfundingSource := "bgb.513.1.exception-where-eu-crowdfunding-regulation-applies"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

inductive Transaction where
  | loan (account : ConsumerLoanScope.Context)
  | financingAid (account : ConsumerFinancingAidScope.Facts)
  | instalmentDelivery (account : InstalmentDeliveryContracts.DeliveryCase)
  deriving Repr

def Transaction.context : Transaction → ConsumerLoanScope.Context
  | .loan c => c
  | .financingAid f => f.context
  | .instalmentDelivery c => c.context

def Transaction.qualifies (t : Transaction) : Guard :=
  let c := t.context
  let provider := match c.timeMark, c.evaluationMark with
    | some t, some asOf => c.lenderRole.guard c.reference.lender c.reference.loan t asOf false
    | _, _ => fact instrumentSource "Unternehmerstellung der Vertragsgegenseite zum belegten Zeitpunkt" .unknown
  .all [c.modernDate, c.formed, provider,
    .check "Geschäft und Beteiligte des gewährten Darlehens, der Hilfe oder der Ratenlieferung sind bestimmt"
      (!c.reference.loan.isEmpty && !c.reference.borrower.isEmpty && !c.reference.lender.isEmpty &&
        c.reference.borrower != c.reference.lender),
    match t with
    | .loan _ => c.moneyTransaction
    | .financingAid f => f.qualifies
    | .instalmentDelivery d => .all [d.transaction.base,d.transaction.closed,d.shape.qualified,
        .check "Tatsächlicher Ratenlieferungsvertrag ist der kalendarisch bestimmten Akte zugeordnet"
          (d.concluded.tick? == some d.transaction.contract.atTime && d.asOf.tick? == some d.transaction.asOf)]]

inductive Activity where
  | trade | independentProfession | other | unknown | disputed
  deriving Repr

structure StartupPurpose where
  reference : LoanRef
  testedAt : Moment
  activity : Activity
  naturalPerson : Evidence := .unknown
  isStartingThisSpecificActivity : Evidence := .unknown
  takesThisTransactionForThatStart : Evidence := .unknown
  deriving Repr

def StartupPurpose.applies (p : StartupPurpose) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan p.reference extensionSource "Aktennachweis der Existenzgründung" (
    if c.relevantTimeEstablished != .yes || !sameTime p.testedAt c.atTime then
      fact extensionSource "Absicht zur Tätigkeitsaufnahme bei genau dieser Gewährung oder diesem Abschluss ist offen" .unknown
    else .all [
      fact extensionSource "Geschützte Vertragspartei ist eine natürliche Person" p.naturalPerson,
      fact extensionSource "Tätigkeit ist gewerblich oder selbständig beruflich" (match p.activity with
        | .trade | .independentProfession => .yes | .other => .no | .unknown => .unknown | .disputed => .disputed),
      fact extensionSource "Die geschützte Partei nimmt diese konkrete Tätigkeit tatsächlich neu auf"
        p.isStartingThisSpecificActivity,
      fact extensionSource "Der geprüfte Abschluss dient gerade der Aufnahme dieser konkreten Tätigkeit"
        p.takesThisTransactionForThatStart])

inductive AmountKind where
  | netCredit | cashPrice
  deriving BEq, Repr

def Transaction.measurableBy (t : Transaction) (kind : AmountKind) : Bool :=
  match t with
  | .loan _ => kind == .netCredit
  | .instalmentDelivery _ => kind == .cashPrice
  | .financingAid _ => true

structure ThresholdAmount where
  reference : LoanRef
  testedAt : Moment
  kind : AmountKind
  value : Money
  statutoryAmountKindVerifiedForThisContract : Evidence := .unknown
  deriving Repr

def limitInCent : Nat := 7500000

def euroAmountExceeds (m : Money) : Guard :=
  if m.currency == "EUR" && m.valueLegallyEstablished == .yes then
    .check "Der konkret festgestellte Eurobetrag übersteigt 75 000 Euro" (limitInCent < m.cent)
  else fact amountSource "Maßgeblicher Nettodarlehensbetrag oder Barzahlungspreis in Euro bleibt zu beziffern"
    (if m.valueLegallyEstablished == .disputed then .disputed else .unknown)

def ThresholdAmount.exceeds (a : ThresholdAmount) (t : Transaction) : Guard :=
  let c := t.context
  c.sameLoan a.reference amountSource "Betrag für die Grenze der Existenzgründerregelung" (
    if c.relevantTimeEstablished != .yes || !sameTime c.atTime a.testedAt then
      fact amountSource "Betrag beim maßgeblichen konkreten Abschluss bleibt offen" .unknown
    else if !t.measurableBy a.kind || a.statutoryAmountKindVerifiedForThisContract != .yes then
      fact amountSource "Gesetzlich maßgebliche Betragsgrundlage für diese Vertragsart ist offen"
        (if a.statutoryAmountKindVerifiedForThisContract == .disputed then .disputed else .unknown)
    else euroAmountExceeds a.value)

theorem ceilingForAnEstablishedEuroAmount (cent : Nat) :
    (euroAmountExceeds ⟨cent,"EUR",.yes⟩).established = decide (limitInCent < cent) := by
  have affirmative : (Evidence.yes == Evidence.yes) = true := rfl
  by_cases exceeds : limitInCent < cent <;>
    simp [euroAmountExceeds, Guard.check, Guard.established, affirmative, exceeds]

structure CrowdfundingAssessment where
  reference : LoanRef
  testedAt : Moment
  eu20201503AppliesToThisSpecificTransaction : Evidence := .unknown
  deriving Repr

def CrowdfundingAssessment.applies (r : CrowdfundingAssessment) (c : ConsumerLoanScope.Context) : Guard :=
  c.sameLoan r.reference crowdfundingSource "Prüfung der EU-Schwarmfinanzierung" (
    if c.relevantTimeEstablished == .yes && sameTime c.atTime r.testedAt then
      fact crowdfundingSource "Verordnung (EU) 2020/1503 ist auf genau den Abschluss rechtlich anwendbar"
        r.eu20201503AppliesToThisSpecificTransaction
    else fact crowdfundingSource "Anwendbarkeit der Verordnung (EU) 2020/1503 beim konkret bezeichneten Abschluss ist offen" .unknown)

structure StartupCase where
  transaction : Transaction
  purpose : StartupPurpose
  amount : Option ThresholdAmount := none
  crowdfunding : Option CrowdfundingAssessment := none
  deriving Repr

def StartupCase.context (c : StartupCase) : ConsumerLoanScope.Context := c.transaction.context

def StartupCase.baseline (c : StartupCase) : Guard :=
  .all [c.transaction.qualifies,c.purpose.applies c.context]

def StartupCase.exceeds (c : StartupCase) : Guard :=
  match c.amount with
  | some amount => amount.exceeds c.transaction
  | none => fact amountSource "Nettodarlehensbetrag oder Barzahlungspreis der konkreten Gewährung" .unknown

def StartupCase.crowdfundingApplies (c : StartupCase) : Guard :=
  match c.crowdfunding with
  | some s => s.applies c.context
  | none => fact crowdfundingSource "Konkret beurteilte Anwendbarkeit der Verordnung (EU) 2020/1503 bleibt offen" .unknown

def StartupCase.extension (c : StartupCase) (target : CreditProvision) : Guard := .all [
  c.baseline,
  .check "Geprüfter Schutz gehört tatsächlich zu den gegenwärtig vorhandenen §§ 491 bis 512 und ist sachlich bezeichnet"
    (target.inStartupRange && !target.part.isEmpty),
  .deny c.exceeds,.deny c.crowdfundingApplies]

def StartupCase.deliveryFormRequired (c : StartupCase)
    (retrieval : Assessment InstalmentDeliveryContracts.RetrievalFile) : Guard :=
  match c.transaction with
  | .instalmentDelivery terms => .all [
    c.extension ConsumerCreditMandatoryProtection.deliveryWriting,
    .deny (retrieval.guard InstalmentDeliveryContracts.retrievalSource
      "Vollständiger Abruf und Wiedergabemöglichkeit bei diesem konkreten Vertragsschluss" (·.applies terms))]
  | _ => .bottom

private def branch (id text : String) (c : StartupCase) (sources : List String) (g : Guard) : Branch String :=
  ⟨"startup-credit-" ++ id,sources,c.context.subject,text,g,if g.established then c.context.timeMark else none⟩

def extensionRule (c : StartupCase) (p : CreditProvision) : Branch String :=
  branch "concrete-protection-extends-to-founder"
    s!"Die Schutzvorschrift {p.label} ist für dieses Gründungsgeschäft nach § 513 in ihrer konkreten gesetzlichen Reichweite heranzuziehen."
    c [extensionSource,instrumentSource] (c.extension p)

def instrumentRule (c : StartupCase) : Branch String :=
  branch "founder-transaction-qualifies"
    "Die geprüfte Vertragsart und der Abschluss zum Zweck der Aufnahme der bezeichneten Tätigkeit sind der Gründungsperson zugeordnet."
    c [extensionSource,instrumentSource] c.baseline

def deliveryWritingRule (c : StartupCase)
    (retrieval : Assessment InstalmentDeliveryContracts.RetrievalFile) : Branch String :=
  branch "writing-for-founders-instalment-delivery"
    "Aus § 513 in Verbindung mit § 510 Abs. 1 folgt für diesen Ratenlieferungsvertrag die Schriftformpflicht."
    c [extensionSource,instrumentSource,InstalmentDeliveryContracts.formalSource,InstalmentDeliveryContracts.retrievalSource]
    (c.deliveryFormRequired retrieval)

def aboveThresholdRule (c : StartupCase) : Branch String :=
  branch "protection-extension-excluded-by-amount"
    "Der Nettodarlehensbetrag oder Barzahlungspreis des Gründungsgeschäfts übersteigt 75 000 Euro. § 513 erweitert die Schutzvorschriften hierfür nicht."
    c [amountSource] (.all [c.baseline,c.exceeds])

def meetsThresholdRule (c : StartupCase) : Branch String :=
  branch "amount-is-within-the-boundary"
    "Der konkret festgestellte Betrag übersteigt die gesetzliche Grenze von 75 000 Euro nicht."
    c [amountSource] (.all [c.baseline,.deny c.exceeds])

def euExceptionRule (c : StartupCase) : Branch String :=
  branch "protection-extension-excluded-by-crowdfunding"
    "Die Anwendbarkeit der Verordnung (EU) 2020/1503 auf dieses konkrete Gründungsgeschäft sperrt die Erweiterung nach § 513."
    c [crowdfundingSource] (.all [c.baseline,c.crowdfundingApplies])

namespace Examples

open InstalmentDeliveryContracts.Examples (together m)

private def launch : LoanRef := ⟨"Existenzdarlehen E1","Bank L","Gründerin G"⟩
private def loan : ConsumerLoanScope.Context :=
  ⟨launch,m 3,m 20,.concluded,.given .yes,.given .no,.yes,.yes,.yes⟩
private def purpose (reference : LoanRef) : StartupPurpose :=
  ⟨reference,m 3,.independentProfession,.yes,.yes,.yes⟩
private def net (reference : LoanRef) (cent : Nat) : ThresholdAmount :=
  ⟨reference,m 3,.netCredit,⟨cent,"EUR",.yes⟩,.yes⟩
private def crowd (reference : LoanRef) (applies : Evidence) : CrowdfundingAssessment :=
  ⟨reference,m 3,applies⟩
private def c : StartupCase :=
  ⟨.loan loan,purpose launch,some (net launch 7500000),some (crowd launch .no)⟩
private def above : StartupCase := { c with amount := some (net launch 7500001) }
private def below : StartupCase := { c with amount := some (net launch 7499999) }
private def delivery : StartupCase :=
  ⟨.instalmentDelivery { together with transaction := { together.transaction with contract :=
      { together.transaction.contract with customerStatus := .given .no } } },
    purpose together.ref,some { net together.ref 240000 with kind := .cashPrice },some (crowd together.ref .no)⟩
private def aid : StartupCase :=
  let financing := ConsumerFinancingAidScope.Examples.ordinary
  let timed := { financing.context with atTime := m 3, asOf := m 20, borrowerRole := .given .no }
  ⟨.financingAid { financing with context := timed },purpose financing.context.reference,
    some (net financing.context.reference 2400000),some (crowd financing.context.reference .no)⟩
private def crowdfunded : StartupCase := { c with crowdfunding := some (crowd launch .yes) }
private def earlyAccess : InstalmentDeliveryContracts.RetrievalFile :=
  ⟨together.ref,m 3,.yes,.yes,.yes,.yes⟩
private def focus : CreditProvision := ⟨512,"","Satz 1"⟩
private def opens (r : Branch String) : Bool := !r.supported && !r.guard.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem exactEuroBoundaryForTheAlreadyGrantedStartupLoan :
    (instrumentRule c).supported = true ∧
    (extensionRule c focus).supported = true ∧ (meetsThresholdRule c).supported = true ∧
    (extensionRule below focus).supported = true ∧
    (extensionRule above focus).guard.established false = true ∧ (aboveThresholdRule above).supported = true ∧
    opens (extensionRule {c with amount := none} focus) = true ∧
    opens (extensionRule {c with amount := some { net launch 7500001 with testedAt := m 4 }} focus) = true := by decide

theorem fundingAndDeliveryExtendOnlyForAnActualNaturalPersonsStart :
    (extensionRule c focus).supported = true ∧
    (extensionRule aid focus).supported = true ∧
    (extensionRule delivery ⟨510,"","Abs. 1 Satz 1"⟩).supported = true ∧
    (extensionRule { c with purpose := { (purpose launch) with naturalPerson := .no } } focus).guard.established false = true ∧
    (extensionRule { c with purpose := { (purpose launch) with isStartingThisSpecificActivity := .no } } focus).guard.established false = true ∧
    (extensionRule c ⟨509,"","Satz 1"⟩).guard.established false = true ∧
    opens (extensionRule {delivery with amount := some (net together.ref 240000)} focus) = true := by decide

theorem euCrowdfundingExceptionIsIndependentAndLimitedToThisTransaction :
    (extensionRule crowdfunded focus).guard.established false = true ∧
    (euExceptionRule crowdfunded).supported = true ∧ (meetsThresholdRule crowdfunded).supported = true ∧
    opens (extensionRule { c with crowdfunding := some (crowd { launch with loan := "Fremde Finanzierung" } .yes) } focus) = true ∧
    opens (extensionRule { c with crowdfunding := none } focus) = true := by decide

theorem theFounderExtensionDeterminesTheActualDeliveryFormObligation :
    (deliveryWritingRule delivery (.absent .yes)).supported = true ∧
    (deliveryWritingRule delivery (.recorded earlyAccess)).guard.established false = true ∧
    opens (deliveryWritingRule delivery .unknown) = true ∧
    (deliveryWritingRule { delivery with amount := some { net together.ref 7500001 with
      kind := .cashPrice } } (.absent .yes)).guard.established false = true := by decide

private def demo (id description : String) (c : StartupCase) (results : List (Branch String)) : PackageCase :=
  ⟨"EX-" ++ id,description,results,c.context.evaluationMark,[],
    ["Ermittelt wird der persönliche und betragsbezogene Anwendungsbereich nach § 513. Die vollständige Prüfung der jeweiligen Zielvorschrift bleibt eigenständig."]⟩

def package : Package := {
  id := "startup-credit-protection",
  title := "§ 513 BGB: Schutzumfang für Existenzgründer",
  cases := [
    demo "EXAKT-75000-EURO" "Der natürlichen Person wurde zur erstmaligen Aufnahme selbständiger Tätigkeit ein Darlehen von genau 75 000 Euro gewährt. Eine gesonderte Prüfung schließt die Anwendbarkeit der EU-Verordnung aus."
      c [instrumentRule c,extensionRule c focus,meetsThresholdRule c],
    demo "EIN-CENT-OBERHALB" "Bei sonst gleichen Prämissen liegt der festgestellte Nettodarlehensbetrag einen Cent oberhalb der Höchstgrenze."
      above [extensionRule above focus,aboveThresholdRule above],
    demo "EIN-CENT-UNTERHALB" "Bei sonst gleichen Prämissen liegt der Betrag einen Cent unter der Grenze."
      below [extensionRule below focus,meetsThresholdRule below],
    demo "RECHTSFORM-KEINE-NATUERLICHE-PERSON" "Darlehensnehmer ist nach der Prämisse eine Gesellschaft. Die Unterstützung der aufnehmenden natürlichen Person ist nicht einschlägig."
      c [extensionRule { c with purpose := { (purpose launch) with naturalPerson := .no } } focus],
    demo "SCHON-LAUFENDE-TAETIGKEIT" "Die Tätigkeit ist schon aufgenommen. Der Zweck einer Neuaufnahme ist für diesen Kredit widerlegt."
      c [extensionRule { c with purpose := { (purpose launch) with isStartingThisSpecificActivity := .no } } focus],
    demo "FINANZIERUNGSHILFE-ZUR-AUFNAHME" "Der entsprechend bezeichnete Zahlungsaufschub und sein maßgeblicher Betrag dienen der erstmaligen selbständigen Tätigkeit."
      aid [instrumentRule aid,extensionRule aid focus],
    demo "RATENLIEFERUNG-BARZAHLUNGSPREIS" "Der zur Aufnahme geschlossene Vertrag erfüllt einen der Ratenlieferungstatbestände. Der konkret maßgebliche Barzahlungspreis ist unterhalb der Grenze."
      delivery [instrumentRule delivery,extensionRule delivery ⟨510,"","Abs. 1 Satz 1"⟩,
        deliveryWritingRule delivery (.absent .yes)],
    demo "VOLLSTAENDIGER-ABRUF-BEI-GRUENDUNGSVERTRAG" "Die persönliche Erweiterung greift. Abruf der vollständigen Bedingungen und deren Speicherung sind bei Abschluss belegt."
      delivery [extensionRule delivery ⟨510,"","Abs. 1 Satz 1"⟩,deliveryWritingRule delivery (.recorded earlyAccess)],
    demo "BETRAGSGRUNDLAGE-RATENLIEFERUNG-OFFEN" "Für denselben Vertrag weist die Akte einen Darlehensbetrag aus. Der rechtlich maßgebliche Barzahlungspreis bleibt offen."
      delivery [extensionRule {delivery with amount := some (net together.ref 240000)} focus],
    demo "EU-SCHWARMFINANZIERUNG" "Die Verordnung (EU) 2020/1503 ist nach der genau zugeordneten Prüfung einschlägig. Der Betrag allein wäre im Geltungsbereich."
      crowdfunded [euExceptionRule crowdfunded,extensionRule crowdfunded focus,meetsThresholdRule crowdfunded],
    demo "EU-PRUEFUNG-FREMDER-VERTRAG" "Das Gutachten zur Schwarmfinanzierungsverordnung bezeichnet einen anderen Vertrag."
      c [extensionRule {c with crowdfunding := some (crowd {launch with loan := "Fremde Finanzierung"} .yes)} focus],
    demo "BETRAG-OFFEN" "Der rechtlich maßgebliche Betrag für die Grenze ist noch nicht festgestellt."
      c [extensionRule { c with amount := none } focus]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.StartupCreditProtection
