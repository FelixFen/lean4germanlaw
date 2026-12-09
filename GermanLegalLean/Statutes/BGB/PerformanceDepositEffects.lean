import GermanLegalLean.Statutes.BGB.PerformanceDeposit
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.PerformanceDepositEffects

open PerformanceBreach (Occurrence Record)
open PerformanceDeposit (WithdrawalAssessment)

abbrev referralSource := "bgb.379.1.1.refer-creditor-to-returnable-deposit"
abbrev riskSource := "bgb.379.2.1.creditor-bears-risk-while-deposited"
abbrev interestSource := "bgb.379.2.1.no-interest-while-deposited"
abbrev usesSource := "bgb.379.2.1.no-compensation-for-unobtained-uses"
abbrev returnFictionSource := "bgb.379.3.1.return-treats-deposit-as-not-made"
abbrev officeProofSource := "bgb.380.1.office-requires-or-accepts-debtor-declaration"
abbrev hypotheticalSource := "bgb.380.1.right-to-demand-declaration-under-counterfactual-performance-conditions"
abbrev costSource := "bgb.381.1.deposit-costs-borne-by-creditor"
abbrev costExceptionSource := "bgb.381.1.debtor-withdrawal-excludes-creditor-cost-rule"
abbrev expirySource := "bgb.382.1.creditor-right-expires-thirty-years-after-notice"
abbrev filingSource := "bgb.382.1.timely-report-prevents-expiry"
abbrev specialReturnSource := "bgb.382.1.debtor-may-withdraw-despite-waiver"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (condition : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, condition, if condition.established then time else none⟩

structure DepositKey where
  debt : CreditorDefault.Performance
  deposit : String
  object : String
  office : String
  deriving BEq, Repr

def DepositKey.ofCase (r : WithdrawalAssessment) : DepositKey :=
  ⟨r.context.matter.key, r.context.submission.deposit, r.context.submission.object, r.context.submission.publicOffice⟩

def DepositKey.label (key : DepositKey) : String := key.deposit ++ " · " ++ key.debt.obligation

private def sameDeposit (a b : WithdrawalAssessment) : Bool :=
  DepositKey.ofCase a == DepositKey.ofCase b &&
    a.context.submission.reachedOffice.atTime == b.context.submission.reachedOffice.atTime &&
    a.context.matter.created.atTime == b.context.matter.created.atTime

structure NoticeReceipt where
  key : DepositKey
  noticeId : String
  original : PerformanceDeposit.Notice
  earliestRelevantReceiptEstablished : Evidence := .unknown
  deriving Repr

def NoticeReceipt.bound (n : NoticeReceipt) (r : WithdrawalAssessment) : Guard := .all [
  .check "Anzeigebefund ist der Forderung, Hinterlegung und dem konkreten Anzeigedokument zugeordnet"
    (n.key == DepositKey.ofCase r && n.original.deposit == r.context.submission.deposit &&
      n.original.key == r.context.matter.key && !n.noticeId.isEmpty && !n.original.recipient.isEmpty),
  n.original.delivered.observed r.context.matter.asOf "Anzeige wurde vom maßgeblichen Empfänger tatsächlich empfangen" [expirySource],
  .check "Empfang der Anzeige war bei oder nach der konkreten Hinterlegung"
    (r.context.submission.reachedOffice.atTime ≤ n.original.delivered.atTime),
  premise expirySource "Empfänger ist für diese Gläubigerposition rechtlich maßgeblich"
    n.original.recipientRepresentsThisCreditor,
  premise expirySource "Inhalt der konkreten Anzeige betrifft rechtlich diese Hinterlegung"
    n.original.legallyEffectiveDepositNotice,
  premise expirySource "Der bezeugte Empfang ist der für die Dreißigjahresfrist ursprünglich maßgebliche Empfang"
    n.earliestRelevantReceiptEstablished]

inductive EndOfThirtyYears where
  | assessed (deposit noticeId : String) (receivedAt firstAfter : Tick) (legallyCorrectForThisNotice : Evidence)
  | calendar (received observedThrough : AvoidanceGrounds.Moment) (purpose : Deadlines.Purpose) (holidays : Deadlines.Holidays := [])
  | unknown | disputed
  deriving Repr

def EndOfThirtyYears.boundary (f : EndOfThirtyYears) (n : NoticeReceipt) (r : WithdrawalAssessment) : Option Tick × Guard :=
  let openEnd := premise expirySource "Die rechtlich einschlägige Grenze von 30 Jahren nach Anzeigeempfang ist offen" .unknown
  match f with
  | .assessed deposit noticeId receivedAt firstAfter qualified =>
    if !(deposit == n.key.deposit && noticeId == n.noticeId && receivedAt == n.original.delivered.atTime) then
      (none, openEnd)
    else if qualified == .disputed then
      (none, premise expirySource "Rechtlich einschlägige Fristbestimmung ist streitig" .disputed)
    else if qualified != .yes then (none, openEnd)
    else if firstAfter ≤ receivedAt then
      (none, premise expirySource "Belegtes Fristende und rechtlich einschlägiger Anzeigeempfang widersprechen der notwendigen Reihenfolge" .disputed)
    else (some firstAfter, premise expirySource "Fristende für genau diesen Anzeigeempfang ist rechtlich bestimmt" qualified)
  | .calendar received through purpose holidays =>
    let binding := Guard.check "Kalendertage gehören zum wirklichen Anzeigeempfang und zum Belegstand dieser Hinterlegung"
      (received.tick? == some n.original.delivered.atTime && through.tick? == some r.context.matter.asOf)
    if !binding.established then (none, openEnd)
    else
      match (Deadlines.evaluate .statute (.period received.day .event (.years 30) purpose) holidays).firstAfter? with
      | none => (none, openEnd)
      | some boundary =>
        let atMidnight : AvoidanceGrounds.Moment := ⟨boundary, 0⟩
        match atMidnight.tick? with
        | none => (none, openEnd)
        | some firstAfter => (some firstAfter, .all [binding, .check
            (s!"30 Jahre ab empfangener Anzeige, erster Tag nach Fristablauf {Deadlines.dateText boundary}") true])
  | .unknown => (none, openEnd)
  | .disputed => (none, premise expirySource "Fristende nach dem Anzeigeempfang ist streitig" .disputed)

structure CreditorFiling where
  key : DepositKey
  who : String
  submitted : Occurrence
  concernsThisCreditorPosition : Evidence := .unknown
  legallySufficientReporting : Evidence := .unknown
  deriving Repr

def CreditorFiling.timely (f : CreditorFiling) (r : WithdrawalAssessment) (firstAfter : Tick) : Guard := .all [
  .check "Meldung wurde vom bezeichneten Berechtigten für dieselbe Hinterlegung bei genau dieser Stelle vorgenommen"
    (f.key == DepositKey.ofCase r && !f.who.isEmpty),
  f.submitted.observed r.context.matter.asOf "Tatsächliche Meldung des Gläubigers bei der Hinterlegungsstelle" [filingSource],
  .check "Meldung liegt nach Einlegung und vor dem ersten Zeitpunkt nach dem Fristablauf"
    (r.context.submission.reachedOffice.atTime ≤ f.submitted.atTime && f.submitted.atTime < firstAfter),
  premise filingSource "Erklärende Person ist in Bezug auf das betroffene Gläubigerrecht zur Meldung befugt"
    f.concernsThisCreditorPosition,
  premise filingSource "Die konkrete bei der Stelle vorgenommene Meldung ist nach § 382 rechtlich ausreichend"
    f.legallySufficientReporting]

structure FilingLedger where
  entries : List CreditorFiling := []
  verifiedCompleteThrough : Option Tick := none
  legallyCompleteThroughBoundary : Evidence := .unknown
  deriving Repr

def FilingLedger.anyTimely (f : FilingLedger) (r : WithdrawalAssessment) (firstAfter : Tick) : Guard :=
  let timelyAcceptance := r.closures.filterMap fun c =>
    match c.kind with
    | .byCreditorAcceptance .. => some (Guard.all [r.closureCondition c,
        .check "Wirksame Annahmeerklärung bei der Hinterlegungsstelle erfolgte vor Fristablauf" (c.appeared.atTime < firstAfter)])
    | _ => none
  let rest := premise filingSource "Weitere rechtzeitige Meldung ist nach der Aktenlage möglich"
    (match f.verifiedCompleteThrough with
     | some through => if firstAfter ≤ through && through ≤ r.context.matter.asOf then absentEvidence f.legallyCompleteThroughBoundary else .unknown
     | none => .unknown)
  .any (f.entries.map (·.timely r firstAfter) ++ timelyAcceptance ++ [rest])

structure DormantDeposit where
  context : WithdrawalAssessment
  notice : NoticeReceipt
  term : EndOfThirtyYears := .unknown
  filing : FilingLedger := {}
  depositStillAvailableAtExpiry : Evidence := .unknown
  deriving Repr

def DormantDeposit.money (f : DormantDeposit) : Guard := premise expirySource "Betroffen ist der hinterlegte Geldbetrag"
  (match f.context.context.submission.kind with
   | .money => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)

def DormantDeposit.deadline (f : DormantDeposit) : Option Tick × Guard := f.term.boundary f.notice f.context

def DormantDeposit.timelyFiling (f : DormantDeposit) : Guard := .all [
  f.context.context.valid filingSource, f.money, f.notice.bound f.context, f.deadline.2,
  match f.deadline.1 with
  | none => premise filingSource "Fristgrenze der einschlägigen Meldung bleibt offen" .unknown
  | some firstAfter => f.filing.anyTimely f.context firstAfter]

def DormantDeposit.expired (f : DormantDeposit) : Guard := .all [
  f.context.context.valid expirySource, f.money, f.notice.bound f.context, f.deadline.2,
  premise expirySource "Der hinterlegte Betrag und das bisherige Gläubigerrecht bestanden in der zu prüfenden Lage bis zum Fristende"
    f.depositStillAvailableAtExpiry,
  match f.deadline.1 with
  | none => premise expirySource "Ablauf der Frist und rechtzeitige Meldung bleiben offen" .unknown
  | some firstAfter => .all [.check "Der maßgebliche Zeitpunkt liegt bei oder nach dem Fristablauf"
        (firstAfter ≤ f.context.context.matter.asOf),
      .deny (f.filing.anyTimely f.context firstAfter)]]

def DormantDeposit.specialRight (f : DormantDeposit) : Guard := .all [f.expired,
  premise specialReturnSource "Derselbe Geldbetrag liegt zum Bewertungszeitpunkt noch bei der Hinterlegungsstelle"
    f.context.sameDepositStillHeld]

def DormantDeposit.rules (f : DormantDeposit) : List (Branch String) :=
  let key := DepositKey.ofCase f.context
  [finding "creditor-right-to-deposited-amount-expired" [expirySource] key.label
      "Nach Ablauf von dreißig Jahren seit dem maßgeblichen Empfang der Anzeige ist das Recht auf den hinterlegten Geldbetrag mangels rechtzeitiger Meldung erloschen."
      f.expired f.deadline.1,
   finding "creditor-reported-to-office-within-thirty-year-period" [filingSource] key.label
      "Die rechtzeitige Meldung des Gläubigers bei der zuständigen Hinterlegungsstelle verhindert das Erlöschen nach § 382."
      f.timelyFiling,
   finding "debtor-special-withdrawal-after-creditor-right-expired" [specialReturnSource] key.label
      "Wegen Erlöschens des Gläubigerrechts kann der Schuldner den noch hinterlegten Geldbetrag auch bei vorausgegangenem Rücknahmeverzicht zurücknehmen."
      f.specialRight f.deadline.1]

inductive WithdrawalPath where
  | regular (before : WithdrawalAssessment)
  | afterExpiry (before : DormantDeposit)
  | unknown | disputed
  deriving Repr

structure ActualWithdrawal where
  key : DepositKey
  byDebtor : String
  returned : Occurrence
  actualReturnLegallyBelongsToThisDeposit : Evidence := .unknown
  assessmentCoversImmediatelyBeforeReturn : Evidence := .unknown
  path : WithdrawalPath := .unknown
  deriving Repr

def ActualWithdrawal.observed (a : ActualWithdrawal) (r : WithdrawalAssessment) (source : String) : Guard := .all [
  .check "Rückgabe betrifft dieselbe Sache, Hinterlegungsstelle und Schuld und ist dem Schuldner zugerechnet"
    (a.key == DepositKey.ofCase r && a.byDebtor == r.context.matter.key.debtor &&
      r.context.submission.reachedOffice.atTime ≤ a.returned.atTime),
  a.returned.observed r.context.matter.asOf "Die konkret bezeichnete hinterlegte Sache wurde tatsächlich zurückgenommen" [source],
  premise source "Die tatsächliche Rücknahme ist gerade dieser fortbestehenden Hinterlegung rechtlich zugeordnet"
    a.actualReturnLegallyBelongsToThisDeposit]

def ActualWithdrawal.prestate (a : ActualWithdrawal) (before current : WithdrawalAssessment) (source : String) : Guard := .all [
  .check "Historische Rücknahmelage gehört exakt zu dieser Hinterlegung im Zeitpunkt der tatsächlich vollzogenen Rücknahme"
    (sameDeposit before current && before.context.matter.asOf == a.returned.atTime),
  premise source "Bei möglicher gleicher Zeitmarke ist der Rechtszustand unmittelbar vor der Rücknahme maßgeblich"
    a.assessmentCoversImmediatelyBeforeReturn]

def ActualWithdrawal.ordinaryReturn (a : ActualWithdrawal) (r : WithdrawalAssessment) : Guard := .all [
  a.observed r returnFictionSource,
  match a.path with
  | .regular prior => .all [a.prestate prior r returnFictionSource, prior.canExercise]
  | .afterExpiry _ => .check "Rücknahme erfolgte über das eigene Sonderrecht des § 382" false
  | .unknown => premise returnFictionSource "Rechtsgrund der vollzogenen Rücknahme ist offen" .unknown
  | .disputed => premise returnFictionSource "Rechtsgrund der vollzogenen Rücknahme ist streitig" .disputed]

def ActualWithdrawal.specialReturn (a : ActualWithdrawal) (r : WithdrawalAssessment) : Guard := .all [
  a.observed r specialReturnSource,
  match a.path with
  | .afterExpiry prior => .all [a.prestate prior.context r specialReturnSource, prior.specialRight, .deny prior.context.insolvent]
  | .regular _ => .check "Rücknahme erfolgte über das fortbestehende ordentliche Recht" false
  | .unknown => premise specialReturnSource "Rechtsgrund der vollzogenen Rücknahme ist offen" .unknown
  | .disputed => premise specialReturnSource "Rechtsgrund der vollzogenen Rücknahme ist streitig" .disputed]

structure InterimEffects where
  context : WithdrawalAssessment
  taken : Record ActualWithdrawal := {}
  deriving Repr

def InterimEffects.whileReturnable (f : InterimEffects) (source : String) : Guard :=
  let witnessedReturn := f.taken.guard "Tatsächliche Rücknahme genau dieser hinterlegten Sache" [source]
    (fun a => a.observed f.context source)
  let coherent :=
    if f.context.sameDepositStillHeld == .yes && witnessedReturn.established then
      premise source "Die gleichzeitigen Belege für frei fortbestehende Hinterlegung und bereits vollzogene Rücknahme widersprechen sich" .disputed
    else .top
  .all [f.context.outstanding source, coherent]

def InterimEffects.takenRegularly (f : InterimEffects) : Guard :=
  f.taken.guard "Tatsächlich vollzogene ordentliche Rücknahme" [returnFictionSource]
    (fun a => a.ordinaryReturn f.context)

def InterimEffects.takenBySpecialRight (f : InterimEffects) : Guard :=
  f.taken.guard "Tatsächlich vollzogene Sonderrücknahme nach § 382" [specialReturnSource]
    (fun a => a.specialReturn f.context)

def InterimEffects.rules (f : InterimEffects) : List (Branch String) :=
  let key := (DepositKey.ofCase f.context).label
  let eventStart := f.context.receiptRoute.legalStart f.context.context
  [finding "debtor-may-refer-to-returnable-deposit" [referralSource] key
      "Der Schuldner kann den Gläubiger auf die weiterhin rücknehmbare hinterlegte Sache verweisen."
      (f.whileReturnable referralSource) eventStart,
   finding "creditor-bears-risk-while-returnably-deposited" [riskSource] key
      "Für die Zeit der fortbestehenden rücknehmbaren Hinterlegung trägt der Gläubiger die Gefahr."
      (f.whileReturnable riskSource) eventStart,
   finding "no-interest-while-returnably-deposited" [interestSource] key
      "Solange die konkrete Sache rücknehmbar hinterlegt ist, schuldet der Schuldner aus der betroffenen Verpflichtung keine Zinsen."
      (f.whileReturnable interestSource) eventStart,
   finding "no-compensation-for-unobtained-uses-while-returnably-deposited" [usesSource] key
      "Solange die Sache rücknehmbar hinterlegt ist, schuldet der Schuldner keinen Ersatz für nicht gezogene Nutzungen dieser Sache."
      (f.whileReturnable usesSource) eventStart,
   finding "ordinary-return-treats-deposit-as-not-made" [returnFictionSource] key
      "Durch die vollzogene ordentliche Rücknahme gilt die Hinterlegung als nicht erfolgt."
      f.takenRegularly (f.taken.selected.map (·.returned.atTime)),
   finding "actual-withdrawal-under-special-right" [specialReturnSource] key
      "Der Schuldner hat das Sonderrücknahmerecht nach § 382 tatsächlich ausgeübt."
      f.takenBySpecialRight (f.taken.selected.map (·.returned.atTime))]

structure OfficeRequirements where
  key : DepositKey
  assessedAt : Tick
  legalBasis : String
  accountOfApplicableOfficeRulesEstablished : Evidence := .unknown
  debtorAcknowledgmentRequired : Evidence := .unknown
  debtorAcknowledgmentSufficient : Evidence := .unknown
  deriving Repr

def OfficeRequirements.qualifies (r : OfficeRequirements) (d : WithdrawalAssessment) : Guard :=
  if r.key != DepositKey.ofCase d || r.assessedAt != d.context.matter.asOf || r.legalBasis.isEmpty then
    premise officeProofSource "Für diese Hinterlegungsstelle und diesen Zeitpunkt maßgebliche Verfahrensbestimmung ist offen" .unknown
  else .all [premise officeProofSource "Für die konkrete Stelle geltende Verfahrensbestimmungen sind dem Fall rechtlich zugeordnet"
      r.accountOfApplicableOfficeRulesEstablished,
    .any [premise officeProofSource "Die anerkennende Schuldnererklärung ist für den Nachweis der Empfangsberechtigung erforderlich"
        r.debtorAcknowledgmentRequired,
      premise officeProofSource "Die anerkennende Schuldnererklärung ist als solcher Nachweis genügend"
        r.debtorAcknowledgmentSufficient]]

structure CounterfactualRight where
  key : DepositKey
  claimant : String
  atTime : Tick
  otherwiseCouldDemandThisPerformance : Evidence := .unknown
  deriving Repr

def CounterfactualRight.applies (r : CounterfactualRight) (d : WithdrawalAssessment) : Guard :=
  if r.key != DepositKey.ofCase d || r.claimant != d.context.matter.key.creditor || r.atTime != d.context.matter.asOf then
    premise hypotheticalSource "Hypothetische Leistungsberechtigung zu genau dieser Anspruchsbeziehung ist offen" .unknown
  else premise hypotheticalSource "Ohne die Hinterlegung wäre der benannte Gläubiger zur Forderung der Leistung in genau diesem Umfang berechtigt"
    r.otherwiseCouldDemandThisPerformance

structure RecognitionDemand where
  context : WithdrawalAssessment
  office : OfficeRequirements
  counterfactual : CounterfactualRight
  deriving Repr

def RecognitionDemand.base (f : RecognitionDemand) : Guard := .all [
  f.context.context.valid officeProofSource,
  premise officeProofSource "Genau die Hinterlegung, für die die Empfangsberechtigung zu belegen ist, besteht noch"
    f.context.sameDepositStillHeld,
  f.office.qualifies f.context]

def RecognitionDemand.entitlement (f : RecognitionDemand) : Guard := .all [f.base, f.counterfactual.applies f.context]

def RecognitionDemand.rules (f : RecognitionDemand) : List (Branch String) :=
  let key := (DepositKey.ofCase f.context).label
  [finding "debtors-recognition-required-or-sufficient-at-office" [officeProofSource] key
      "Nach den für diese Hinterlegungsstelle bezeugten Regeln ist die anerkennende Erklärung als Nachweis erforderlich oder genügend."
      f.base,
   finding "creditor-may-demand-recognition-if-otherwise-entitled-to-performance" [hypotheticalSource, officeProofSource] key
      "Unter den ohne Hinterlegung geltenden Leistungsvoraussetzungen kann der Gläubiger die konkrete anerkennende Erklärung verlangen."
      f.entitlement]

structure DepositCost where
  key : DepositKey
  description : String
  amountCent : Option Nat := none
  legallyCostsOfThisDeposit : Evidence := .unknown
  deriving Repr

structure DepositCostCase where
  history : InterimEffects
  cost : DepositCost
  deriving Repr

def DepositCostCase.scope (f : DepositCostCase) : Guard := .all [
  f.history.context.context.valid costSource,
  .check "Hinterlegungskosten sind der gleichen Hinterlegung und einem konkreten Aufwandsposten zugeordnet"
    (f.cost.key == DepositKey.ofCase f.history.context && !f.cost.description.isEmpty),
  premise costSource "Konkreter Aufwandsposten ist rechtlich Kosten gerade dieser Hinterlegung"
    f.cost.legallyCostsOfThisDeposit]

def DepositCostCase.withdrawn (f : DepositCostCase) : Guard :=
  let observed := f.history.taken.guard "Rücknahme derselben hinterlegten Sache" [costExceptionSource]
    (fun a => a.observed f.history.context costExceptionSource)
  if f.history.context.sameDepositStillHeld == .yes then
    if observed.established then premise costExceptionSource "Belege zu Fortbestehen und Rücknahme widersprechen sich" .disputed
    else premise costExceptionSource "Sache ist fortbestehend hinterlegt und wurde damit für diesen Befund noch nicht zurückgenommen" .no
  else .any [f.history.takenRegularly, f.history.takenBySpecialRight]

def DepositCostCase.rules (f : DepositCostCase) : List (Branch String) :=
  let key := (DepositKey.ofCase f.history.context).label
  let amount := f.cost.amountCent.map (fun x => s!" ({x} Cent)") |>.getD ""
  [finding "creditor-bears-costs-without-debtor-withdrawal" [costSource] key
      (s!"Die bezeichneten Hinterlegungskosten{amount} fallen im geprüften Stand dem Gläubiger zur Last.")
      (.all [f.scope, .deny f.withdrawn]),
   finding "debtor-return-exception-to-creditor-deposit-cost-rule" [costExceptionSource] key
      "Wegen der tatsächlich bewirkten Rücknahme durch den Schuldner greift die Gläubiger-Kostenzuordnung nach § 381 für diese Kosten nicht."
      (.all [f.scope, f.withdrawn]) (f.history.taken.selected.map (·.returned.atTime))]

namespace Examples

private def dated (label : String) (when : Tick) : Occurrence := ⟨label, when, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := { closed := .yes }

def debt : CreditorDefault.Performance := ⟨"Verbindlichkeit F", "Zahlung", "geschuldeter Geldbetrag", "Dora", "Franz"⟩
def submission : PerformanceDeposit.Submission := ⟨"Hinterlegung H", debt, "Bargeld G", .money, debt.debtor,
  "Hinterlegungsstelle X", dated "Tatsächliche Einlegung bei der Stelle" 20, .yes, .yes, .yes⟩
def legalGrounds : PerformanceDeposit.DepositGrounds := ⟨20, debt, .assessed .yes, .no, .no, .no, .no, .no⟩
def context : PerformanceDeposit.Facts := ⟨⟨debt, dated "Forderung entsteht" 10, 90, .yes, .yes⟩, submission, legalGrounds⟩
def postal : PerformanceDeposit.DeliveryRoute := .postal submission.deposit submission.object submission.publicOffice
  (dated "Beleg der Aufgabe zur Post" 15) .yes

def returnable : WithdrawalAssessment := ⟨context, [], .yes, .yes, postal, .closedOrNeverApplies .yes⟩
def stateAt (f : WithdrawalAssessment) (when : Tick) : WithdrawalAssessment :=
  { f with context := { f.context with matter := { f.context.matter with asOf := when } } }

def waiver : PerformanceDeposit.ClosureAct := ⟨"Verzicht W", submission.deposit, submission.publicOffice,
  .byDebtorWaiver debt.debtor, dated "Rechtswirksamer Verzicht bei der Stelle" 26, .yes, .yes, .unknown⟩
def accepted : PerformanceDeposit.ClosureAct := ⟨"Annahme A", submission.deposit, submission.publicOffice,
  .byCreditorAcceptance debt.creditor .yes, dated "Gläubiger zeigt Annahme der Stelle an" 50, .yes, .yes, .unknown⟩
def waived : WithdrawalAssessment := { returnable with closures := [waiver] }
def key : DepositKey := DepositKey.ofCase returnable

def actualNotice : NoticeReceipt := ⟨key, "Anzeige N",
  ⟨key.deposit, debt, debt.creditor, dated "Franz empfängt die Anzeige nachweislich" 30, .yes, .yes, .no⟩, .yes⟩
def dormant : DormantDeposit := ⟨waived, actualNotice, .assessed key.deposit actualNotice.noticeId 30 70 .yes,
  ⟨[], some 75, .yes⟩, .yes⟩
def filing : CreditorFiling :=
  ⟨key, debt.creditor, dated "Franz meldet sich bei der Hinterlegungsstelle" 69, .yes, .yes⟩

def interim : InterimEffects := ⟨returnable, absent⟩
def ordinaryActual : ActualWithdrawal := ⟨key, debt.debtor, dated "Sache ordnungsgemäß zurückgenommen" 45, .yes, .yes,
  .regular (stateAt returnable 45)⟩
def regularTaken : InterimEffects := ⟨{ returnable with sameDepositStillHeld := .no }, recorded ordinaryActual⟩
def specialActual : ActualWithdrawal := ⟨key, debt.debtor, dated "Geld über § 382 tatsächlich zurückgenommen" 84, .yes, .yes,
  .afterExpiry { dormant with context := stateAt waived 84 }⟩
def specialTaken : InterimEffects := ⟨{ waived with sameDepositStillHeld := .no }, recorded specialActual⟩

def officeReview : OfficeRequirements := ⟨key, 90, "Synthetische rechtliche Einordnung der örtlich maßgeblichen Verfahrensregeln", .yes, .no, .yes⟩
def counterfactual : CounterfactualRight := ⟨key, debt.creditor, 90, .yes⟩
def recognition : RecognitionDemand := ⟨waived, officeReview, counterfactual⟩
def fees : DepositCostCase := ⟨interim, ⟨key, "Zugeordnete Hinterlegungsgebühr", some 800, .yes⟩⟩

abbrev date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

def midnight (d : Deadlines.Date) : AvoidanceGrounds.Moment := ⟨d, 0⟩
def tick (d : Deadlines.Date) : Tick := (midnight d).tick?.getD 0
abbrev notificationDay := date 2000 2 29
abbrev firstAfterDay := date 2030 3 1

def longDeposit : PerformanceDeposit.Facts := {
  context with
  matter := ⟨debt, dated "Entstehung des Beispielsanspruchs" (tick (date 2000 2 22)), tick firstAfterDay, .yes, .yes⟩
  submission := { submission with reachedOffice := dated "Hinterlegung wenige Tage vor Anzeigeempfang" (tick (date 2000 2 26)) }
  grounds := { legalGrounds with reachedAt := tick (date 2000 2 26) }
}
def longState : WithdrawalAssessment := { returnable with context := longDeposit, receiptRoute := .direct .yes }
def longNotice : NoticeReceipt := { actualNotice with
  original := { actualNotice.original with delivered := dated "Tatsächlicher Empfang am Schalttag" (tick notificationDay) } }
def calendarDormant : DormantDeposit := {
  dormant with
  context := longState
  notice := longNotice
  term := .calendar (midnight notificationDay) (midnight firstAfterDay) .other
  filing := ⟨[], some (tick firstAfterDay), .yes⟩
}

def branch (rules : List (Branch String)) (id : String) : Guard :=
  ((rules.find? (·.id == id)).map (·.guard)).getD Guard.bottom

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem interimEffectsFollowReturnabilityEvenWhenPersonalExerciseIsSuspended :
  (interim.whileReturnable referralSource).established ∧
  (branch interim.rules "no-interest-while-returnably-deposited").established ∧
  (branch interim.rules "no-compensation-for-unobtained-uses-while-returnably-deposited").established ∧
  (({ interim with context := { returnable with insolvency := .active debt.debtor "I" (dated "Eröffnung" 34) .yes } }
      : InterimEffects).whileReturnable riskSource).established ∧
  (({ interim with context := waived } : InterimEffects).whileReturnable referralSource).established false ∧
  ((interim.rules.find? (·.id == "creditor-bears-risk-while-returnably-deposited")).bind (·.eventAt)) = some 15 := by decide

theorem onlyTheOrdinaryActualReturnTriggersTheSection379Fiction :
  regularTaken.takenRegularly.established ∧ interim.takenRegularly.established false ∧
  specialTaken.takenBySpecialRight.established ∧ specialTaken.takenRegularly.established false ∧
  ({ regularTaken with taken := recorded { ordinaryActual with
     key := { key with deposit := "fremde Hinterlegung" } } }).takenRegularly.established false := by decide

theorem officeConditionAndCounterfactualPerformanceEligibilityAreIndependent :
  recognition.entitlement.established ∧
  ({ recognition with office := { officeReview with debtorAcknowledgmentRequired := .yes, debtorAcknowledgmentSufficient := .no } }).entitlement.established ∧
  ({ recognition with counterfactual := { counterfactual with otherwiseCouldDemandThisPerformance := .no } }).entitlement.established false ∧
  unresolved ({ recognition with office := { officeReview with key := { key with office := "fremdes Amt" } } }).entitlement ∧
  unresolved ({ recognition with counterfactual := { counterfactual with atTime := 89 } }).entitlement := by decide

theorem provenReturnExcludesCreditorCostButAnApplicationDoesNot :
  (branch fees.rules "creditor-bears-costs-without-debtor-withdrawal").established ∧
  (branch ({ fees with history := regularTaken }).rules "debtor-return-exception-to-creditor-deposit-cost-rule").established ∧
  (branch ({ fees with history := specialTaken }).rules "debtor-return-exception-to-creditor-deposit-cost-rule").established ∧
  (branch ({ fees with history := { interim with taken := {} } }).rules "creditor-bears-costs-without-debtor-withdrawal").established ∧
  unresolved (branch ({ fees with history := { interim with taken := recorded ordinaryActual } }).rules
    "creditor-bears-costs-without-debtor-withdrawal") := by decide

theorem expiryNeedsActualBoundNoticeAndTheEstablishedCutoff :
  dormant.expired.established ∧ dormant.specialRight.established ∧
  ({ dormant with context := stateAt waived 69, filing := {} }).expired.established false ∧
  unresolved ({ dormant with term := .assessed key.deposit actualNotice.noticeId 29 70 .yes }).expired ∧
  unresolved ({ dormant with term := .assessed key.deposit actualNotice.noticeId 30 70 .no }).expired ∧
  ({ dormant with notice := { actualNotice with original := { actualNotice.original with
     recipientRepresentsThisCreditor := .no } } }).expired.established false := by decide

theorem timelyFilingCanBeTheCreditorsAcceptanceButMustBeForThisDeposit :
  ({ dormant with filing := { dormant.filing with entries := [filing] } }).timelyFiling.established ∧
  ({ dormant with filing := { dormant.filing with entries := [filing] } }).expired.established false ∧
  ({ dormant with filing := { dormant.filing with entries := [{ filing with submitted := dated "Erst ab Fristablauf" 70 }] } }).expired.established ∧
  ({ dormant with filing := { dormant.filing with entries := [{ filing with key := { key with office := "fremdes Amt" } }] } }).expired.established ∧
  ({ dormant with context := { waived with closures := [waiver, accepted] } }).expired.established false ∧
  unresolved ({ dormant with filing := {} }).expired := by decide

theorem thirtyCalendarYearsHandleTheLeapDayAndTheFirstLateDay :
  calendarDormant.deadline.1 = some (tick firstAfterDay) ∧
  calendarDormant.expired.established ∧
  ({ calendarDormant with
    context := stateAt longState (tick (date 2030 2 28))
    term := .calendar (midnight notificationDay) (midnight (date 2030 2 28)) .other
  }).expired.established false := by decide

private def demo (id description : String) (c : WithdrawalAssessment) (rules : List (Branch String)) : PackageCase :=
  ⟨"pde-" ++ id, description, rules, some c.context.matter.asOf, [], []⟩

private def interimDemo (id description : String) (f : InterimEffects) : PackageCase :=
  demo id description f.context f.rules

private def recognitionDemo (id description : String) (f : RecognitionDemand) : PackageCase :=
  demo id description f.context f.rules

private def costDemo (id description : String) (f : DepositCostCase) : PackageCase :=
  demo id description f.history.context f.rules

private def dormantDemo (id description : String) (f : DormantDeposit) : PackageCase :=
  demo id description f.context f.rules

private def interimCases : List PackageCase := [
  interimDemo "still-returnable" "Die ordnungsgemäße Hinterlegung dauert fort. Das Rücknahmerecht wurde nicht ausgeschlossen. Die Wirkung reicht aufgrund der nachgewiesenen Postaufgabe bis t15 zurück." interim,
  interimDemo "insolvency-no-personal-exercise" "Das Rücknahmerecht wurde nicht ausgeschlossen. Ein laufendes Insolvenzverfahren sperrt die eigene Ausübung durch den Schuldner."
    { interim with context := { returnable with insolvency := .active debt.debtor "I" (dated "Eröffnung" 34) .yes } },
  interimDemo "withdrawal-excluded" "Der Schuldner hat bei der Hinterlegungsstelle wirksam auf Rücknahme verzichtet."
    { interim with context := waived },
  interimDemo "closure-record-open" "Ob eine wirksame Ausschlusserklärung eingegangen ist, kann wegen der offenen Akte nicht abschließend festgestellt werden."
    { interim with context := { returnable with closureRecordComplete := .unknown } },
  interimDemo "completed-ordinary-return" "Der Schuldner hat die konkrete Sache aufgrund des beim Vorgang fortbestehenden Rücknahmerechts tatsächlich zurückgenommen." regularTaken,
  interimDemo "return-filing-only" "Eine Anfrage nach Rücknahme ist vorhanden. Es ist ausdrücklich festgestellt, dass die Hinterlegungsstelle die Sache noch nicht zurückgegeben hat."
    { interim with taken := recorded { ordinaryActual with returned := ⟨"Rücknahme beantragt", 45, .no⟩ } },
  interimDemo "return-foreign-item" "Die ausgewählte Rücknahmeakte gehört einem anderen Hinterlegungsgegenstand an."
    { regularTaken with taken := recorded { ordinaryActual with key := { key with object := "Andere Sache" } } },
  interimDemo "returned-by-expiry-special-right" "Die Rücknahme erfolgte nach Erlöschen des Gläubigerrechts aufgrund des besonderen § 382-Tatbestands trotz vorherigen Verzichts." specialTaken]

private def recognitionCases : List PackageCase := [
  recognitionDemo "office-sufficient" "Eine für diese Stelle bezeugte Regel lässt das Anerkenntnis des Schuldners als genügenden Nachweis zu. Ohne Hinterlegung wäre der Gläubiger zur Forderung der Leistung berechtigt." recognition,
  recognitionDemo "office-required" "Nach der rechtlich bezeugten Verfahrensregel ist das Anerkenntnis notwendig, aber für sich allein noch nicht hinreichend."
    { recognition with office := { officeReview with debtorAcknowledgmentRequired := .yes, debtorAcknowledgmentSufficient := .no } },
  recognitionDemo "office-neither" "Nach der zugeordneten Regel ist diese Erklärung weder notwendig noch genügend, um die Empfangsberechtigung nachzuweisen."
    { recognition with office := { officeReview with debtorAcknowledgmentSufficient := .no } },
  recognitionDemo "no-hypothetical-performance-right" "Die erkannte Anforderung der Stelle bleibt bestehen. Der Gläubiger wäre ohne die Hinterlegung zur Forderung der Leistung noch nicht berechtigt."
    { recognition with counterfactual := { counterfactual with otherwiseCouldDemandThisPerformance := .no } },
  recognitionDemo "office-requirement-foreign" "Die bezeugte Regel betrifft eine andere Hinterlegungsstelle. Die Verfahrensgrundlage der empfangenden Stelle bleibt offen."
    { recognition with office := { officeReview with key := { key with office := "fremdes Amt" } } },
  recognitionDemo "counterfactual-at-other-date" "Der Befund zur hypothetischen Leistungsberechtigung ist für einen anderen Zeitpunkt getroffen."
    { recognition with counterfactual := { counterfactual with atTime := 89 } }]

private def costCases : List PackageCase := [
  costDemo "cost-without-withdrawal" "Die Gebühr ist genau dieser fortdauernden Hinterlegung zugeordnet. Der Schuldner hat noch nicht zurückgenommen." fees,
  costDemo "cost-after-ordinary-return" "Die ordentliche Rücknahme durch den Schuldner ist tatsächlich vollzogen. Die Kostenpflicht des Gläubigers nach § 381 entfällt für den konkret zugeordneten Aufwand."
    { fees with history := regularTaken },
  costDemo "cost-after-special-return" "Der Schuldner hat den hinterlegten Geldbetrag aufgrund des Sonderrechts nach § 382 tatsächlich zurückgenommen."
    { fees with history := specialTaken },
  costDemo "cost-with-conflicting-record" "Die Akte weist zugleich die unverändert fortbestehende Hinterlegung und eine vollzogene rechtlich zugeordnete Rücknahme durch den Schuldner aus."
    { fees with history := { interim with taken := recorded ordinaryActual } },
  costDemo "cost-foreign" "Der Aufwand betrifft ein anderes Hinterlegungsverfahren."
    { fees with cost := { fees.cost with key := { key with deposit := "fremde Hinterlegung" } } }]

private def expiryCases : List PackageCase := [
  dormantDemo "expired-after-actual-notice-waiver" "Der maßgebliche Anzeigeempfang ist belegt. Die Fristgrenze ist rechtlich bestimmt. Die vollständig geprüfte Meldeakte enthält keine rechtzeitige Meldung. Vorausgegangen ist ein wirksamer Verzicht." dormant,
  dormantDemo "late-notice-still-starts-period" "Die Anzeige wurde tatsächlich empfangen, obwohl ihre Unverzüglichkeit verneint ist. Für § 382 ist gerade dieser Empfang die bezeugte Fristgrundlage." dormant,
  dormantDemo "notice-only-dispatched" "Die Anzeige wurde abgesandt. Empfang und Zeitpunkt sind rechtlich noch nicht belegt."
    { dormant with notice := { actualNotice with original := { actualNotice.original with delivered := ⟨"Empfang offen", 30, .unknown⟩ } } },
  dormantDemo "notice-foreign-addressee" "Die Empfangsbestätigung stammt von einer Person, die die betroffene Gläubigerposition nachweislich nicht vertritt."
    { dormant with notice := { actualNotice with original := { actualNotice.original with recipientRepresentsThisCreditor := .no } } },
  dormantDemo "legal-boundary-mismatch" "Die vorgelegte Fristbestimmung gehört einem abweichenden Anzeigeempfang an."
    { dormant with term := .assessed key.deposit actualNotice.noticeId 31 70 .yes },
  dormantDemo "timely-report" "Der Gläubiger meldet sich wirksam bei der zuständigen Stelle vor dem ersten Zeitpunkt nach dem Fristablauf."
    { dormant with filing := { dormant.filing with entries := [filing] } },
  dormantDemo "late-report-at-boundary" "Die Meldung erfolgt genau am ersten Zeitpunkt nach dem Ablauf und liegt damit nicht mehr innerhalb der Frist."
    { dormant with filing := { dormant.filing with entries := [{ filing with submitted := dated "Meldung nach Fristablauf" 70 }] } },
  dormantDemo "report-at-different-office" "Die Meldung ist in einer anderen Akte bei einer anderen Hinterlegungsstelle verzeichnet."
    { dormant with filing := { dormant.filing with entries := [{ filing with key := { key with office := "fremdes Amt" } }] } },
  dormantDemo "creditor-acceptance-counts" "Der Gläubiger hat sich rechtzeitig durch eine wirksame Annahmeerklärung bei der für genau diese Hinterlegung zuständigen Hinterlegungsstelle gemeldet."
    { dormant with context := { waived with closures := [waiver, accepted] } },
  dormantDemo "filing-record-open" "Fristende und Anzeigeempfang sind bekannt. Die Meldeakte reicht nicht aus, um eine rechtzeitige Meldung zu verneinen."
    { dormant with filing := {} },
  dormantDemo "calendar-leap-day-first-late-day" "Der wirkliche Anzeigeempfang war am 29. Februar 2000. Der Befund rechnet mit der rechtlich bezeugten kalendertägigen Vergleichsgrundlage und dem ersten Tag nach Ablauf am 1. März 2030." calendarDormant,
  dormantDemo "calendar-still-last-day" "Bei unveränderter Anzeige am 29. Februar 2000 wird am letzten Tag des Fristlaufs vor dem Fristablauf geprüft."
    { calendarDormant with
      context := stateAt longState (tick (date 2030 2 28))
      term := .calendar (midnight notificationDay) (midnight (date 2030 2 28)) .other },
  dormantDemo "not-a-deposited-money-amount" "Die Hinterlegung betrifft ausschließlich eine Urkunde. Dieser §-382-Fallzweig bezieht sich auf den hinterlegten Geldbetrag."
    { dormant with context := { waived with context := { context with submission := { submission with kind := .otherDocument } } } }]

def cases : List PackageCase := interimCases ++ recognitionCases ++ costCases ++ expiryCases

end Examples

def package : Package := ⟨"performance-deposit-effects", "Wirkung, Kosten und Frist der Hinterlegung (§§ 379–382 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PerformanceDepositEffects
