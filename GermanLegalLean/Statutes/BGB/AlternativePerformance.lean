import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.AlternativePerformance

open PerformancePlaceAndTime (Case)
open PerformanceBreach (Occurrence LastAllowed Record)

abbrev debtorByDefault := "bgb.262.1.debtors-choice-in-doubt"
abbrev choiceToOtherParty := "bgb.263.1.1.choice-declared-to-other-party"
abbrev soleFromBeginning := "bgb.263.2.1.chosen-performance-alone-owed-from-beginning"
abbrev creditorExecutionChoice := "bgb.264.1.1.creditors-choice-in-enforcement"
abbrev debtorAlternativeBeforeReceipt := "bgb.264.1.1.debtor-may-perform-alternative-before-receipt"
abbrev promptCreditorChoice := "bgb.264.2.1.debtor-may-set-creditor-choice-deadline"
abbrev choiceTransfers := "bgb.264.2.2.choice-transfers-after-fruitless-deadline"
abbrev reduceOptions := "bgb.265.1.exclude-impossible-alternative"
abbrev responsibilityException := "bgb.265.2.exception-for-impossibility-attributable-to-other-party"

inductive Side where
  | debtor | creditor
  deriving Repr, BEq

def Side.opposite : Side → Side
  | .debtor => .creditor
  | .creditor => .debtor

def Side.person (s : Side) (c : Case) : String := match s with
  | .debtor => c.key.debtor
  | .creditor => c.key.creditor

structure OptionItem where
  id : String
  performance : String
  deriving Repr, BEq

inductive ChoiceRight where
  | assigned (side : Side) (legallyAssigned : Evidence)
  | inDoubt (statutoryDefaultApplies : Evidence)
  | outside (legallyOutsideEitherParty : Evidence)
  | unknown | disputed
  deriving Repr

structure AlternativeCase where
  case : Case
  options : List OptionItem
  onlyOneOwed : Evidence := .unknown
  optionsFullyEstablished : Evidence := .unknown
  chooser : ChoiceRight := .unknown
  deriving Repr

def AlternativeCase.scope (f : AlternativeCase) (source : String) : Guard :=
  let ids := f.options.map (·.id)
  let performances := f.options.map (·.performance)
  .all [f.case.scope source,
    .fact "Geschuldet ist je nach wirksamer Wahl eine der mehreren Alternativen" f.onlyOneOwed [source],
    .fact "Alle Alternativen der konkret bezeichneten Verbindlichkeit sind erfasst" f.optionsFullyEstablished [source],
    .fact "Alternativen brauchen mindestens zwei konkret bezeichnete verschiedene Leistungen"
      (if ids.length < 2 || ids.length != ids.eraseDups.length ||
          performances.length != performances.eraseDups.length || f.options.any (fun o => o.id.isEmpty || o.performance.isEmpty)
       then if f.optionsFullyEstablished == .yes then .disputed else .unknown else .yes) [source]]

def AlternativeCase.member (f : AlternativeCase) (target : String) (source : String) : Guard :=
  if f.options.any (·.id == target) then .top else
    .fact "Bezeichnete Leistung gehört zu den Alternativen des Schuldverhältnisses"
      (absentEvidence f.optionsFullyEstablished) [source]

def AlternativeCase.holder (f : AlternativeCase) (side : Side) (source : String) : Guard := .all [f.scope source,
  match f.chooser with
  | .assigned party legally => .all [.fact "Inhaber des Wahlrechts ist rechtlich bestimmt" legally [source],
      .check "Bezeichneter Inhaber hat das Wahlrecht für diese Leistung" (party == side)]
  | .inDoubt established => .all [.fact "Der gesetzliche Zweifelsfall des § 262 ist geprüft" established [debtorByDefault],
      .check "Im Zweifelsfall steht die Wahl dem Schuldner zu" (side == .debtor)]
  | .outside established => .fact "Wahlrecht liegt bei der hier genannten Partei"
      (absentEvidence established) [source]
  | .unknown => .fact "Wahlberechtigte Person ist noch offen" .unknown [source]
  | .disputed => .fact "Wahlberechtigte Person ist streitig" .disputed [source]]

private def finding (id : String) (f : AlternativeCase) (outcome : String) (sources : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"alternative-performance-" ++ id,sources,f.case.key.subject,outcome,g,if g.established then time else none⟩

def defaultChoiceRule (f : AlternativeCase) : Branch String := finding "debtor-is-default-chooser" f
  "Im gesetzlich geprüften Zweifelsfall steht das Wahlrecht dem Schuldner zu." [debtorByDefault]
  (.all [f.scope debtorByDefault, .fact "Gerade der gesetzliche Zweifelsfall ist einschlägig"
    (match f.chooser with
      | .inDoubt applicable => applicable
      | .assigned _ expresslyAssigned | .outside expresslyAssigned => absentEvidence expresslyAssigned
      | .unknown => .unknown
      | .disputed => .disputed) [debtorByDefault]])

structure ChoiceNotice where
  key : CreditorDefault.Performance
  issuer : String
  recipient : String
  option : String
  received : Occurrence
  legalChoiceOfThisPerformance : Evidence := .unknown
  deriving Repr

def ChoiceNotice.effective (a : ChoiceNotice) (f : AlternativeCase) (side : Side) (through : Tick) : Guard :=
  let src := choiceToOtherParty
  .all [f.holder side src, f.member a.option src,
    .check "Wahlerklärung betrifft genau diese Verpflichtung und ging an die andere Partei"
      (a.key == f.case.key && a.issuer == side.person f.case && a.recipient == side.opposite.person f.case),
    .check "Erklärungszugang ist dem Schuldverhältnis zeitlich zugeordnet"
      (f.case.created.atTime ≤ a.received.atTime && through ≤ f.case.asOf),
    a.received.observed through "Wirksamer Zugang der Wahlerklärung beim anderen Teil" [src],
    .fact "Erklärung wählt genau diese nachweislich noch wählbare Alternative" a.legalChoiceOfThisPerformance [src]]

def choiceRules (f : AlternativeCase) (a : ChoiceNotice) (side : Side) : List (Branch String) :=
  let chosen := a.effective f side f.case.asOf
  [finding "effective-declaration-to-other-party" f
    s!"Die wahlberechtigte Partei hat die Leistung {a.option} gegenüber der anderen Partei gewählt."
    [choiceToOtherParty] chosen (some a.received.atTime),
   finding "only-the-chosen-performance-was-owed-from-inception" f
    s!"{a.option} gilt ab Entstehung der Verbindlichkeit allein als geschuldet. Die Wahl wurde erst bei t={a.received.atTime} wirksam."
    [soleFromBeginning] chosen (some f.case.created.atTime)]

structure Execution where
  case : AlternativeCase
  start : Occurrence
  titleForThisAlternativeDebt : Evidence := .unknown
  debtorChoices : Record ChoiceNotice := {}
  deriving Repr

def Execution.openOnCommencement (x : Execution) : Guard :=
  let src := creditorExecutionChoice
  let f := x.case
  .all [f.holder .debtor src, x.start.observed f.case.asOf "Beginn der Zwangsvollstreckung" [src],
    .check "Vollstreckung setzt frühestens bei Entstehung des Schuldverhältnisses ein"
      (f.case.created.atTime ≤ x.start.atTime),
    .fact "Ein vollstreckbarer Titel erfasst diese alternative Verpflichtung und diese Parteien"
      x.titleForThisAlternativeDebt [src],
    .deny (x.debtorChoices.guard "Schuldner hat vor Beginn der Zwangsvollstreckung wirksam gewählt" [src] fun c =>
      .all [c.effective f .debtor x.start.atTime,
        .check "Die wirksame Wahl ging dem Vollstreckungsbeginn voraus" (c.received.atTime < x.start.atTime)])]

def executionAuthorizationRule (x : Execution) : Branch String :=
  finding "creditor-can-choose-a-performance-for-execution" x.case
    "Der Gläubiger darf die Zwangsvollstreckung nach seiner Wahl auf eine der geschuldeten Alternativen richten."
    [creditorExecutionChoice] x.openOnCommencement (some x.start.atTime)

structure ExecutionDirection where
  key : CreditorDefault.Performance
  pursuedBy : String
  option : String
  act : Occurrence
  legallyTargetsThisPerformance : Evidence := .unknown
  deriving Repr

def ExecutionDirection.binding (a : ExecutionDirection) (x : Execution) : Guard :=
  let src := creditorExecutionChoice
  let f := x.case
  .all [x.openOnCommencement, f.member a.option src,
    .check "Vollstreckungsrichtung gehört genau zur Verpflichtung und wird durch ihren Gläubiger bestimmt"
      (a.key == f.case.key && a.pursuedBy == f.case.key.creditor),
    a.act.observed f.case.asOf "Tatsächliche Wahl der Vollstreckungsrichtung" [src],
    .check "Gläubiger legt die Vollstreckungsrichtung ab dem maßgeblichen Beginn fest" (x.start.atTime ≤ a.act.atTime),
    .fact "Die Vollstreckung richtet sich wirksam auf genau diese Leistung" a.legallyTargetsThisPerformance [src]]

def executionDirectionRule (x : Execution) (a : ExecutionDirection) : Branch String :=
  finding "creditor-can-direct-execution-after-unexercised-choice" x.case
    s!"Der Gläubiger darf die Zwangsvollstreckung im geprüften Fall auf {a.option} richten."
    [creditorExecutionChoice] (a.binding x) (some a.act.atTime)

structure SelectedPerformanceReceipt where
  key : CreditorDefault.Performance
  option : String
  receivedBy : String
  occurred : Occurrence
  wholeOrPartReceived : Evidence := .unknown
  deriving Repr

structure AlternateSatisfaction where
  target : String
  paidBy : String
  act : Occurrence
  whollyPerformedAsOwed : Evidence := .unknown
  selectedReceipts : Record SelectedPerformanceReceipt := {}
  deriving Repr

def AlternateSatisfaction.beforeAnyReceipt (d : AlternateSatisfaction) (x : Execution) (a : ExecutionDirection) : Guard :=
  let src := debtorAlternativeBeforeReceipt
  .deny (d.selectedReceipts.guard "Gläubiger hatte die für die Vollstreckung gewählte Leistung ganz oder teilweise empfangen" [src] fun prior =>
    .all [.check "Empfang betrifft gerade diese gewählte Leistung und deren Gläubiger"
        (prior.key == x.case.case.key && prior.option == a.option && prior.receivedBy == x.case.case.key.creditor),
      prior.occurred.observed d.act.atTime "Tatsächlicher Empfang durch den Gläubiger" [src],
      .check "Empfang der ausgewählten Leistung liegt im geprüften Schuldverhältnis"
        (x.case.case.created.atTime ≤ prior.occurred.atTime),
      .fact "Vollständiger oder teilweiser Empfang ist konkret festgestellt" prior.wholeOrPartReceived [src]])

def AlternateSatisfaction.frees (d : AlternateSatisfaction) (x : Execution) (a : ExecutionDirection) : Guard :=
  let src := debtorAlternativeBeforeReceipt
  let f := x.case
  .all [a.binding x, f.member d.target src,
    .check "Schuldner bewirkt eine verbleibende Leistung, die anders als die Vollstreckungsleistung ist"
      (d.target != a.option && d.paidBy == f.case.key.debtor),
    d.act.observed f.case.asOf "Tatsächliche Leistung durch den Schuldner" [src],
    .check "Andere Leistung wurde rechtlich nach der Wahl der Vollstreckungsrichtung bewirkt"
      (a.act.atTime ≤ d.act.atTime),
    .fact "Diese verbleibende Alternative wurde für dieselbe Verbindlichkeit vollständig richtig bewirkt" d.whollyPerformedAsOwed [src],
    d.beforeAnyReceipt x a]

def alternateSatisfactionRule (d : AlternateSatisfaction) (x : Execution) (a : ExecutionDirection) : Branch String :=
  finding "alternate-performance-before-receipt-discharges-debtor" x.case
    s!"Der Schuldner befreit sich durch Bewirkung der anderen Alternative {d.target}, solange kein vollständiger oder teilweiser Empfang der Vollstreckungsleistung erfolgt ist."
    [debtorAlternativeBeforeReceipt] (d.frees x a) (some d.act.atTime)

structure ChoiceDemand where
  alternative : AlternativeCase
  key : CreditorDefault.Performance
  fromDebtor : String
  toCreditor : String
  receipt : Occurrence
  creditorInDelayWithChoiceAtThisRequest : Evidence := .unknown
  effectivelyCallsOnCreditorToChoose : Evidence := .unknown
  reasonableTimeAllowed : Evidence := .unknown
  deadline : LastAllowed := {}
  creditorChoices : Record ChoiceNotice := {}
  deriving Repr

def ChoiceDemand.mayPrompt (r : ChoiceDemand) : Guard :=
  let src := promptCreditorChoice
  let f := r.alternative
  let alreadyChose := r.creditorChoices.guard "Gläubiger hatte vor der Aufforderung wirksam gewählt" [src] fun c =>
    .all [c.effective f .creditor r.receipt.atTime,
      .check "Wahl ist vor der Aufforderung zugegangen" (c.received.atTime < r.receipt.atTime)]
  .all [f.holder .creditor src,
    .check "Die Aufforderung richtet sich vom Schuldner an den wahlberechtigten Gläubiger dieser Verbindlichkeit"
      (r.key == f.case.key && r.fromDebtor == f.case.key.debtor && r.toCreditor == f.case.key.creditor &&
        f.case.created.atTime ≤ r.receipt.atTime && r.receipt.atTime ≤ f.case.asOf),
    if alreadyChose.established && r.creditorInDelayWithChoiceAtThisRequest == .yes then
      .fact "Beleg einer bereits ausgeübten Wahl widerspricht dem behaupteten Wahlverzug" .disputed [src]
    else .fact "Gläubiger ist mit der ihm obliegenden Wahl zu diesem Zeitpunkt im Verzug" r.creditorInDelayWithChoiceAtThisRequest [src]]

def ChoiceDemand.operates (r : ChoiceDemand) : Guard :=
  let src := promptCreditorChoice
  .all [r.mayPrompt,
    r.receipt.observed r.alternative.case.asOf "Gerade diese Aufforderung ist dem Gläubiger rechtlich zugegangen" [src],
    .fact "Der Schuldner hat den Gläubiger wirksam zur Wahl der Leistung aufgefordert" r.effectivelyCallsOnCreditorToChoose [src],
    .fact "Die für die Wahl gesetzte Frist ist angemessen" r.reasonableTimeAllowed [src]]

def ChoiceDemand.transfersRight (r : ChoiceDemand) : Guard :=
  let src := choiceTransfers
  let f := r.alternative
  .all [r.operates, r.deadline.passed r.receipt.atTime f.case.asOf "Frist zur Vornahme der Wahl" [src],
    match r.deadline.last with
    | none => .fact "Letzter für diese Aufforderung zulässiger Zeitpunkt ist bekannt" .unknown [src]
    | some last => .deny (r.creditorChoices.guard "Rechtzeitige Wahl durch den dazu aufgeforderten Gläubiger" [src]
        (fun c => c.effective f .creditor last))]

def ChoiceDemand.rules (r : ChoiceDemand) : List (Branch String) := [
  finding "debtor-is-authorized-to-prompt-creditor-in-delay" r.alternative
    "Der Schuldner darf den Gläubiger unter Bestimmung einer angemessenen Frist zur Wahl auffordern."
    [promptCreditorChoice] r.mayPrompt (some r.receipt.atTime),
  finding "debtor-may-prompt-creditor-in-delay" r.alternative
    "Der Schuldner hat den Gläubiger im Wahlverzug wirksam unter Bestimmung einer angemessenen Frist zur Wahl aufgefordert."
    [promptCreditorChoice] r.operates (some r.receipt.atTime),
  finding "choice-right-transfers-to-debtor-after-expiry" r.alternative
    "Nach fruchtlosem Fristablauf geht das Wahlrecht auf den Schuldner über."
    [choiceTransfers] r.transfersRight (r.deadline.last.map (· + 1))]

def ChoiceDemand.debtorChoiceRules (r : ChoiceDemand) (notice : ChoiceNotice) : List (Branch String) :=
  let asDebtor := { r.alternative with chooser := .assigned .debtor .yes }
  let scope := Guard.all [r.transfersRight, match r.deadline.last with
    | some last => .check "Schuldner wählt nach dem rechtlich bestimmten Übergang seines Wahlrechts" (last < notice.received.atTime)
    | none => .fact "Zeit der Entstehung des Wahlrechts des Schuldners bleibt offen" .unknown [choiceTransfers]]
  (choiceRules asDebtor notice .debtor).map fun branch =>
    let combined := Guard.all [scope, branch.guard]
    { branch with
      sources := choiceTransfers :: branch.sources
      guard := combined
      eventAt := if combined.established then branch.eventAt else none }

inductive LossStage where
  | atInception | later | unknown | disputed
  deriving Repr

structure Impossibility where
  alternative : AlternativeCase
  option : String
  stage : LossStage := .unknown
  atTime : Occurrence
  verifiedImpossibleInThisScope : Evidence := .unknown
  stillAnUnchosenAlternativeAtThisEvent : Evidence := .unknown
  partyWithoutChoice : Side
  attributableToThatOtherParty : Evidence := .unknown
  deriving Repr

def Impossibility.base (g : Impossibility) (source : String) : Guard :=
  let f := g.alternative
  .all [f.scope source, f.member g.option source,
    g.atTime.observed f.case.asOf "Eintritt der Unmöglichkeit dieser konkreten Leistung" [source],
    .fact "Diese mögliche Leistung war vor dem Eintritt der Unmöglichkeit noch eine ungewählte Alternative"
      g.stillAnUnchosenAlternativeAtThisEvent [source],
    .fact "Ausschluss der konkreten Alternative nach rechtlich einschlägiger Unmöglichkeitsprüfung" g.verifiedImpossibleInThisScope [source],
    match g.stage with
    | .atInception => .check "Unmöglichkeit bestand bei Entstehung des Schuldverhältnisses" (g.atTime.atTime == f.case.created.atTime)
    | .later => .check "Unmöglichkeit ist nach Entstehung des Schuldverhältnisses eingetreten" (f.case.created.atTime < g.atTime.atTime)
    | .unknown => .fact "Einordnung der Unmöglichkeit zum Entstehungszeitpunkt ist offen" .unknown [source]
    | .disputed => .fact "Einordnung der Unmöglichkeit zum Entstehungszeitpunkt ist streitig" .disputed [source]]

def Impossibility.exception (g : Impossibility) : Guard :=
  let src := responsibilityException
  let holder := g.alternative.holder g.partyWithoutChoice.opposite src
  if holder.established then
    .all [holder,.fact "Die Unmöglichkeit geht gerade auf einen von der nicht wahlberechtigten Partei zu vertretenden Umstand zurück"
      g.attributableToThatOtherParty [src]]
  else .fact "Die Verantwortlichkeitsprüfung ist der tatsächlich nicht wahlberechtigten Partei zuzuordnen"
    (if holder.gaps.any (·.evidence == .disputed) then .disputed else .unknown) [src]

def Impossibility.remaining (g : Impossibility) : Option (List OptionItem) :=
  if (Guard.all [g.base reduceOptions,.deny g.exception]).established then
    some (g.alternative.options.filter (·.id != g.option))
  else none

def Impossibility.rules (g : Impossibility) : List (Branch String) := [
  finding "impossible-choice-option-drops-from-obligation" g.alternative
    s!"Die Verbindlichkeit beschränkt sich auf die übrigen Leistungen ({(g.remaining.map fun r => String.intercalate ", " (r.map (·.id))).getD "offen"})."
    [reduceOptions] (.all [g.base reduceOptions,.deny g.exception]) (some g.atTime.atTime),
  finding "option-restriction-excluded-for-other-partys-responsibility" g.alternative
    "Die gesetzliche Beschränkung auf die übrigen Leistungen tritt bei zugerechneter Unmöglichkeit auf Seiten der nicht wahlberechtigten Partei nicht ein."
    [responsibilityException] (.all [g.base responsibilityException,g.exception]) (some g.atTime.atTime)]

namespace Examples

open PerformanceBreach.Examples (recorded absentRecord occurred)

def key : CreditorDefault.Performance := ⟨"Vertrag W","Wahlleistung Z","Alternative Vertragsleistung","Schuldner S","Gläubiger G"⟩
def matter : Case := ⟨key,occurred "Entstehung der Verpflichtung" 10,62,.yes,.yes⟩
def items : List OptionItem := [⟨"A","Übergabe des gewählten Geräts"⟩,⟨"B","Zahlung der vereinbarten Geldleistung"⟩]
def debtorCase : AlternativeCase := ⟨matter,items,.yes,.yes,.inDoubt .yes⟩
def creditorCase : AlternativeCase := { debtorCase with chooser := .assigned .creditor .yes }
def notice : ChoiceNotice := ⟨key,key.debtor,key.creditor,"B",occurred "Wahlerklärung beim Gläubiger zugegangen" 24,.yes⟩
def beforeDeadline : ChoiceNotice := ⟨key,key.creditor,key.debtor,"A",occurred "Rechtzeitige Wahl beim Schuldner" 40,.yes⟩
def debtorBeforeExecution : Execution := ⟨debtorCase,occurred "Zwangsvollstreckung beginnt" 32,.yes,recorded notice⟩
def execution : Execution := { debtorBeforeExecution with debtorChoices := absentRecord }
def direction : ExecutionDirection := ⟨key,key.creditor,"A",occurred "Vollstreckung auf bestimmte Alternative gerichtet" 35,.yes⟩
def selectedReceipt : SelectedPerformanceReceipt := ⟨key,direction.option,key.creditor,
  occurred "Teilempfang der für die Vollstreckung gewählten Leistung" 42,.yes⟩
def alternate : AlternateSatisfaction := ⟨"B",key.debtor,occurred "Schuldner bewirkt alternative Leistung" 44,.yes,absentRecord⟩
def request : ChoiceDemand := ⟨creditorCase,key,key.debtor,key.creditor,occurred "Wahlaufforderung wirksam zugegangen" 30,.yes,.yes,.yes,
  ⟨some 40,.yes⟩,absentRecord⟩
def debtorLater : ChoiceNotice := { notice with received := occurred "Wahl des Schuldners nach Übergang" 45 }
def loss : Impossibility := ⟨debtorCase,"A",.later,occurred "Unmöglichkeit der Geräteübergabe" 20,.yes,.yes,.creditor,.no⟩

private def recordStatus (branches : List (Branch String)) (id : String) (support : Bool := true) : Bool :=
  branches.any (fun b => b.id == "alternative-performance-" ++ id && b.guard.established support)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

theorem choiceAndItsRetrospectiveEffectHaveDifferentReferencePoints :
  (defaultChoiceRule debtorCase).supported ∧
  (defaultChoiceRule creditorCase).guard.established false ∧
  ((choiceRules debtorCase notice .debtor).map (·.eventAt)) = [some 24,some 10] ∧
  recordStatus (choiceRules debtorCase { notice with recipient := key.debtor } .debtor)
    "only-the-chosen-performance-was-owed-from-inception" false ∧
  unresolved (defaultChoiceRule { debtorCase with chooser := .unknown }).guard := by decide

theorem debtorPreservesTheAlternativeOnlyBeforeAnyReceiptByTheCreditor :
  (executionAuthorizationRule execution).supported ∧ (executionDirectionRule execution direction).supported ∧
  (executionDirectionRule debtorBeforeExecution direction).guard.established false ∧
  (alternateSatisfactionRule alternate execution direction).supported ∧
  (alternateSatisfactionRule { alternate with selectedReceipts := recorded selectedReceipt } execution direction).guard.established false ∧
  (alternateSatisfactionRule { alternate with selectedReceipts := recorded { selectedReceipt with
      occurred := occurred "Späterer Teilempfang der ursprünglichen Leistung" 45 } } execution direction).supported ∧
  unresolved (alternateSatisfactionRule { alternate with selectedReceipts := {} } execution direction).guard := by decide

theorem inclusiveLastTimeAndUnevidencedChoiceControlTransfer :
  request.transfersRight.established ∧
  ({ request with receipt := { request.receipt with established := .no } } : ChoiceDemand).mayPrompt.established ∧
  ({ request with receipt := { request.receipt with established := .no } } : ChoiceDemand).operates.established false ∧
  ({ request with creditorChoices := recorded beforeDeadline } : ChoiceDemand).transfersRight.established false ∧
  unresolved ({ request with creditorChoices := {} } : ChoiceDemand).transfersRight ∧
  recordStatus (request.debtorChoiceRules debtorLater) "only-the-chosen-performance-was-owed-from-inception" ∧
  recordStatus (request.debtorChoiceRules notice) "only-the-chosen-performance-was-owed-from-inception" false := by decide

theorem lossOfAnUnchosenAlternativeDependsOnTheNonchoosersResponsibility :
  (loss.remaining.map (List.map (·.id))) = some ["B"] ∧
  ({ loss with attributableToThatOtherParty := .yes } : Impossibility).remaining.isNone ∧
  recordStatus ({ loss with attributableToThatOtherParty := .yes } : Impossibility).rules
    "option-restriction-excluded-for-other-partys-responsibility" ∧
  unresolved ({ loss with partyWithoutChoice := .debtor } : Impossibility).exception ∧
  ({ loss with stage := .atInception,atTime := occurred "Unmöglichkeit bei Vertragsschluss" 10 } : Impossibility).remaining.isSome ∧
  ({ loss with stillAnUnchosenAlternativeAtThisEvent := .no } : Impossibility).remaining.isNone := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"alternative-performance-" ++ id,description,findings,some matter.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "doubt" "Der gesetzliche Zweifelsfall ist belegt. Der Schuldner erklärt gegenüber dem Gläubiger die Wahl aus genau den bekannten Alternativen."
    (defaultChoiceRule debtorCase :: choiceRules debtorCase notice .debtor),
  demo "different-chooser" "Aus der konkreten Verbindlichkeit ergibt sich wirksam ein Wahlrecht des Gläubigers."
    [defaultChoiceRule creditorCase],
  demo "chooser-unknown" "Die Akte klärt weder eine Parteizuweisung noch die Anwendbarkeit der gesetzlichen Zweifelsregel."
    [defaultChoiceRule { debtorCase with chooser := .unknown }],
  demo "wrong-recipient" "Die Erklärung ging einer anderen Person zu als der nach § 263 maßgeblichen Gegenpartei."
    (choiceRules debtorCase { notice with recipient := "Andere Partei" } .debtor),
  demo "execution" "Vor Beginn der Zwangsvollstreckung hat der Schuldner ausweislich vollständiger Akte nicht gewählt."
    [executionAuthorizationRule execution,executionDirectionRule execution direction],
  demo "execution-after-choice" "Der Schuldner hatte bereits vor der Zwangsvollstreckung wirksam gewählt."
    [executionDirectionRule debtorBeforeExecution direction],
  demo "alternate-in-time" "Der Gläubiger hat die gewählte Vollstreckungsleistung weder vollständig noch teilweise erhalten. Der Schuldner bewirkt eine andere Alternative."
    [alternateSatisfactionRule alternate execution direction],
  demo "partial-receipt" "Vor Leistung der Alternative empfing der Gläubiger bereits einen Teil der in der Vollstreckung gewählten Leistung."
    [alternateSatisfactionRule { alternate with selectedReceipts := recorded selectedReceipt } execution direction],
  demo "open-receipt" "Die frühere Empfangsaktenlage ist für die gewählte Leistung unvollständig."
    [alternateSatisfactionRule { alternate with selectedReceipts := {} } execution direction],
  demo "transfer-and-use" "Der Gläubiger hat trotz angemessener Frist im Wahlverzug nicht gewählt. Der Schuldner übt das übergegangene Wahlrecht später aus."
    (request.rules ++ request.debtorChoiceRules debtorLater),
  demo "creditor-last-time" "Die Wahl des Gläubigers wurde am rechtlich bestimmten letzten Zeitpunkt wirksam."
    ({ request with creditorChoices := recorded beforeDeadline } : ChoiceDemand).rules,
  demo "creditor-choice-open" "Der nachgewiesene Fristablauf lässt offen, ob die Wahl noch rechtzeitig zuging."
    ({ request with creditorChoices := {} } : ChoiceDemand).rules,
  demo "authority-before-exercise" "Der Wahlverzug ist belegt. Eine nachgewiesen wirksame Aufforderung braucht für die Ausübung einen eigenen Zugangsbeleg."
    ({ request with receipt := { request.receipt with established := .no } } : ChoiceDemand).rules,
  demo "release-from-impossible" "Eine noch wählbare Alternative wurde nach Entstehung unmöglich. Die nicht wahlberechtigte Seite hat den Umstand nicht zu vertreten."
    loss.rules,
  demo "impossible-from-inception" "Geräteüberlassung war von Anfang an unmöglich. Die Geldleistung bleibt im hier geprüften Ausschnitt als Alternative übrig."
    ({ loss with stage := .atInception,atTime := occurred "Unmöglichkeit bei Vertragsschluss" 10 } : Impossibility).rules,
  demo "nonchooser-caused-loss" "Die nicht wahlberechtigte Partei hat den die Unmöglichkeit auslösenden Umstand zu vertreten."
    ({ loss with attributableToThatOtherParty := .yes } : Impossibility).rules,
  demo "wrong-party-finding" "Die Verantwortlichkeitsakte betrifft die wahlberechtigte Partei. Der Ausnahmetatbestand bleibt offen."
    ({ loss with partyWithoutChoice := .debtor } : Impossibility).rules]

end Examples

def package : Package := ⟨"alternative-performance", "Wahlrecht und Wahlschuld (§§ 262–265 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.AlternativePerformance
