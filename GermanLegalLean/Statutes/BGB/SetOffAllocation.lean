import GermanLegalLean.Statutes.BGB.SetOff
import GermanLegalLean.Statutes.BGB.PaymentAllocation

namespace GermanLegalLean.BGB.SetOffAllocation

open Obligations (Datum)
open PerformanceBreach (Occurrence Record)
open Std.Internal (Rat mkRat)

abbrev choiceSource := "bgb.396.1.1.designation-among-multiple-claims-eligible-for-setoff"
abbrev absentSource := "bgb.396.1.2.apply-shared-order-when-no-designation"
abbrev objectionSource := "bgb.396.1.2.apply-shared-order-on-prompt-objection"
abbrev componentsSource := "bgb.396.2.1.apply-cost-interest-and-principal-rules"
abbrev componentRejectionSource := "bgb.396.2.1.corresponding-rejection-of-deviating-component-order"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]

structure Exercise where
  id : String
  sender : String
  otherParty : String
  delivered : Occurrence
  asOf : Tick
  unit : String
  asDistinctSetOffDeclaration : Evidence := .unknown
  pinnedApplies : Evidence := .unknown
  clauses : SetOff.Clause := .unknown
  deriving Repr

def Exercise.valid (e : Exercise) (source : String) : Guard := .all [
  .check "Erklärung, Parteien und Einheit der beurteilten Aufrechnung sind bezeichnet"
    (!e.id.isEmpty && !e.sender.isEmpty && !e.otherParty.isEmpty && e.sender != e.otherParty && !e.unit.isEmpty),
  e.delivered.observed e.asOf "Rechtlich erheblicher Zugang der Aufrechnungserklärung beim anderen Teil" [source],
  premise source "Der konkret bezeichnete Vorgang ist eine rechtlich zugeordnete Aufrechnungserklärung"
    e.asDistinctSetOffDeclaration,
  premise source "Der gepinnte Normenstand ist für diese Erklärung anwendbar" e.pinnedApplies,
  e.clauses.permitted]

inductive SideKind where
  | active | passive
  deriving Repr

def SideKind.roles (side : SideKind) (e : Exercise) : String × String := match side with
  | .active => (e.otherParty, e.sender)
  | .passive => (e.sender, e.otherParty)

structure Side where
  debts : List PaymentAllocation.Debt
  complete : Evidence := .unknown
  legallyComparableSecurity : Evidence := .unknown
  legallyComparableBurden : Evidence := .unknown
  legallyOrderedAmongNonDue : Evidence := .unknown
  deriving Repr

def Side.completeness (s : Side) (source : String) : Guard :=
  premise source "Die rechtlich einschlägigen Forderungen dieser Seite sind vollständig erfasst"
    (if s.complete == .no then .unknown else s.complete)

def Side.member (s : Side) (kind : SideKind) (e : Exercise) (key : CreditorDefault.Performance) (source : String) : Guard :=
  let matching := s.debts.filter (fun d => d.key == key)
  match matching with
  | [d] =>
    let (debtor, creditor) := kind.roles e
    .all [key.scope,
      .check "Forderung ist der richtigen Seite und gemeinsamen Leistungseinheit zugeordnet"
        (key.debtor == debtor && key.creditor == creditor && d.currencyUnit == e.unit),
      premise source "Forderung ist bei Erklärung im konkret angegebenen Umfang rechtlich im Zuordnungskreis"
        d.inPoolAtPayment]
  | [] =>
    if (s.completeness source).established then .check "Forderung fehlt im abschließend geprüften Anspruchskreis" false
    else premise source "Ob die bezeichnete Forderung zum einschlägigen Anspruchskreis gehört, ist offen" .unknown
  | _ => premise source "Dieselbe Forderung wird mehrfach als Zuordnungsposten angegeben" .disputed

def Side.withKnownAmounts (s : Side) (side : SideKind) (e : Exercise) : Guard :=
  let ids := s.debts.map (·.key.obligation)
  .all (s.completeness absentSource ::
    (if ids.eraseDups.length != ids.length then premise absentSource "Mehrfache Forderungskennungen im Anspruchskreis" .disputed
      else .check "Anspruchskreis enthält mindestens eine zuzuordnende Forderung" !ids.isEmpty) ::
    s.debts.map (fun d => .all [
      s.member side e d.key absentSource,
      d.amount.checked "Bezifferter Bestand der konkreten Forderung fehlt" [absentSource]
        (fun n => .check "Bezifferte Forderung hat einen positiven Betrag" (0 < n))]))

/-- The order function ranks the legally established debts and amounts. Here no
    PaymentAllocation payment event is used to establish payment or discharge. -/
def Side.order (s : Side) (kind : SideKind) (e : Exercise) (amount : Nat) : PaymentAllocation.Allocation :=
  if amount == PaymentAllocation.debtTotal s.debts then
    ⟨s.debts.map (fun d => ⟨d.key.obligation, mkRat d.units 1, []⟩), 0, none⟩
  else
    let (debtor, creditor) := kind.roles e
    let rankingInputs : PaymentAllocation.DebtCase :=
      ⟨⟨e.id, debtor, creditor, amount, e.unit, e.delivered, e.asOf, e.pinnedApplies, .no⟩,
        s.debts, s.complete, .unknown, s.legallyComparableSecurity, s.legallyComparableBurden, s.legallyOrderedAmongNonDue⟩
    rankingInputs.allocate s.debts amount s.debts.length

structure Designation where
  notice : String
  id : String
  sender : String
  madeWithThisDeclaration : Evidence := .unknown
  pairs : List SetOff.Claims
  legalDesignation : Evidence := .unknown
  deriving Repr

inductive Choice where
  | express (designation : Designation)
  | noDesignation (checked : Evidence)
  | unknown | disputed
  deriving Repr

structure Objection where
  notice : String
  designation : String
  sender : String
  recipient : String
  delivered : Occurrence
  directedAgainstThisDesignation : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  afterDeclarationAtSharedTick : Evidence := .unknown
  deriving Repr

def Objection.applies (o : Objection) (e : Exercise) (d : Designation) : Guard := .all [
  .check "Diese Erklärung widerspricht genau der bezeichneten Auswahl und geht vom anderen Teil an den Aufrechnenden"
    (o.notice == e.id && o.designation == d.id && o.sender == e.otherParty && o.recipient == e.sender),
  o.delivered.observed e.asOf "Wirksamer Zugang des zugeordneten Widerspruchs" [objectionSource],
  if e.delivered.atTime == o.delivered.atTime then
    premise objectionSource "Bei gleicher Zeitmarke ist der Zugang des Widerspruchs nach der Aufrechnungserklärung belegt"
      o.afterDeclarationAtSharedTick
  else .check "Zugang des Widerspruchs folgt auf die Aufrechnungserklärung"
    (e.delivered.atTime < o.delivered.atTime),
  premise objectionSource "Widerspruch ist rechtlich gegen diese Auswahl gerichtet" o.directedAgainstThisDesignation,
  premise objectionSource "Widerspruch ist für diese konkrete Erklärung unverzüglich" o.legallyPrompt]

structure Facts where
  exercise : Exercise
  active : Side
  passive : Side
  pairs : List SetOff.Facts
  alternativesCompletelyReviewed : Evidence := .unknown
  choice : Choice := .unknown
  /-- Closure concerns the legally relevant opportunity to object, not just
      the absence of an objection so far. -/
  objections : Record Objection := {}
  deriving Repr

def Facts.pairAvailable (f : Facts) (p : SetOff.Claims) (source : String) : Guard :=
  let e := f.exercise
  let pDebts := Guard.all [f.active.member .active e p.active source, f.passive.member .passive e p.passive source]
  .all [pDebts, match f.pairs.filter
      (fun a => a.current.claims == p && a.current.atTime == e.delivered.atTime && a.asOf ≤ e.asOf) with
    | [review] => review.ability
    | [] => premise source "Aufrechnungsfähigkeit genau dieses Forderungspaars zum Zugang ist offen" .unknown
    | _ => premise source "Es sind mehrere nicht zusammengeführte Aufrechnungslagen für dasselbe Paar und dieselbe Zeit angegeben" .disputed]

def Facts.pairList (f : Facts) : List SetOff.Claims :=
  f.active.debts.flatMap (fun a => f.passive.debts.map (fun b => ⟨a.key, b.key⟩))

def Facts.multiple (f : Facts) (source : String) : Guard :=
  let known := (f.pairList.eraseDups).filter (fun p => (f.pairAvailable p source).established)
  if known.length > 1 then
    .check "Mindestens zwei verschiedene mögliche Forderungspaare sind rechtlich aufrechnungsgeeignet" true
  else
    let tested := f.pairList.map (fun p => f.pairAvailable p source)
    let evidence := if f.alternativesCompletelyReviewed == .yes && f.active.complete == .yes && f.passive.complete == .yes &&
                        tested.all (fun g => g.established || g.established false) then .no
      else if tested.any (fun g => g.gaps.any (fun p => p.evidence == .disputed)) then .disputed else .unknown
    premise source "Mehrere rechtlich aufrechnungsgeeignete Forderungen auf mindestens einer Seite sind geprüft" evidence

def Facts.designated (f : Facts) : Guard :=
  let e := f.exercise
  .all [e.valid choiceSource, f.multiple choiceSource, match f.choice with
    | .express d => .all [
        .check "Auswahl benennt die richtige Erklärung, ihren Aufrechnenden und mindestens ein Paar eindeutig"
          (d.notice == e.id && d.sender == e.sender && !d.id.isEmpty && !d.pairs.isEmpty && d.pairs.eraseDups.length == d.pairs.length),
        premise choiceSource "Die Auswahl wurde mit dieser konkreten Aufrechnungserklärung getroffen" d.madeWithThisDeclaration,
        premise choiceSource "Die benannten Forderungen sind nach dem rechtlich geprüften Inhalt dieser Erklärung bestimmt"
          d.legalDesignation,
        .all (d.pairs.map (fun p => f.pairAvailable p choiceSource))]
    | .noDesignation done => premise choiceSource "Eine konkrete Bestimmung ist rechtlich festgestellt" (absentEvidence done)
    | .unknown => premise choiceSource "Bestimmung der Forderungen ist offen" .unknown
    | .disputed => premise choiceSource "Bestimmung der Forderungen ist streitig" .disputed]

def Facts.noDesignation (f : Facts) : Guard := .all [
  f.exercise.valid absentSource, f.multiple absentSource,
  match f.choice with
  | .noDesignation done => premise absentSource "Der Aufrechnende hat bei der Erklärung nachweislich keine Forderungen bestimmt" done
  | .express _ =>
    if f.designated.established then .check "Diese Aufrechnungserklärung enthält eine belegte Bestimmung" false
    else premise absentSource "Rechtliches Fehlen einer einschlägigen Bestimmung ist noch ungeklärt" .unknown
  | .unknown => premise absentSource "Ob bestimmte Forderungen ausgewählt wurden, ist offen" .unknown
  | .disputed => premise absentSource "Das Fehlen einer Bestimmung ist streitig" .disputed]

def Facts.objection (f : Facts) : Guard := match f.choice with
  | .express d => .all [f.designated,
      f.objections.guard "Rechtlich unverzüglicher wirksamer Widerspruch zu dieser Auswahl" [objectionSource]
        (fun o => o.applies f.exercise d)]
  | .noDesignation done =>
    premise objectionSource "Eine konkrete Auswahl als Gegenstand eines Widerspruchs ist festgestellt" (absentEvidence done)
  | .unknown => premise objectionSource "Eine konkrete Auswahl als Gegenstand eines Widerspruchs bleibt offen" .unknown
  | .disputed => premise objectionSource "Eine konkrete Auswahl als Gegenstand eines Widerspruchs ist streitig" .disputed

def Facts.choiceGoverns (f : Facts) : Guard := .all [f.designated, .deny f.objection]

def Facts.defaultRoute (f : Facts) : Guard := .any [f.noDesignation, f.objection]

def Facts.simpleCompleteMatrix (f : Facts) : Guard := .all [
  f.active.withKnownAmounts .active f.exercise, f.passive.withKnownAmounts .passive f.exercise,
  premise absentSource "Alle tatsächlich in Betracht kommenden Anspruchspaarungen sind für die Ausweichzuordnung erfasst"
    (if f.alternativesCompletelyReviewed == .no then .unknown else f.alternativesCompletelyReviewed),
  let tested := f.pairList.map (fun p => f.pairAvailable p absentSource)
  if tested.any (fun g => g.established false) then
    premise absentSource "Bei gemischter Aufrechnungsfähigkeit der Paare ist eine gemeinsame Rangzuordnung in diesem Modell offen" .unknown
  else .all tested]

structure AllocationResult where
  poolA : PaymentAllocation.Allocation
  poolB : PaymentAllocation.Allocation
  usableUnits : Nat
  unit : String
  deriving Repr

def Facts.compute (f : Facts) : Except Guard AllocationResult :=
  let base := Guard.all [f.defaultRoute, f.simpleCompleteMatrix]
  if base.established then
    let amount := min (PaymentAllocation.debtTotal f.active.debts) (PaymentAllocation.debtTotal f.passive.debts)
    .ok ⟨f.active.order .active f.exercise amount, f.passive.order .passive f.exercise amount, amount, f.exercise.unit⟩
  else .error base

def Facts.rules (f : Facts) : List (Branch String) :=
  let e := f.exercise
  let finding (id text : String) (refs : List String) (condition : Guard) :=
    ⟨id, refs, e.id, text, condition, if condition.established then some e.delivered.atTime else none⟩
  let selected := match f.choice with | .express d => d.pairs.map (·.subject) | _ => []
  let cores := [
    finding "actual-assignment-among-suitable-claims"
      ("Die durch die Erklärung bestimmte Zuordnung ist rechtlich belegt. " ++ String.intercalate ", " selected)
      [choiceSource] f.designated,
    finding "selected-suitable-claims-govern-without-prompt-objection"
      "Die eigene Zuordnung trägt, wenn der konkret zugeordnete unverzügliche Widerspruch rechtlich ausgeschlossen ist."
      [choiceSource, objectionSource] f.choiceGoverns,
    finding "default-order-if-no-assignment"
      "Mangels Bestimmung ist die Rang- und Anteilsregel des § 366 Abs. 2 entsprechend anzuwenden."
      [absentSource] f.noDesignation,
    finding "default-order-on-prompt-objection-to-assignment"
      "Der wirksam zugegangene unverzügliche Widerspruch des anderen Teils gegen die Bestimmung führt zur entsprechenden Anwendung des § 366 Abs. 2."
      [objectionSource] f.objection]
  let refs := [absentSource, objectionSource, PaymentAllocation.duePriority, PaymentAllocation.lowerSecurity,
    PaymentAllocation.greaterBurden, PaymentAllocation.olderDebt, PaymentAllocation.proportionate]
  match f.compute with
  | .error g => cores ++ [finding "statutory-allocation-open"
      "Die erklärte Aufrechnung wird nach dem entsprechend anwendbaren Rang- und Anteilspfad beurteilt." [absentSource, objectionSource] g]
  | .ok result =>
    let render (side : String) (a : PaymentAllocation.Allocation) :=
      (a.portions.map (fun p => finding ("statutory-allocation-" ++ side ++ "-" ++ p.obligation)
        s!"Der Forderung {p.obligation} auf der {side} Seite sind {p.amount} {result.unit} zugeordnet."
        ([absentSource, objectionSource] ++ p.sources) (.all [f.defaultRoute, f.simpleCompleteMatrix]))) ++
      (a.nextSelection.toList.map (fun g => finding ("statutory-allocation-remainder-" ++ side)
        s!"Zuordnung für {a.stillUnassigned} {result.unit} bleibt auf der {side} Seite offen." refs g))
    cores ++ render "aktiven" result.poolA ++ render "passiven" result.poolB

inductive ComponentDirection where
  | noOtherOrder (verified : Evidence)
  | different (notice : String) (verified : Evidence)
  | unknown | disputed
  deriving Repr

structure ComponentResponse where
  pair : SetOff.Claims
  notice : String
  sender : String
  recipient : String
  delivered : Occurrence
  directedAgainstThisOrder : Evidence := .unknown
  legallyTimelyAndEffective : Evidence := .unknown
  afterExerciseAtSharedTick : Evidence := .unknown
  deriving Repr

structure ComponentReview where
  offset : SetOff.Facts
  assessedPair : SetOff.Claims
  assessedAt : Tick
  parts : PaymentAllocation.Components
  componentsLegallyOwedOnPassiveSide : Evidence := .unknown
  direction : ComponentDirection := .unknown
  correspondingRejectionLegallyApplicable : Evidence := .unknown
  response : Option ComponentResponse := none
  standardAfterEffectiveRejection : Evidence := .unknown
  deriving Repr

def ComponentReview.scope (r : ComponentReview) : Guard :=
  let f := r.offset
  .all [f.ability, f.form,
    .check "Hauptleistung, Zinsen und Kosten betreffen die maßgebliche eigene Schuld des Aufrechnenden im Zustellzeitpunkt"
      (r.assessedPair == f.current.claims && r.assessedAt == f.current.atTime &&
        r.parts.principal > 0 && r.parts.costs + r.parts.interest > 0),
    premise componentsSource "Die bezeichneten Komponenten sind im geprüften Umfang rechtlich von dieser Seite geschuldet"
      r.componentsLegallyOwedOnPassiveSide,
    match f.amounts with
    | none => premise componentsSource "Bezifferter Vergleichsumfang des aufgerechneten Forderungspaars ist offen" .unknown
    | some a => .all [a.atPosition f.current,
        .check "Die bezifferte Hauptforderung in der Aufrechnung entspricht der Summe ihrer bezeugten Komponenten"
          (a.passive.value? == some r.parts.total)]]

def ComponentReview.rejectionRight (r : ComponentReview) : Guard := .all [
  r.scope,
  match r.offset.amounts with
  | some a => match a.overlap with
    | some amount => .check "Aufgerechneter Betrag reicht zur Abdeckung aller Komponenten nicht aus" (amount < r.parts.total)
    | none => premise componentsSource "Unzureichender Deckungsumfang ist offen" .unknown
  | none => premise componentsSource "Deckungsumfang ist offen" .unknown,
  match r.direction, r.offset.notice with
  | .different id known, some n =>
    if id != n.id then premise componentsSource "Anderslautende Anrechnungsbestimmung für gerade diese Erklärung ist offen" .unknown
    else premise componentsSource "Aufrechnender bestimmt eine von den gesetzlichen Komponenten abweichende Reihenfolge" known
  | .noOtherOrder known, _ =>
    .deny (premise componentsSource "Keine abweichende Bestimmung für diese Aufrechnung festgestellt" known)
  | .disputed, _ => premise componentsSource "Abweichender Anrechnungspfad ist streitig" .disputed
  | _, _ => premise componentsSource "Etwaige abweichende Anrechnungsbestimmung ist offen" .unknown,
  premise componentsSource "Das Recht zur Zurückweisung der Abweichung ist im konkreten Aufrechnungsvorgang entsprechend anwendbar"
    r.correspondingRejectionLegallyApplicable]

def ComponentReview.rejected (r : ComponentReview) : Guard :=
  let f := r.offset
  .all [r.rejectionRight, match r.response, f.notice with
    | some response, some notice => .all [
        .check "Rechtlich erhebliche Gegenerklärung betrifft dieselbe Aufrechnung und stammt vom anderen Teil"
          (response.pair == r.assessedPair && response.notice == notice.id &&
            response.sender == notice.receiver && response.recipient == notice.sender),
        response.delivered.observed f.asOf "Tatsächlich zugegangene Gegenerklärung zur Anrechnung der Komponenten" [componentsSource],
        if response.delivered.atTime == r.assessedAt then
          premise componentsSource "Bei gleicher Zeitmarke ist der Zugang der Gegenerklärung nach der Aufrechnung belegt"
            response.afterExerciseAtSharedTick
        else .check "Gegenerklärung geht nach der konkret zugeordneten Aufrechnung zu" (r.assessedAt < response.delivered.atTime),
        premise componentsSource "Rechtlich erhebliche Reaktion ist gegen genau diese Komponentenreihenfolge gerichtet"
          response.directedAgainstThisOrder,
        premise componentsSource "Gegenerklärung ist in diesem entsprechend beurteilten Verfahren rechtzeitig und wirksam"
          response.legallyTimelyAndEffective]
    | _, _ => premise componentsSource "Tatsächliche Gegenerklärung zur Anrechnungsreihenfolge ist offen" .unknown]

def ComponentReview.standard (r : ComponentReview) : Guard :=
  .all [r.scope, r.offset.extinction, match r.direction with
    | .noOtherOrder known => premise componentsSource "Entsprechende gesetzliche Reihenfolge ohne rechtlich einschlägige Abweichung" known
    | .different .. => .all [r.rejected,
        premise componentsSource "Nach der wirksamen Reaktion bleibt die Aufrechnung rechtlich bestehen und die gesetzliche Reihenfolge greift"
          r.standardAfterEffectiveRejection]
    | .unknown => premise componentsSource "Rechtlich einschlägige Reihenfolge für die Komponenten ist offen" .unknown
    | .disputed => premise componentsSource "Reihenfolge der Komponenten ist streitig" .disputed]

def ComponentReview.allocation (r : ComponentReview) : Option PaymentAllocation.Components := do
  if !r.standard.established then none else
    let result ← r.offset.discharge?
    pure (r.parts.ordered result.units)

def ComponentReview.rules (r : ComponentReview) : List (Branch String) :=
  let subject := r.assessedPair.subject
  let breakdown := match r.allocation with
    | some a => s!"Die Aufrechnung erfasst Kosten {a.costs}, Zinsen {a.interest} und Hauptleistung {a.principal} in der bezeugten Leistungseinheit."
    | none => "Die gesetzliche Reihenfolge Kosten, Zinsen und Hauptleistung wird für diese Aufrechnung geprüft."
  [⟨"components-allocated-in-statutory-order", [componentsSource, PaymentAllocation.costPriority], subject,
    breakdown, r.standard, if r.standard.established then some r.assessedAt else none⟩,
   ⟨"rejection-right-for-deviating-component-order", [componentRejectionSource, PaymentAllocation.creditorRefusal], subject,
    "Der andere Teil darf der abweichenden Rangbestimmung für die Komponenten im geprüft entsprechend anwendbaren Umfang entgegentreten.",
    r.rejectionRight, if r.rejectionRight.established then some r.assessedAt else none⟩,
   ⟨"received-effective-rejection-of-deviating-component-order", [componentRejectionSource, PaymentAllocation.creditorRefusal], subject,
    "Der andere Teil hat seinen rechtlich bezeugten Widerspruch zu genau dieser abweichenden Reihenfolge wirksam übermittelt.",
    r.rejected, if r.rejected.established then r.response.map (·.delivered.atTime) else none⟩]

namespace Examples

private def dated (label : String) (t : Tick) : Occurrence := ⟨label, t, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false

private def exercised : Exercise :=
  ⟨"Erklärung X", "Ada", "Ben", dated "Zugang beim anderen Teil" 30, 55, "Cent",
    .yes, .yes, .unconditionalWithoutTime .yes⟩

private def a1 : CreditorDefault.Performance := ⟨"A1", "Beleg A1", "Verhältnis A1", "Ben", "Ada"⟩
private def a2 : CreditorDefault.Performance := ⟨"A2", "Beleg A2", "Verhältnis A2", "Ben", "Ada"⟩
private def b1 : CreditorDefault.Performance := ⟨"B1", "Beleg B1", "Verhältnis B1", "Ada", "Ben"⟩
private def b2 : CreditorDefault.Performance := ⟨"B2", "Beleg B2", "Verhältnis B2", "Ada", "Ben"⟩
private def p11 : SetOff.Claims := ⟨a1, b1⟩
private def p21 : SetOff.Claims := ⟨a2, b1⟩
private def p12 : SetOff.Claims := ⟨a1, b2⟩
private def p22 : SetOff.Claims := ⟨a2, b2⟩

private def current (p : SetOff.Claims) : SetOff.Position :=
  ⟨p, 30, .yes, .yes, .yes, .yes, .yes, .no, .no, .yes⟩

private def available (p : SetOff.Claims) : SetOff.Facts :=
  ⟨"Aufrechnungslage X", "Betrifft t30", current p, 50, .yes, none, none, none⟩

private def debtA1 : PaymentAllocation.Debt :=
  ⟨a1, .found 70, "Cent", .found 12, .yes, .yes, .found 2, .found 1⟩
private def debtA2 : PaymentAllocation.Debt :=
  ⟨a2, .found 110, "Cent", .found 17, .yes, .yes, .found 1, .found 1⟩
private def debtB1 : PaymentAllocation.Debt :=
  ⟨b1, .found 91, "Cent", .found 14, .yes, .no, .found 1, .found 1⟩
private def debtB2 : PaymentAllocation.Debt :=
  ⟨b2, .found 145, "Cent", .found 18, .yes, .yes, .found 2, .found 3⟩

private def active : Side := ⟨[debtA1, debtA2], .yes, .yes, .yes, .yes⟩
private def passive : Side := ⟨[debtB1], .yes, .yes, .yes, .yes⟩
private def base : Facts :=
  ⟨exercised, active, passive, [available p11, available p21], .yes, .noDesignation .yes, absent⟩

private def selected : Designation := ⟨exercised.id, "Auswahl A", "Ada", .yes, [p11], .yes⟩
private def chose : Facts := { base with choice := .express selected }
private def amountsUndetermined : Side := { active with debts :=
  [{ debtA1 with amount := .unknown }, { debtA2 with amount := .unknown }] }

private def timely : Objection :=
  ⟨exercised.id, "Auswahl A", "Ben", "Ada", dated "Widerspruch zugegangen" 32, .yes, .yes, .unknown⟩
private def contested : Facts := { chose with objections := recorded timely }

private def bothSides : Facts :=
  { base with
    passive := { passive with debts := [debtB1, debtB2] }
    pairs := [available p11, available p21, available p12, available p22] }

private def tied : Facts := { base with active := { active with debts :=
  [debtA1, { debtA2 with securityClass := debtA1.securityClass, accrued := debtA1.accrued }] } }

private def incompleteMatrix : Facts :=
  { bothSides with
    pairs := [available p11, available p21, available p12,
      { (available p22) with current := { (current p22) with otherDefenseOnActive := .yes } }] }

private def componentNotice : SetOff.Notice :=
  ⟨p11, "Erklärungskomponenten E", "Ada", "Ben", dated "Abgabe t29" 29, exercised.delivered, .yes, .yes,
    .unconditionalWithoutTime .yes⟩

private def offset : SetOff.Facts :=
  { (available p11) with
    notice := some componentNotice
    first := some ⟨{ (current p11) with atTime := 22 }, .yes⟩
    amounts := some ⟨p11, 30, "Cent", .found 35, .found 120, .yes, .yes⟩ }

private def component : ComponentReview :=
  ⟨offset, p11, 30, ⟨10, 20, 90⟩, .yes, .noOtherOrder .yes, .yes, none, .unknown⟩

private def deviation : ComponentReview :=
  { component with direction := .different componentNotice.id .yes }

private def response : ComponentResponse :=
  ⟨p11, componentNotice.id, "Ben", "Ada", dated "Gegenerklärung zugegangen" 37, .yes, .yes, .unknown⟩

private def portions (f : Facts) (kind : SideKind) : List (String × Rat) :=
  match f.compute with
  | .error _ => []
  | .ok r =>
    let a := match kind with | .active => r.poolA | .passive => r.poolB
    a.portions.map (fun p => (p.obligation, p.amount))

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem designationAndTheOtherPartysActualPromptObjectionRemainDistinct :
  chose.designated.established ∧ chose.choiceGoverns.established ∧ chose.defaultRoute.established false ∧
  contested.designated.established ∧ contested.objection.established ∧
  contested.choiceGoverns.established false ∧ contested.defaultRoute.established ∧
  ({ chose with objections := recorded { timely with recipient := "Dora" } }).choiceGoverns.established ∧
  ({ chose with objections := recorded { timely with legallyPrompt := .no } }).choiceGoverns.established ∧
  unresolved ({ chose with objections := {} }).choiceGoverns ∧
  unresolved ({ chose with objections := recorded { timely with delivered := exercised.delivered } }).objection := by decide

theorem onlyProperPairAndOperativeCommunicatedDeclarationSupportSelection :
  ({ chose with choice := .express { selected with pairs := [⟨a1, a2⟩] } }).choiceGoverns.established false ∧
  ({ chose with exercise := { exercised with clauses := .condition .yes } }).choiceGoverns.established false ∧
  ({ chose with exercise := { exercised with asOf := 29 } }).choiceGoverns.established false ∧
  ({ chose with active := { active with debts := [debtA1] }, pairs := [available p11] }).choiceGoverns.established false ∧
  ({ chose with active := amountsUndetermined }).choiceGoverns.established ∧
  ({ base with active := amountsUndetermined }).defaultRoute.established ∧
  unresolved ({ base with active := amountsUndetermined }).simpleCompleteMatrix := by decide

theorem sharedRankingUsesEligibilityCompatibleSidesAndExactShares :
  base.noDesignation.established ∧
  portions base .active = [("A2", mkRat 91 1)] ∧
  portions contested .active = [("A2", mkRat 91 1)] ∧
  portions base .passive = [("B1", mkRat 91 1)] ∧
  portions tied .active = [("A1", mkRat 637 18), ("A2", mkRat 1001 18)] ∧
  portions bothSides .passive = [("B2", mkRat 145 1), ("B1", mkRat 35 1)] ∧
  incompleteMatrix.defaultRoute.established ∧ unresolved incompleteMatrix.simpleCompleteMatrix ∧
  portions incompleteMatrix .passive = [] := by decide

theorem partialCoverageGoesToCostsThenInterestThenPrincipal :
  component.standard.established ∧ component.allocation = some ⟨10, 20, 5⟩ ∧
  ({ component with assessedPair := p21 }).allocation = none ∧
  ({ component with parts := ⟨8, 20, 90⟩ }).allocation = none := by decide

theorem deviatingComponentOrderAndItsRejectionNeedSeparateProofs :
  deviation.rejectionRight.established ∧ unresolved deviation.rejected ∧ deviation.allocation = none ∧
  ({ deviation with response := some { response with notice := "Fremde Erklärung" } }).rejected.established false ∧
  ({ deviation with response := some { response with delivered := dated "Frühe Gegenerklärung" 28 } }).rejected.established false ∧
  ({ deviation with response := some response }).rejected.established ∧
  ({ deviation with response := some response }).allocation = none ∧
  ({ deviation with response := some response, standardAfterEffectiveRejection := .yes }).allocation = some ⟨10, 20, 5⟩ := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"soa-" ++ id, description, f.rules, some f.exercise.asOf, [], []⟩

private def componentDemo (id description : String) (r : ComponentReview) : PackageCase :=
  ⟨"soa-" ++ id, description, r.rules, some r.offset.asOf, [], []⟩

def cases : List PackageCase := [
  demo "determined-pair" "Ada bestimmt A1 gegen B1. Mehrere Paarungen sind aufrechnungsgeeignet. Das Ausbleiben eines unverzüglichen Widerspruchs ist rechtlich belegt." chose,
  demo "determined-pair-with-unquantified-amounts" "A1 und B1 sind der Erklärung eindeutig rechtlich zugeordnet. Ihre endgültige Bezifferung fehlt noch."
    { chose with active := amountsUndetermined },
  demo "default-order-with-unquantified-amounts" "Mangels Auswahl greift der gesetzliche Rang. Wegen unklarer Beträge bleibt die konkrete Aufteilung offen."
    { base with active := amountsUndetermined },
  demo "no-determination" "Ada erklärt die Aufrechnung ohne Bestimmung. Die geringere Sicherheit von A2 führt zur gesetzlichen Zuordnung von 91 Cent." base,
  demo "prompt-objection" "Ben widerspricht der bezeichneten Wahl unverzüglich und rechtlich wirksam. Die gesetzliche Zuordnung erfolgt nach den einschlägigen Rangstufen." contested,
  demo "late-objection" "Der zugeordnete Widerspruch ist nach rechtlicher Beurteilung nicht unverzüglich. Die Auswahl der Forderungen bleibt maßgeblich."
    { chose with objections := recorded { timely with legallyPrompt := .no } },
  demo "wrong-objection-recipient" "Die Gegenerklärung geht einer anderen Person zu. Die rechtlich vollständige Akte belegt keinen weiteren Widerspruch gegen dieselbe Wahl."
    { chose with objections := recorded { timely with recipient := "Dora" } },
  demo "objection-status-open" "Ob im rechtlich maßgeblichen Zeitraum ein unverzüglicher Widerspruch gegen die Auswahl eingegangen ist, ist ungeklärt."
    { chose with objections := {} },
  demo "objection-same-time-open-order" "Erklärung und Widerspruch tragen dieselbe Zeitmarke. Die rechtlich maßgebliche Reihenfolge der beiden Zugänge fehlt."
    { chose with objections := recorded { timely with delivered := exercised.delivered } },
  demo "conditional-declaration" "Die bezeichnete Erklärung steht unter einer rechtlich festgestellten Bedingung. Die Zuordnungsregel ersetzt die unwirksame Ausübung nicht."
    { chose with exercise := { exercised with clauses := .condition .yes } },
  demo "equal-rank-exact-shares" "Beide aktiven Forderungen sind auch im Alter gleichrangig. Bei Beträgen 70 und 110 Cent werden 91 Cent im exakt berechneten Verhältnis verteilt."
    tied,
  demo "both-sides-ranked" "Beide Seiten haben mehrere Forderungen. Auf der passiven Seite erhält die fällige Forderung B2 zuerst 145 Cent und B1 erhält weitere 35 Cent."
    bothSides,
  demo "mixed-cross-eligibility" "Eine der vier Paarungen bildet keine Aufrechnungslage. Der gesetzliche Ausweichgrund steht fest, die Zuordnung mit paarabhängiger Eignung bleibt offen."
    incompleteMatrix,
  demo "unknown-roster" "Die Vollständigkeit des Kreises aufrechenbarer Forderungen ist offen, obwohl zwei passende Paare belegt sind."
    { base with active := { active with complete := .unknown } },
  componentDemo "statutory-components" "Von 35 Cent werden 10 Cent auf Kosten, 20 Cent auf Zinsen und 5 Cent auf die Hauptleistung der eigenen Schuld des Aufrechnenden angerechnet."
    component,
  componentDemo "component-right-vs-actual-objection" "Der aufrechnende Schuldner legt eine andere Rangfolge fest. Das hier entsprechend einschlägige Recht des anderen Teils zur Zurückweisung und die tatsächlich wirksame Ausübung bleiben getrennt."
    deviation,
  componentDemo "component-other-objection" "Eine wirksame Reaktion auf die abweichende Komponentenreihenfolge ist für eine andere Erklärung dokumentiert."
    { deviation with response := some { response with notice := "Fremde Erklärung" } },
  componentDemo "component-objection-actual" "Der andere Teil widerspricht der konkret abweichenden Anrechnung wirksam. Ob die Aufrechnung im Umfang des gesetzlichen Komponentenrangs fortbesteht, bleibt offen."
    { deviation with response := some response },
  componentDemo "component-restored-order" "Der richtige Adressat erhält den zugeordneten Widerspruch und die verbleibende Anwendung der gesetzlichen Komponentenreihenfolge ist ausdrücklich bezeugt."
    { deviation with response := some response, standardAfterEffectiveRejection := .yes }]

end Examples

def package : Package := ⟨"set-off-allocation", "Bestimmung, Rang und Komponenten der Aufrechnung (§ 396 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.SetOffAllocation
