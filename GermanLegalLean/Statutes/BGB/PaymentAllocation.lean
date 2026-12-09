import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.PaymentAllocation

open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev designatedDebt := "bgb.366.1.1.debt-designated-by-debtor-at-payment"
abbrev duePriority := "bgb.366.2.1.due-debt-first"
abbrev lowerSecurity := "bgb.366.2.1.lower-security-among-due-debts"
abbrev greaterBurden := "bgb.366.2.1.greater-burden-among-equally-secured-debts"
abbrev olderDebt := "bgb.366.2.1.older-debt-among-equally-burdensome-debts"
abbrev proportionate := "bgb.366.2.1.same-age-debts-proportionately"
abbrev costPriority := "bgb.367.1.1.costs-then-interest-then-principal"
abbrev creditorRefusal := "bgb.367.2.1.creditor-may-reject-alternative-order"

structure Payment where
  id : String
  debtor : String
  creditor : String
  sum : Nat
  currencyUnit : String
  date : Occurrence
  asOf : Tick
  pinnedApplies : Evidence := .unknown
  wasActuallyEffected : Evidence := .unknown
  deriving Repr

def Payment.scope (p : Payment) (src : String) : Guard := .all [
  .check "Zahlender Schuldner, Gläubiger, Betrag und Einheit sind bezeichnet"
    (!p.id.isEmpty && !p.debtor.isEmpty && !p.creditor.isEmpty && p.debtor != p.creditor &&
      p.sum > 0 && !p.currencyUnit.isEmpty),
  p.date.observed p.asOf "Tatsächlich zugeordnetes Zahlungsangebot oder Leistung" [src],
  .fact "Gepinnter Wortlaut ist auf diesen Zahlungsvorgang anwendbar" p.pinnedApplies [src]]

def Payment.effected (p : Payment) (src : String) : Guard := .all [p.scope src,
  .fact "Diese Zahlung wurde tatsächlich rechtlich bewirkt" p.wasActuallyEffected [src]]

structure Debt where
  key : CreditorDefault.Performance
  amount : Datum Nat
  currencyUnit : String
  accrued : Datum Tick
  inPoolAtPayment : Evidence := .unknown
  dueAtPayment : Evidence := .unknown
  /-- Die Zahl kodiert eine im Fall rechtlich begründete Klasse. Kleinere
      Werte bezeichnen geringere Sicherheit beziehungsweise höhere Last. -/
  securityClass : Datum Nat := .unknown
  burdenClass : Datum Nat := .unknown
  deriving Repr

def Debt.scope (d : Debt) (p : Payment) (source : String) : Guard := .all [
  d.key.scope,
  .check "Die Schuld betrifft dieselben Parteien und dieselbe Leistungseinheit"
    (d.key.creditor == p.creditor && d.key.debtor == p.debtor && d.currencyUnit == p.currencyUnit),
  .fact "Diese Schuld ist beim Leistungszeitpunkt noch vorhanden, gleichartig und rechtlich für die Anrechnung geeignet"
    d.inPoolAtPayment [source],
  d.amount.checked "Festgestellter positiver offener Betrag dieser Schuld fehlt" [source]
    (fun n => .check "Der noch geschuldete Vergleichsbetrag ist positiv" (0 < n))]

def Debt.units (d : Debt) : Nat := d.amount.value?.getD 0

def debtTotal (debts : List Debt) : Nat := (debts.map Debt.units).sum

structure TimelyChoice where
  payment : String
  debtor : String
  target : String
  stated : Occurrence
  legalChoiceOfDebt : Evidence := .unknown
  deriving Repr

inductive Determination where
  | stated (choice : TimelyChoice)
  | noDetermination (allRelevantChoicesChecked : Evidence)
  | unknown | disputed
  deriving Repr

structure DebtCase where
  payment : Payment
  debts : List Debt
  rosterComplete : Evidence := .unknown
  determination : Determination := .unknown
  legalSecurityOrderForThisRoster : Evidence := .unknown
  legalBurdenOrderForThisRoster : Evidence := .unknown
  remainingOrderAppliesAmongNonDueDebts : Evidence := .unknown
  deriving Repr

def DebtCase.scope (r : DebtCase) (src : String) : Guard :=
  let ids := r.debts.map (·.key.obligation)
  let faceAmounts := r.debts.map fun d => d.amount.checked
    ("Offener oder streitiger Vergleichsbetrag für " ++ d.key.obligation) [src] (fun _ => .top)
  let totalKnown := Guard.all faceAmounts
  let completeness : Guard := .fact "Alle zum Zahlungszeitpunkt rechtlich einschlägigen Schulden sind belegt"
    (if r.rosterComplete == .no then .unknown else r.rosterComplete) [src]
  .all ([r.payment.effected src,
    completeness,
    if ids.eraseDups.length != ids.length then
      .fact "Mindestens eine Forderungskennung ist mehrfach zugeordnet" .disputed [src]
    else if completeness.established then
      .check "Geprüft sind mehrere eindeutig bezeichnete verschiedene Verbindlichkeiten" (ids.length > 1)
    else .top,
    if completeness.established && totalKnown.established && ids.eraseDups.length == ids.length then
      .check "Die Leistung reicht zur vollständigen Tilgung dieser Schulden nicht aus" (r.payment.sum < debtTotal r.debts)
    else totalKnown] ++ r.debts.map (·.scope r.payment src))

def DebtCase.chosen (r : DebtCase) : Except Guard Debt :=
  let src := designatedDebt
  match r.determination with
  | .stated c =>
    let assessed := Guard.all [r.scope src,
      .check "Der Schuldner hat bei genau diesem Zahlungsvorgang bestimmt, welcher Schuld die Leistung gilt"
        (c.payment == r.payment.id && c.debtor == r.payment.debtor && c.stated.atTime == r.payment.date.atTime),
      c.stated.observed r.payment.asOf "Tilgungsbestimmung bei der Leistung" [src],
      .fact "Die Tilgungsbestimmung ist rechtlich wirksam" c.legalChoiceOfDebt [src]]
    match r.debts.find? (·.key.obligation == c.target) with
    | some debt => if assessed.established then .ok debt else .error assessed
    | none => .error (.all [assessed,.check "Bestimmung betrifft eine im Fall enthaltene Schuld" false])
  | .noDetermination e => .error (.fact "Eine wirksame Bestimmung bei der Leistung ist festgestellt"
      (absentEvidence e) [src])
  | .unknown => .error (.fact "Tilgungsbestimmung bei Leistung ist offen" .unknown [src])
  | .disputed => .error (.fact "Tilgungsbestimmung bei Leistung ist streitig" .disputed [src])

def DebtCase.noChoice (r : DebtCase) : Guard := .fact "Schuldner hat bei der Leistung nach abschließender Prüfung keine Bestimmung getroffen"
  (match r.determination with
  | .noDetermination e => e
  | .stated e => if e.legalChoiceOfDebt == .yes && e.stated.established == .yes &&
      e.payment == r.payment.id && e.debtor == r.payment.debtor && e.stated.atTime == r.payment.date.atTime
      then .no else .unknown
  | .unknown => .unknown
  | .disputed => .disputed) [duePriority]

private def checkedClassification (label src : String) (verified : Evidence) : Guard :=
  .fact label (if verified == .no then .unknown else verified) [src]

private def firstClass (debts : List Debt) (rank : Debt → Datum Nat) (verified : Evidence)
    (label source : String) : Except Guard (List Debt) :=
  match debts with
  | [] | [_] => .ok debts
  | _ =>
    let guard := Guard.all (checkedClassification label source verified ::
      debts.map (fun d => (rank d).checked (label ++ " für " ++ d.key.obligation) [source] (fun _ => .top)))
    if !guard.established then .error guard else
      match (debts.filterMap (fun d => (rank d).value?)).min? with
      | none => .error (.fact label .unknown [source])
      | some value => .ok (debts.filter (fun d => (rank d).value? == some value))

def DebtCase.dueClass (r : DebtCase) (debts : List Debt) : Except Guard (List Debt) :=
  let knownDue := debts.filter (·.dueAtPayment == .yes)
  let unsettled := debts.filter (fun d => d.dueAtPayment == .unknown || d.dueAtPayment == .disputed)
  if !unsettled.isEmpty then
    .error (.all (unsettled.map fun d => .fact ("Fälligkeit bei Leistung für " ++ d.key.obligation)
      d.dueAtPayment [duePriority]))
  else if !knownDue.isEmpty then .ok knownDue
  else
    let condition := checkedClassification "Rechtliche Reihenfolge der verbleibenden nicht fälligen Schulden"
      duePriority r.remainingOrderAppliesAmongNonDueDebts
    if condition.established then .ok debts else .error condition

structure PriorityGroup where
  debts : List Debt
  sources : List String
  deriving Repr

def DebtCase.equivalentFirstDebts (r : DebtCase) (debts : List Debt) : Except Guard PriorityGroup := do
  let due ← r.dueClass debts
  let secured ← firstClass due (·.securityClass) r.legalSecurityOrderForThisRoster
    "Rechtlich vergleichbare Sicherheit aus Sicht des Gläubigers" lowerSecurity
  let burden ← firstClass secured (·.burdenClass) r.legalBurdenOrderForThisRoster
    "Rechtlich vergleichbare Belastung aus Sicht des Schuldners" greaterBurden
  let senior ← firstClass burden (·.accrued) .yes "Rechtliches Alter der verbleibenden Schulden" olderDebt
  pure ⟨senior,[duePriority] ++ (if due.length > 1 then [lowerSecurity] else []) ++
    (if secured.length > 1 then [greaterBurden] else []) ++ (if burden.length > 1 then [olderDebt] else []) ++
    (if senior.length > 1 then [proportionate] else [])⟩

structure AllocatedPortion where
  obligation : String
  amount : Rat
  sources : List String
  deriving Repr

structure Allocation where
  portions : List AllocatedPortion := []
  stillUnassigned : Nat := 0
  nextSelection : Option Guard := none
  deriving Repr

private def spread (group : PriorityGroup) (amount : Nat) : List AllocatedPortion :=
  let total := debtTotal group.debts
  group.debts.map (fun d => ⟨d.key.obligation,mkRat (amount * d.units) total,group.sources⟩)

def DebtCase.allocate (r : DebtCase) (debts : List Debt) (amount : Nat) : Nat → Allocation
  | 0 =>
    if amount == 0 then ⟨[],0,none⟩
    else ⟨[],amount,some (.fact "Weitere Zuordnung innerhalb des endlichen Falls ist ungeklärt" .unknown [duePriority])⟩
  | fuel + 1 =>
    if amount == 0 then ⟨[],0,none⟩
    else
      match r.equivalentFirstDebts debts with
      | .error g => ⟨[],amount,some g⟩
      | .ok ⟨[],_⟩ => ⟨[],amount,some (.fact "Vollständig erfasste Zuordnung lässt einen unverteilten Rest" .unknown [duePriority])⟩
      | .ok group =>
        let used := min amount (debtTotal group.debts)
        let remainder := debts.filter (fun d => !group.debts.any (·.key.obligation == d.key.obligation))
        let next := r.allocate remainder (amount - used) fuel
        ⟨spread group used ++ next.portions,next.stillUnassigned,next.nextSelection⟩

def DebtCase.defaultAllocation (r : DebtCase) : Allocation :=
  let sufficient := Guard.all [r.scope duePriority,r.noChoice]
  if sufficient.established then r.allocate r.debts r.payment.sum r.debts.length
  else ⟨[],r.payment.sum,some sufficient⟩

private def finding (id subject outcome : String) (refs : List String) (guard : Guard)
    (atTime : Tick) : Branch String :=
  ⟨"payment-allocation-" ++ id,refs,subject,outcome,guard,if guard.established then some atTime else none⟩

private def orderSources := [duePriority,lowerSecurity,greaterBurden,olderDebt,proportionate]

def DebtCase.rules (r : DebtCase) : List (Branch String) :=
  let p := r.payment
  let determined := match r.chosen with
    | .ok debt => finding "debtor-choice-allocates-to-the-identified-debt" p.id
        s!"Bei der Leistung bestimmte der Schuldner die Verbindlichkeit {debt.key.obligation}. Ihr sind {min p.sum debt.units} {p.currencyUnit} zugeordnet."
        [designatedDebt] .top p.date.atTime
    | .error g => finding "debtor-choice-allocates-to-the-identified-debt" p.id
        "Es wird geprüft, ob der Schuldner bei der Leistung wirksam eine bestimmte Schuld zugeordnet hat."
        [designatedDebt] g p.date.atTime
  let ranked := r.defaultAllocation
  let ordered := ranked.portions.map fun share =>
    finding "statutory-hierarchy-allocates-to-selected-debt" (p.id ++ ", " ++ share.obligation)
      s!"Der gesetzlichen Rangprüfung nach § 366 Absatz 2 folgend werden {share.obligation} genau {share.amount} {p.currencyUnit} zugeordnet."
      share.sources (.all [r.scope duePriority,r.noChoice]) p.date.atTime
  let rest := ranked.nextSelection.toList.map fun guard =>
    finding "statutory-hierarchy-remainder" p.id
      s!"Für die verbleibenden {ranked.stillUnassigned} {p.currencyUnit} wird die einschlägige Rangprüfung ausgewiesen."
      orderSources guard p.date.atTime
  determined :: ordered ++ rest

structure Components where
  costs : Nat
  interest : Nat
  principal : Nat
  deriving Repr, DecidableEq

def Components.total (c : Components) : Nat := c.costs + c.interest + c.principal

def Components.ordered (c : Components) (payment : Nat) : Components :=
  let costs := min c.costs payment
  let interest := min c.interest (payment - costs)
  let principal := min c.principal (payment - costs - interest)
  ⟨costs,interest,principal⟩

theorem orderedComponentTotalIsTheLesserOfPaymentAndDebt (c : Components) (payment : Nat) :
    (c.ordered payment).total = min payment c.total := by
  simp [Components.ordered, Components.total]
  omega

inductive ComponentDirection where
  | statutoryOrderOrNoOther (verified : Evidence)
  | debtorSpecifiedAnotherOrder (payment debtor : String) (choice : Occurrence) (legallyDifferent : Evidence)
  | unknown | disputed
  deriving Repr

structure ComponentCase where
  payment : Payment
  obligation : CreditorDefault.Performance
  parts : Components
  costsInterestPrincipalForThisDebt : Evidence := .unknown
  direction : ComponentDirection := .unknown
  deriving Repr

def ComponentCase.scope (c : ComponentCase) (src : String) : Guard :=
  let p := c.payment
  .all [p.scope src, c.obligation.scope,
    .check "Hauptleistung, Zinsen und Kosten betreffen die Parteien dieser Schuld"
      (c.obligation.creditor == p.creditor && c.obligation.debtor == p.debtor),
    if c.costsInterestPrincipalForThisDebt == .yes then
      .check "Die Prüfung erfasst eine nicht zur gesamten Tilgung ausreichende Zahlung auf bestimmte Hauptleistung, Zinsen und Kosten"
        (0 < c.parts.principal && c.parts.costs + c.parts.interest > 0 && p.sum < c.parts.total)
    else .fact "Hauptleistung und offene Zinsen oder Kosten sind vermögensrechtlich in dieser Einheit zugeordnet"
      c.costsInterestPrincipalForThisDebt [src]]

def ComponentCase.otherOrder (c : ComponentCase) : Guard :=
  let src := creditorRefusal
  let p := c.payment
  match c.direction with
  | .statutoryOrderOrNoOther e => .fact "Schuldner bestimmt eine andere Anrechnung" (absentEvidence e) [src]
  | .debtorSpecifiedAnotherOrder payment debtor when verified => .all [
      .check "Abweichende Bestimmung gehört zu genau diesem Schuldner und diesem Zahlungsvorgang"
        (payment == p.id && debtor == p.debtor && when.atTime == p.date.atTime),
      when.observed p.asOf "Der Schuldner gibt bei Leistung die Anrechnungsreihenfolge an" [src],
      .fact "Die Anrechnungsreihenfolge weicht rechtlich von Absatz 1 ab" verified [src]]
  | .unknown => .fact "Abweichende Bestimmung des Schuldners bleibt offen" .unknown [src]
  | .disputed => .fact "Abweichende Bestimmung des Schuldners ist streitig" .disputed [src]

def ComponentCase.standard (c : ComponentCase) : Guard :=
  let src := costPriority
  .all [c.scope src,c.payment.effected src,
    .fact "Gesetzliche Reihenfolge ist für die bewirkte Leistung einschlägig"
      (match c.direction with
       | .statutoryOrderOrNoOther e => e
       | .debtorSpecifiedAnotherOrder .. => if c.otherOrder.established then .no else .unknown
       | .unknown => .unknown
       | .disputed => .disputed) [src]]

def ComponentCase.rules (c : ComponentCase) : List (Branch String) :=
  let p := c.payment
  let amounts := c.parts.ordered p.sum
  [finding "statutory-cost-interest-principal-order" c.obligation.obligation
      s!"Der Leistung werden Kosten {amounts.costs}, Zinsen {amounts.interest} und Hauptforderung {amounts.principal} {p.currencyUnit} zugeordnet."
      [costPriority] c.standard p.date.atTime,
   finding "creditor-may-reject-another-component-order" c.obligation.obligation
      "Der Gläubiger ist bei nachgewiesener abweichender Tilgungsbestimmung berechtigt, die Annahme der Leistung abzulehnen."
      [creditorRefusal,costPriority] (.all [c.scope creditorRefusal,c.otherOrder]) p.date.atTime]

namespace Examples

open PerformanceBreach.Examples (occurred)

def payment : Payment := ⟨"Leistung L2","Daniel","Mara",25,"Cent",
  occurred "Leistung bei t34 bewirkt" 34,72,.yes,.yes⟩
def debtA : Debt := {
  key := ⟨"Vertrag A","Anspruch A","Geldschuld A",payment.debtor,payment.creditor⟩
  amount := .found 100, currencyUnit := payment.currencyUnit, accrued := .found 13
  inPoolAtPayment := .yes, dueAtPayment := .yes, securityClass := .found 0, burdenClass := .found 3 }
def debtB : Debt := {
  key := ⟨"Vertrag B","Anspruch B","Geldschuld B",payment.debtor,payment.creditor⟩
  amount := .found 200, currencyUnit := payment.currencyUnit, accrued := .found 9
  inPoolAtPayment := .yes, dueAtPayment := .yes, securityClass := .found 2, burdenClass := .found 1 }
def base : DebtCase := ⟨payment,[debtA,debtB],.yes,.noDetermination .yes,.yes,.yes,.unknown⟩
def choice : TimelyChoice := ⟨payment.id,payment.debtor,debtB.key.obligation,
  occurred "Schuldner bestimmt bei seiner Leistung die Verbindlichkeit B" 34,.yes⟩
def chosen : DebtCase := { base with determination := .stated choice }
def due : DebtCase := { base with debts := [{ debtA with dueAtPayment := .no, securityClass := .unknown },debtB] }
def heavier : DebtCase := { base with debts := [debtA,{ debtB with securityClass := debtA.securityClass }] }
def equallySecureAndBurdensome : Debt := {
  debtB with
  securityClass := debtA.securityClass
  burdenClass := debtA.burdenClass }
def older : DebtCase := { base with debts := [debtA,equallySecureAndBurdensome] }
def tied : DebtCase := { base with debts := [debtA,{ equallySecureAndBurdensome with accrued := debtA.accrued }] }
def partialOrder : DebtCase := { due with payment := { payment with sum := 210 } }
def amountOpen : DebtCase := {
  base with
  payment := { payment with sum := 110 }
  debts := [debtA,{ debtB with amount := .unknown }] }
def comparisonOpen : DebtCase := { base with debts := [debtA,{ debtB with securityClass := .unknown }] }
def incompletePortfolio : DebtCase := { base with debts := [debtA], rosterComplete := .no }

private def portions (r : DebtCase) : List (String × Rat) :=
  r.defaultAllocation.portions.map (fun p => (p.obligation,p.amount))

private def hasAge (r : DebtCase) : Bool :=
  r.defaultAllocation.portions.any (fun p => p.sources.contains olderDebt)

private def alsoOpen (g : Guard) : Bool := !g.established && !g.established false

private def chosenTarget (r : DebtCase) : Option String := match r.chosen with
  | .ok row => some row.key.obligation
  | .error _ => none

private def choiceRefuted (r : DebtCase) : Bool := match r.chosen with
  | .ok _ => false
  | .error g => g.established false

theorem debtorChoiceHasPriorityOnlyWhenGivenAtTheActualPayment :
  chosenTarget chosen = some debtB.key.obligation ∧
  chosen.defaultAllocation.portions.isEmpty ∧
  choiceRefuted { chosen with determination := .stated { choice with stated := occurred "zu spät" 35 } } ∧
  alsoOpen ({ chosen with determination := .unknown } : DebtCase).noChoice := by decide

theorem theHierarchySeesOnlyTheLegallyRemainingComparedDebts :
  portions due = [(debtB.key.obligation,mkRat 25 1)] ∧
  portions base = [(debtA.key.obligation,mkRat 25 1)] ∧
  portions heavier = [(debtB.key.obligation,mkRat 25 1)] ∧
  !hasAge heavier ∧
  portions older = [(debtB.key.obligation,mkRat 25 1)] ∧ hasAge older ∧
  (comparisonOpen.defaultAllocation.nextSelection.map alsoOpen) = some true := by decide

theorem equalPriorityProportionalDistributionAndLimitedRecordRemainExact :
  portions tied = [(debtA.key.obligation,mkRat 25 3),(debtB.key.obligation,mkRat 50 3)] ∧
  tied.defaultAllocation.stillUnassigned = 0 ∧
  portions partialOrder = [(debtB.key.obligation,mkRat 200 1)] ∧
  partialOrder.defaultAllocation.stillUnassigned = 10 ∧
  (partialOrder.defaultAllocation.nextSelection.map alsoOpen) = some true ∧
  (amountOpen.defaultAllocation.nextSelection.map alsoOpen) = some true ∧
  (incompletePortfolio.defaultAllocation.nextSelection.map alsoOpen) = some true := by decide

def components : Components := ⟨10,20,90⟩
def standard : ComponentCase :=
  ⟨payment,debtA.key,components,.yes,.statutoryOrderOrNoOther .yes⟩
def instead : ComponentCase := {
  standard with
  payment := { payment with wasActuallyEffected := .no }
  direction := .debtorSpecifiedAnotherOrder payment.id payment.debtor
    (occurred "Schuldner will zunächst auf die Hauptforderung zahlen" 34) .yes }

theorem alternateComponentOrderAuthorizesRefusalBeforeActualPayment :
  standard.standard.established ∧ components.ordered payment.sum = ⟨10,15,0⟩ ∧
  (instead.rules.find? (·.id == "payment-allocation-creditor-may-reject-another-component-order")).any (·.supported) ∧
  instead.standard.established false ∧
  alsoOpen ({ standard with direction := .unknown } : ComponentCase).standard := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"payment-allocation-" ++ id,description,findings,some payment.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "express-debt" "Der Schuldner bestimmt bei Zahlung wirksam die Verwendung für eine der beiden Geldschulden."
    chosen.rules,
  demo "express-debt-too-late" "Die Wahl wurde erst nach Bewirkung der Leistung erklärt. Eine weitere Bestimmung ist nicht abschließend geprüft."
    ({ chosen with determination := .stated { choice with stated := occurred "Erst später bestimmt" 35 } } : DebtCase).rules,
  demo "due-first" "Nur B ist fällig. Die Sicherheit der anderen, noch nicht fälligen Forderung steht offen."
    due.rules,
  demo "weaker-security" "Zwei fällige Schulden. A bietet nach rechtlich festgestellter Rangfolge geringere Sicherheit."
    base.rules,
  demo "heavier-burden" "Zwei fällige und gleich sichere Schulden. B belastet den Schuldner rechtlich stärker."
    heavier.rules,
  demo "older-debt" "Zwei fällige, gleich sichere und gleich lästige Schulden. B ist nach dem maßgeblichen Alter älter."
    older.rules,
  demo "exact-proportion" "Fälligkeit, Sicherheit, Belastung und Alter sind gleich. Das Verhältnis offener Beträge beträgt 100 zu 200."
    tied.rules,
  demo "some-order-open" "Die Zahlung deckt zuerst die fällige Schuld vollständig. Die rechtliche Auswahl der nicht fälligen Restschulden steht offen."
    partialOrder.rules,
  demo "security-comparison-open" "Zwei fällige Schulden. Ein rechtlich verlässlicher Vergleich ihrer Sicherheiten fehlt."
    comparisonOpen.rules,
  demo "amount-open" "Ein Vergleichsbetrag ist offen. Die Zahlung übersteigt den bereits bekannten Teil."
    amountOpen.rules,
  demo "portfolio-incomplete" "Eine Schuld ist bekannt. Die Akte über mögliche weitere einschlägige Verbindlichkeiten ist unvollständig."
    incompletePortfolio.rules,
  demo "component-waterfall" "Die Zahlung deckt sämtliche Kosten, einen Teil der Zinsen und keine Hauptforderung."
    standard.rules,
  demo "alternative-component-order" "Der Schuldner bietet an, entgegen der gesetzlichen Reihenfolge zuerst auf die Hauptforderung zu zahlen."
    instead.rules,
  demo "component-order-open" "Eine von der gesetzlichen Reihenfolge abweichende Bestimmung ist bei dieser Zahlung ungeklärt."
    ({ standard with direction := .unknown } : ComponentCase).rules]

end Examples

def package : Package := ⟨"payment-allocation",
  "Anrechnung auf mehrere Schulden und ihre Bestandteile (§§ 366–367 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.PaymentAllocation
