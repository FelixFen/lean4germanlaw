import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.PerformanceDetermination

namespace GermanLegalLean.BGB.FruitAndBurdenAllocation

open PerformanceDetermination (ExactAmount)

abbrev fruitScopeSource := "bgb.101.1.time-limited-fruit-entitlement"
abbrev severanceSource := "bgb.101.1.1.material-fruit-at-severance"
abbrev fruitDueSource := "bgb.101.1.2.other-fruit-at-due-time"
abbrev recurringFruitSource := "bgb.101.1.2.recurring-fruit-pro-rata"
abbrev expenseSource := "bgb.102.1.expense-reimbursement"
abbrev burdenScopeSource := "bgb.103.1.time-limited-burden"
abbrev recurringBurdenSource := "bgb.103.1.recurring-burden-pro-rata"
abbrev burdenDueSource := "bgb.103.1.other-burden-at-time-payable"

inductive Bound where
  | absent | known (time : Tick) | unknown | disputed
  deriving Repr

structure Window where
  fromTime : Bound := .unknown
  untilTime : Bound := .unknown
  deriving Repr

def BoundaryGuard (bound : Bound) (source label : String) (compare : Tick → Bool) : Guard :=
  match bound with
  | .absent => .fact (label ++ " ist nachweislich unbegrenzt") .yes [source]
  | .known n => .check s!"{label} t={n} ergibt zeitliche Zuordnung" (compare n)
  | .unknown => .fact label .unknown [source]
  | .disputed => .fact label .disputed [source]

def Window.inOrder (window : Window) (source : String) (guard : Guard) : Guard :=
  match window.fromTime, window.untilTime with
  | .known a, .known b => if a < b then guard else
      .fact "Ende liegt nach dem Beginn desselben Zeitraums" .disputed [source]
  | _, _ => guard

/-- Boundaries are supplied after legal determination. The right edge is the
    first time outside the window. An absent boundary requires affirmative input. -/
def Window.limited (window : Window) (source : String) : Guard :=
  let present := fun (bound : Bound) (label : String) => match bound with
    | .known n => Guard.check s!"{label} t={n} bestimmt" true
    | .absent => .check (label ++ " unbegrenzt") false
    | .unknown => .fact label .unknown [source]
    | .disputed => .fact label .disputed [source]
  window.inOrder source (.any [present window.fromTime "Rechtlich bestimmter Beginn",
    present window.untilTime "Rechtlich bestimmtes Ende"])

def Window.contains (window : Window) (source : String) (time : Tick) : Guard := window.inOrder source (.all [
  BoundaryGuard window.fromTime source "Rechtlicher Beginn" (fun a => a ≤ time),
  BoundaryGuard window.untilTime source "Erste Zeitmarke nach dem Zeitraum" (fun b => time < b)])

structure BillingPeriod where
  starts : Tick
  ends : Tick
  total : Option Int
  unit : String
  legallyUniform : Evidence := .unknown
  deriving Repr

def BillingPeriod.scope (period : BillingPeriod) (source : String) : Guard := .all [
  .check s!"Voller Bezugszeitraum von t={period.starts} bis vor t={period.ends}"
    (period.starts < period.ends),
  .fact "Bezugszeitraum und gleiche zeitliche Recheneinheiten sind für diese Aufteilung maßgeblich"
    period.legallyUniform [source]]

def Window.share (window : Window) (period : BillingPeriod) : Option ExactAmount :=
  let start := match window.fromTime with
    | .absent => some period.starts
    | .known n => some (max period.starts n)
    | _ => none
  let stop := match window.untilTime with
    | .absent => some period.ends
    | .known n => some (min period.ends n)
    | _ => none
  match start, stop with
  | some a, some b => if b > a && period.ends > period.starts then
      match period.total with
      | some amount => if period.unit.isEmpty then some ⟨b - a, period.ends - period.starts, "Anteil"⟩
        else some ⟨amount * Int.ofNat (b - a), period.ends - period.starts, period.unit⟩
      | none => some ⟨b - a, period.ends - period.starts, "Anteil"⟩
    else none
  | _, _ => none

def Window.shareGuard (window : Window) (period : BillingPeriod) (source : String) : Guard :=
  window.inOrder source (.all [period.scope source,
    BoundaryGuard window.fromTime source "Zeitanteil ab Beginn" (fun i => i < period.ends),
    BoundaryGuard window.untilTime source "Zeitanteil bis Ende" (fun i => period.starts < i)])

inductive LegalTime where
  | fixed (time : Tick) | absent | unknown | disputed
  deriving Repr

def LegalTime.inWindow (time : LegalTime) (window : Window) (source label : String) : Guard :=
  match time with
  | .fixed t => .all [.fact s!"{label} t={t}" .yes [source], window.contains source t]
  | .absent => .fact label .no [source]
  | .unknown => .fact label .unknown [source]
  | .disputed => .fact label .disputed [source]

def LegalTime.tick : LegalTime → Option Tick
  | .fixed t => some t
  | _ => none

inductive FruitKind where
  | usePayment | enjoymentPayment | interest | profitShare | otherRecurring | other
  | unknown | disputed
  deriving Repr

def FruitKind.isRecurring (kind : FruitKind) : Evidence :=
  match kind with
  | .usePayment | .enjoymentPayment | .interest | .profitShare | .otherRecurring => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

structure FruitCase where
  claimant : String
  fruit : Objects.YieldFacts
  entitlement : Evidence := .unknown
  differentAllocationRule : Evidence := .unknown
  window : Window := {}
  materialOnUnderlyingThing : Evidence := .unknown
  kind : FruitKind := .unknown
  detached : LegalTime := .unknown
  due : LegalTime := .unknown
  billing : Option BillingPeriod := none
  deriving Repr

def FruitCase.basis (f : FruitCase) : Guard := .any (
  ((Objects.yieldRules f.fruit).filter (fun b => b.sources.any (fun source =>
    source == Objects.materialFruitsSource || source == Objects.rightsFruitsSource ||
    source == Objects.legalFruitsSource))).map Branch.guard)

def FruitCase.scope (f : FruitCase) : Guard := .all [
  .check "Berechtigter und konkrete Bezugsposition bezeichnet" (!f.claimant.isEmpty), f.basis,
  .fact "Person ist für diese Sache oder dieses Recht zum Fruchtbezug berechtigt" f.entitlement [fruitScopeSource],
  f.window.limited fruitScopeSource,
  .deny (.fact "Andere Bestimmung regelt gerade diese zeitliche Zuordnung" f.differentAllocationRule [fruitScopeSource])]

def FruitCase.material (f : FruitCase) : Guard := .any [
  .any (((Objects.yieldRules f.fruit).filter (fun branch =>
    branch.sources.contains Objects.materialFruitsSource)).map Branch.guard),
  match f.fruit.originKind with
  | .right => .fact "Kraft Rechts bezogenes Erzeugnis oder Bestandteil fällt sachlich unter § 99 Abs. 1"
      f.materialOnUnderlyingThing [severanceSource, Objects.materialFruitsSource]
  | .thing => .bottom
  | .unknown => .fact "Rechtsfrucht betrifft materielles Erzeugnis oder Bestandteil" .unknown [severanceSource]
  | .disputed => .fact "Rechtsfrucht betrifft materielles Erzeugnis oder Bestandteil" .disputed [severanceSource]]

def FruitCase.subject (f : FruitCase) : String :=
  s!"{f.fruit.yieldItem} aus {f.fruit.origin} – Bezugsberechtigter {f.claimant}"

structure CostCase where
  claimant : String
  recipient : String
  fruitId : String
  obligedToSurrender : Evidence := .unknown
  costsUsedToObtainFruit : Evidence := .unknown
  costsEconomicallyProper : Evidence := .unknown
  properCost : Option Nat := none
  fruitValue : Option Nat := none
  properCostPositive : Evidence := .unknown
  fruitValuePositive : Evidence := .unknown
  unit : String := "EUR-Cent"
  deriving Repr

def CostCase.cap (f : CostCase) : Option Nat := do
  let cost ← f.properCost
  let value ← f.fruitValue
  pure (min cost value)

def positiveAmount (label : String) (amount : Option Nat) (knownPositive : Evidence) : Guard :=
  match amount with
  | none => .fact (label ++ " positiv, Höhe offen") knownPositive [expenseSource]
  | some n => if (n > 0 && knownPositive == .no) || (n == 0 && knownPositive == .yes) then
      .fact (label ++ " widersprüchlich beziffert") .disputed [expenseSource]
    else .all [.fact (label ++ " ohne entgegenstehenden Befund")
      (if knownPositive == .disputed then .disputed else .yes) [expenseSource],
      .check s!"{label} {n} in der angegebenen Einheit" (n > 0)]

structure BurdenCase where
  subject : String
  obligatedParty : String
  burdenId : String
  isBurdenOfThingOrRight : Evidence := .unknown
  boundToBear : Evidence := .unknown
  differentAllocationRule : Evidence := .unknown
  window : Window := {}
  regularlyRecurring : Evidence := .unknown
  payable : LegalTime := .unknown
  billing : Option BillingPeriod := none
  deriving Repr

def BurdenCase.scope (f : BurdenCase) : Guard := .all [
  .check "Sache oder Recht, Last und Verpflichteter bezeichnet"
    (!f.subject.isEmpty && !f.obligatedParty.isEmpty && !f.burdenId.isEmpty),
  .fact "Festgestellte Last gerade dieser Sache oder dieses Rechts" f.isBurdenOfThingOrRight [burdenScopeSource],
  .fact "Verpflichtung dieser Person zur Tragung gerade dieser Last" f.boundToBear [burdenScopeSource],
  f.window.limited burdenScopeSource,
  .deny (.fact "Andere Bestimmung regelt gerade diese zeitliche Zuordnung" f.differentAllocationRule [burdenScopeSource])]

inductive Effect where
  | materialFruit | otherFruit | recurringFruit (share : Option ExactAmount)
  | costReimbursement (amount : Option Nat) (unit : String)
  | recurringBurden (share : Option ExactAmount) | otherBurden
  deriving Repr, DecidableEq

def Effect.label : Effect → String
  | .materialFruit => "Der bezeichnete Sachfruchtanteil gebührt der Person wegen der Trennung im Bezugszeitraum."
  | .otherFruit => "Die bezeichnete andere Frucht gebührt der Person wegen Fälligkeit im Bezugszeitraum."
  | .recurringFruit a => "Der Bezugsberechtigte erhält den Zeitanteil des bezeichneten Ertrags. Berechnung "
      ++ (a.map ExactAmount.render).getD "offen"
  | .costReimbursement a u => "Dem Herausgabepflichtigen gebührt Ersatz der angemessenen Gewinnungskosten bis zum Fruchtwert. Betrag "
      ++ (a.map (fun n => s!"{n} {u}")).getD "offen"
  | .recurringBurden a => "Die bezeichnete Person trägt den Zeitanteil der regelmäßig wiederkehrenden Last. Berechnung "
      ++ (a.map ExactAmount.render).getD "offen"
  | .otherBurden => "Die bezeichnete Person trägt die andere Last wegen der Zahlungspflicht im Bezugszeitraum."

def billingGuard (window : Window) (billing : Option BillingPeriod) (source : String) : Guard :=
  match billing with
  | some period => window.shareGuard period source
  | none => .fact "Maßgeblicher voller Bezugszeitraum dieser wiederkehrenden Position" .unknown [source]

def fruitRules (f : FruitCase) : List (Branch Effect) :=
  let recurring := Guard.fact "Vergütung für Gebrauch oder Fruchtgenuss, Zins, Gewinnanteil oder anderer regelmäßiger Ertrag"
    f.kind.isRecurring [recurringFruitSource]
  let other := Guard.all [f.scope, .deny f.material]
  [⟨"fruit-at-severance", [fruitScopeSource, severanceSource, Objects.materialFruitsSource], f.subject,
      .materialFruit, .all [f.scope, f.material,
        f.detached.inWindow f.window severanceSource "Trennung dieses Erzeugnisses oder Bestandteils"], f.detached.tick⟩,
   ⟨"fruit-at-due-time", [fruitScopeSource, fruitDueSource], f.subject, .otherFruit,
      .all [other, .deny recurring, f.due.inWindow f.window fruitDueSource "Fälligkeit gerade dieser Frucht"], f.due.tick⟩,
   ⟨"fruit-pro-rata", [fruitScopeSource, recurringFruitSource], f.subject,
      .recurringFruit (f.billing.bind f.window.share),
      .all [other, recurring, billingGuard f.window f.billing recurringFruitSource], none⟩]

def costRules (f : CostCase) : List (Branch Effect) :=
  [⟨"fruit-cost-reimbursement", [expenseSource], s!"{f.claimant} gegenüber {f.recipient} – Gewinnung von {f.fruitId}",
    .costReimbursement f.cap f.unit, .all [
    .check "Herausgabepflichtiger, Empfänger und bezeichnete Früchte bestimmt"
      (!f.claimant.isEmpty && !f.recipient.isEmpty && f.claimant != f.recipient && !f.fruitId.isEmpty),
    .fact "Herausgabepflicht für dieselben Früchte" f.obligedToSurrender [expenseSource],
    .fact "Aufwand zur Gewinnung gerade dieser Früchte verwendet" f.costsUsedToObtainFruit [expenseSource],
    .fact "Ersatzfähig bezeichneter Teil entspricht ordnungsmäßiger Wirtschaft" f.costsEconomicallyProper [expenseSource],
    .check "Maßeinheit für Kosten und Fruchtwert bezeichnet" (!f.unit.isEmpty),
    positiveAmount "Ordnungsmäßiger Gewinnungsaufwand" f.properCost f.properCostPositive,
    positiveAmount "Wert derselben Früchte" f.fruitValue f.fruitValuePositive], none⟩]

def burdenRules (f : BurdenCase) : List (Branch Effect) :=
  let recurring := Guard.fact "Diese Last kehrt regelmäßig wieder" f.regularlyRecurring [recurringBurdenSource]
  let subject := s!"{f.burdenId} aus {f.subject} – Verpflichteter {f.obligatedParty}"
  [⟨"burden-pro-rata", [burdenScopeSource, recurringBurdenSource], subject,
      .recurringBurden (f.billing.bind f.window.share),
      .all [f.scope, recurring, billingGuard f.window f.billing recurringBurdenSource], none⟩,
   ⟨"burden-at-time-payable", [burdenScopeSource, burdenDueSource], subject, .otherBurden,
      .all [f.scope, .deny recurring,
        f.payable.inWindow f.window burdenDueSource "Rechtlicher Zeitpunkt der Entrichtung gerade dieser Last"], f.payable.tick⟩]

def sampleCrop : FruitCase := {
  claimant := "B"
  fruit := {
    yieldItem := "Ernteabschnitt E", origin := "Grundstück G", originKind := .thing,
    naturalProductOfThing := .yes, proceedsAsIntended := .yes },
  entitlement := .yes, differentAllocationRule := .no, window := ⟨.known 30, .known 80⟩,
  detached := .fixed 30, due := .fixed 85, kind := .other }

def sampleCropByRight : FruitCase := { sampleCrop with
  fruit := { sampleCrop.fruit with origin := "Bezeichnetes Gewinnungsrecht R", originKind := .right },
  materialOnUnderlyingThing := .yes }

def sampleRight : FruitCase := { sampleCropByRight with
  fruit := { sampleCropByRight.fruit with yieldItem := "Einmaliger Ertrag E" },
  materialOnUnderlyingThing := .no, due := .fixed 60 }

def sampleInterest : FruitCase := { sampleRight with
  fruit := { sampleRight.fruit with yieldItem := "Zinsjahr E" }, kind := .interest, due := .fixed 100,
  billing := some ⟨0, 100, some 1800, "EUR-Cent", .yes⟩ }

def sampleExpenses : CostCase := {
  claimant := "H", recipient := "B", fruitId := "Ernteabschnitt E", obligedToSurrender := .yes,
  costsUsedToObtainFruit := .yes, costsEconomicallyProper := .yes, properCost := some 1500, fruitValue := some 900 }

def sampleBurden : BurdenCase := {
  subject := "Grundstück G", obligatedParty := "B", burdenId := "Wiederkehrende Last A",
  isBurdenOfThingOrRight := .yes, boundToBear := .yes, differentAllocationRule := .no,
  window := ⟨.absent, .known 75⟩, regularlyRecurring := .yes, payable := .fixed 100,
  billing := some ⟨25, 100, some 4800, "EUR-Cent", .yes⟩ }

def status (branches : List (Branch Effect)) (id : String) : Option Evidence :=
  (branches.find? (fun b => b.id == id)).map fun b =>
    if b.supported then .yes else if b.guard.established false then .no else
    if b.guard.gaps.any (fun p => p.evidence == .disputed) then .disputed else .unknown

def results (branches : List (Branch Effect)) : List Effect :=
  (supportedBranches branches).map Branch.outcome

theorem physicalRightFruitFollowsSeveranceDespiteLaterMaturity :
    results (fruitRules sampleCropByRight) = [.materialFruit] ∧
    results (fruitRules { sampleCropByRight with detached := .fixed 80, due := .fixed 32 }) = [] ∧
    status (fruitRules { sampleCropByRight with detached := .unknown }) "fruit-at-severance" = some .unknown := by decide

theorem singleReturnUsesMaturityAndOtherRuleCanOverride :
    results (fruitRules sampleRight) = [.otherFruit] ∧
    status (fruitRules { sampleRight with due := .fixed 20 }) "fruit-at-due-time" = some .no ∧
    status (fruitRules { sampleRight with differentAllocationRule := .yes }) "fruit-at-due-time" = some .no ∧
    status (fruitRules { sampleRight with differentAllocationRule := .unknown }) "fruit-at-due-time" = some .unknown := by decide

theorem recurringFruitDividesByTimeInsteadOfMaturity :
    results (fruitRules sampleInterest) = [.recurringFruit (some ⟨90000, 100, "EUR-Cent"⟩)] ∧
    results (fruitRules { sampleInterest with billing := some ⟨0, 100, none, "EUR-Cent", .yes⟩ }) =
      [.recurringFruit (some ⟨50, 100, "Anteil"⟩)] ∧
    status (fruitRules { sampleInterest with billing := none }) "fruit-pro-rata" = some .unknown := by decide

theorem expenseCapNoHigherThanCostOrValue (f : CostCase) (cost value cap : Nat)
    (hc : f.properCost = some cost) (hv : f.fruitValue = some value) (h : f.cap = some cap) :
    cap ≤ cost ∧ cap ≤ value := by
  simp [CostCase.cap, hc, hv] at h
  rw [← h]
  exact ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

theorem reimbursementNeedsSurrenderAndProperCosts :
    results (costRules sampleExpenses) = [.costReimbursement (some 900) "EUR-Cent"] ∧
    results (costRules { sampleExpenses with properCost := some 600 }) = [.costReimbursement (some 600) "EUR-Cent"] ∧
    results (costRules { sampleExpenses with fruitValue := none, fruitValuePositive := .yes }) =
      [.costReimbursement none "EUR-Cent"] ∧
    status (costRules { sampleExpenses with costsEconomicallyProper := .no }) "fruit-cost-reimbursement" = some .no ∧
    status (costRules { sampleExpenses with obligedToSurrender := .unknown }) "fruit-cost-reimbursement" = some .unknown := by decide

theorem recurringBurdenAndSingleBurdenUseDifferentTimes :
    results (burdenRules sampleBurden) = [.recurringBurden (some ⟨240000, 75, "EUR-Cent"⟩)] ∧
    results (burdenRules { sampleBurden with regularlyRecurring := .no, payable := .fixed 74 }) = [.otherBurden] ∧
    results (burdenRules { sampleBurden with regularlyRecurring := .no, payable := .fixed 75 }) = [] ∧
    results (burdenRules { sampleBurden with differentAllocationRule := .yes }) = [] := by decide

theorem unknownAndDisputedBoundariesStayVisible :
    status (fruitRules { sampleInterest with window := ⟨.unknown, .known 80⟩ }) "fruit-pro-rata" = some .unknown ∧
    status (fruitRules { sampleInterest with window := ⟨.disputed, .known 80⟩ }) "fruit-pro-rata" = some .disputed ∧
    status (fruitRules { sampleInterest with window := ⟨.known 80, .known 20⟩ }) "fruit-pro-rata" = some .disputed ∧
    status (fruitRules { sampleCrop with window := ⟨.known 80, .known 20⟩ }) "fruit-at-severance" = some .disputed := by decide

private def sample (id description : String) (branches : List (Branch Effect)) : PackageCase :=
  ⟨"fba-" ++ id, description, branches.map (Branch.map Effect.label), none, [], []⟩

def cases : List PackageCase := [
  sample "crop" "Ein Ernteabschnitt wird am ersten Tag eines begrenzten Fruchtbezugs abgetrennt." (fruitRules sampleCrop),
  sample "crop-by-right" "Die Sachfrucht wird durch ein Recht bezogen. Ihre spätere Fälligkeit bestimmt die Zuteilung nicht." (fruitRules sampleCropByRight),
  sample "crop-too-late" "Die Sachfrucht wird erstmals nach Ende des Bezugs abgetrennt. Eine frühere Fälligkeit ist belegt." (fruitRules { sampleCropByRight with detached := .fixed 80, due := .fixed 32 }),
  sample "crop-time-open" "Der Trennungszeitpunkt in der Fallakte ist offen." (fruitRules { sampleCropByRight with detached := .unknown }),
  sample "nonrecurring" "Ein einmaliger Ertrag aus einem Recht wird im Bezugszeitraum fällig." (fruitRules sampleRight),
  sample "nonrecurring-before" "Der einmalige Ertrag wurde vor Beginn der Berechtigung fällig." (fruitRules { sampleRight with due := .fixed 20 }),
  sample "special-fruit-rule" "Eine andere Rechtsbestimmung verdrängt die gesetzliche Zeitzuteilung für diesen Ertrag." (fruitRules { sampleRight with differentAllocationRule := .yes }),
  sample "special-fruit-rule-open" "Die anwendbare Sonderregel für diese Zuteilung bleibt offen." (fruitRules { sampleRight with differentAllocationRule := .unknown }),
  sample "interest" "Der volle Zins wird am Ende einer Bezugsperiode von 100 Einheiten fällig. Die Berechtigung deckt davon 50 Einheiten." (fruitRules sampleInterest),
  sample "interest-only-share" "Die Zinsperiode ist bestimmt. Der Gesamtbetrag ist unbekannt, der Zeitanteil berechenbar."
    (fruitRules { sampleInterest with billing := some ⟨0, 100, none, "EUR-Cent", .yes⟩ }),
  sample "interest-period-open" "Der Gesamtbezugszeitraum des wiederkehrenden Ertrags bleibt offen." (fruitRules { sampleInterest with billing := none }),
  sample "interest-start-open" "Der Umfang des Bezugs ist wegen des unbekannten Beginns offen." (fruitRules { sampleInterest with window := ⟨.unknown, .known 80⟩ }),
  sample "inconsistent-time" "Die beiden rechtlich bezeichneten Zeitgrenzen sind widersprüchlich." (fruitRules { sampleInterest with window := ⟨.known 80, .known 20⟩ }),
  sample "inconsistent-crop-time" "Die Eingabe kehrt Beginn und Ende des Bezugszeitraums für abgetrennte Früchte um."
    (fruitRules { sampleCrop with window := ⟨.known 80, .known 20⟩ }),
  sample "expense-capped" "Ordnungsmäßige Gewinnungskosten von 1.500 Cent. Wert der herauszugebenden Früchte 900 Cent." (costRules sampleExpenses),
  sample "expense-below-cap" "Ordnungsmäßiger Anteil der Gewinnungskosten unterhalb des Fruchtwerts." (costRules { sampleExpenses with properCost := some 600 }),
  sample "expense-amount-open" "Ein positiver Fruchtwert ist bekannt. Sein genauer Betrag bleibt offen." (costRules { sampleExpenses with fruitValue := none, fruitValuePositive := .yes }),
  sample "expense-not-proper" "Der Aufwand entspricht im beanspruchten Umfang nicht ordnungsmäßiger Wirtschaft." (costRules { sampleExpenses with costsEconomicallyProper := .no }),
  sample "expense-duty-open" "Die Herkunft des Aufwands ist geklärt. Eine Herausgabepflicht bleibt offen." (costRules { sampleExpenses with obligedToSurrender := .unknown }),
  sample "recurring-burden" "Die Pflicht bezüglich der wiederkehrenden Last endet nach 50 von insgesamt 75 Bezugseinheiten." (burdenRules sampleBurden),
  sample "burden-last-day" "Einmalige Last wird vor dem rechtlich abgegrenzten Ende der Verpflichtung zu entrichten." (burdenRules { sampleBurden with regularlyRecurring := .no, payable := .fixed 74 }),
  sample "burden-after" "Einmalige Last ist erstmals an der exklusiven Endmarke zu entrichten." (burdenRules { sampleBurden with regularlyRecurring := .no, payable := .fixed 75 }),
  sample "burden-special" "Eine einschlägige abweichende Regelung ist belegt." (burdenRules { sampleBurden with differentAllocationRule := .yes })]

def package : Package := ⟨"fruit-and-burden-allocation", "Fruchtbezug, Gewinnungskosten und Lasten (§§ 101–103 BGB)", cases⟩

end GermanLegalLean.BGB.FruitAndBurdenAllocation
