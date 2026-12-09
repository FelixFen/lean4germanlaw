import GermanLegalLean.Statutes.BGB.TestamentaryLegacyObjectExtent

namespace GermanLegalLean.BGB.TestamentaryLegacyProcurement

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Scope ScopeKey)
open TestamentaryLegacyAllocation.Burden (RoleAt)
open TestamentaryLegacyObjectExtent (Item Interpretation)
open MortgageEstablishmentAndScope (Money)

abbrev foreignSource := "bgb.2169.1.1.specific-non-estate-object-ineffective-in-that-extent"
abbrev willSource := "bgb.2169.1.1.intent-includes-object-even-outside-estate"
abbrev possessionSource := "bgb.2169.2.1.possession-included-in-doubt"
abbrev advantageSource := "bgb.2169.2.1.no-statutory-possession-presumption-without-legal-advantage"
abbrev performanceSource := "bgb.2169.3.1.testators-claim-for-performance-included-in-doubt"
abbrev compensationSource := "bgb.2169.3.1.testators-value-claim-for-later-loss-included-in-doubt"
abbrev alienationSource := "bgb.2169.4.1.alienation-obligation-excludes-estate-membership-for-para-one"
abbrev procurementSource := "bgb.2170.1.1.burdened-person-must-procure-effectively-bequeathed-non-estate-object"
abbrev unavailableSource := "bgb.2170.2.1.obligated-person-pays-value-if-procurement-impossible-for-them"
abbrev excessiveSource := "bgb.2170.2.2.disproportionate-expense-allows-discharge-by-paying-value"
private abbrev burdenSource := "bgb.2147.1.eligible-legacy-burden"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def disputed (label : String) (refs : List String) : Guard := premise label .disputed refs

private def same (condition : Bool) (label : String) (refs : List String) : Guard :=
  if condition then .top else missing label refs

/-- The order comparison is meaningful only after the underlying event is established. -/
def observedThrough (e : Observed) (label : String) (through : Tick) (refs : List String) : Guard :=
  if e.occurred == .yes then e.byTime label through refs else premise label e.occurred refs

private def issueReport (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then time else none⟩

inductive SubstituteKind where
  | possession | performanceClaim | valueClaim | coOwnership | removalRight
  deriving BEq, Repr

structure SubstituteReading where
  key : ScopeKey
  checkedAt : Tick
  target : String
  kind : SubstituteKind
  result : Interpretation := .unknown
  legallyChecked : Evidence := .unknown
  deriving Repr

def SubstituteReading.includes (r : SubstituteReading) (s : Scope) (target : String)
    (kind : SubstituteKind) (refs : List String) : Guard :=
  if r.key != s.key || r.checkedAt != s.asOf || r.target != target || r.kind != kind then
    missing "Auslegungsbefund betrifft diese Klausel, Rechtsposition und Bewertung" refs
  else if r.legallyChecked != .yes then premise "Rechtlich geprüfte Auslegung für diese Ersatzposition" r.legallyChecked refs
  else match r.result with
    | .statutoryDoubt => premise "Nach konkreter Auslegung verbleibt von der Zweifelsregel erfasster Zweifel" .yes refs
    | .sameOutcome => premise "Der ermittelte Wille erfasst diese Ersatzposition ebenfalls" .yes refs
    | .differentOutcome => premise "Der ermittelte Wille erfasst diese Ersatzposition nicht" .no refs
    | .unknown => missing "Auslegung der Zuwendung für die bezeichnete Ersatzposition" refs
    | .disputed => disputed "Auslegung der Zuwendung für diese Ersatzposition ist streitig" refs

structure AlienationReview where
  key : ScopeKey
  testator : String
  atOpening : Tick
  onDispositionOfTheExactlyIdentifiedExtent : Evidence := .unknown
  deriving Repr

def AlienationReview.obliges (f : AlienationReview) (i : Item) : Guard :=
  let refs := [alienationSource]
  if f.key != i.s.key || f.testator != i.s.key.testator || f.atOpening != i.s.key.fall then
    missing "Veräußerungspflicht ist zum Erbfall für denselben Gegenstand und Erblasser geprüft" refs
  else premise "Der Erblasser war zur Veräußerung des gerade vermachten Ausschnitts verpflichtet"
    f.onDispositionOfTheExactlyIdentifiedExtent refs

structure ForeignDirection where
  key : ScopeKey
  beneficiary : String
  assessedAt : Tick
  grantsDespiteNonEstate : Evidence := .unknown
  deriving Repr

structure MerePossession where
  key : ScopeKey
  possession : String
  possessor : String
  actualPositionAt : Tick
  beneficiary : String
  heldOnlyPossessionAtOpening : Evidence := .unknown
  confersLegalAdvantageOnBeneficiary : Evidence := .unknown
  reading : SubstituteReading
  deriving Repr

def MerePossession.scope (p : MerePossession) (i : Item) (beneficiary : String) : Guard :=
  let refs := [possessionSource, advantageSource]
  .all [i.thing refs,
    same (p.key == i.s.key && p.possessor == i.s.key.testator && p.actualPositionAt == i.s.key.fall && p.beneficiary == beneficiary)
      "Besitzposition, Erbfall, Erblasser und Bedachter betreffen dieselbe Sache und denselben Ausschnitt" refs,
    .check "Die konkrete Besitzposition ist bezeichnet" !p.possession.isEmpty,
    if i.partOfEstateAtOpening == .yes && p.heldOnlyPossessionAtOpening == .yes then
      disputed "Akten weisen zugleich bloßen Besitz und Nachlasszugehörigkeit der Sache in demselben Ausschnitt aus" refs
    else premise "Der Erblasser hatte bei Erbfall an der vermachten Sache allein die bezeichnete Besitzposition"
      p.heldOnlyPossessionAtOpening refs]

def MerePossession.included (p : MerePossession) (i : Item) (beneficiary : String) : Guard :=
  let refs := [possessionSource, advantageSource]
  .all [p.scope i beneficiary,
    premise "Gerade diese Besitzposition verschafft der bedachten Person einen rechtlichen Vorteil"
      p.confersLegalAdvantageOnBeneficiary refs,
    p.reading.includes i.s p.possession .possession refs]

def MerePossession.excludedForNoAdvantage (p : MerePossession) (i : Item) (beneficiary : String) : Guard :=
  .all [p.scope i beneficiary,
    .deny (premise "Gerade diese Besitzposition gewährt der bedachten Person einen rechtlichen Vorteil"
      p.confersLegalAdvantageOnBeneficiary [advantageSource])]

structure PerformanceClaim where
  key : ScopeKey
  claim : String
  holder : String
  debtor : String
  atOpening : Tick
  existsAndTargetsThisSpecificObject : Evidence := .unknown
  reading : SubstituteReading
  deriving Repr

def PerformanceClaim.included (c : PerformanceClaim) (i : Item) : Guard :=
  let refs := [performanceSource]
  .all [i.legacy.guard refs,
    same (c.key == i.s.key && c.holder == i.s.key.testator && c.atOpening == i.s.key.fall)
      "Anspruch gehört zu diesem Erblasser, Erbfall und gerade dem vermachten Gegenstand" refs,
    .check "Der konkret geprüfte Leistungsanspruch und sein Schuldner sind bezeichnet"
      (!c.claim.isEmpty && !c.debtor.isEmpty && c.debtor != c.holder),
    premise "Der Erblasser hat beim Erbfall einen Anspruch auf Leistung genau des bezeichneten Gegenstands"
      c.existsAndTargetsThisSpecificObject refs,
    c.reading.includes i.s c.claim .performanceClaim refs]

inductive LossKind where
  | perished | withdrawn | other | unknown | disputed
  deriving Repr

structure Loss where
  key : ScopeKey
  event : String
  kind : LossKind
  occurred : Observed := {}
  qualifiedLossOfThisObject : Evidence := .unknown
  deriving Repr

def Loss.review (loss : Loss) (i : Item) : Guard :=
  let refs := [compensationSource]
  .all [same (loss.key == i.s.key) "Verlustereignis gehört zu dieser Klausel und genau ihrem Gegenstand" refs,
    .check "Verlustereignis ist identifiziert" !loss.event.isEmpty,
    premise "Dieses Ereignis stellt Untergang oder Entziehung gerade dieses Gegenstands rechtlich bestimmt dar"
      loss.qualifiedLossOfThisObject refs,
    match loss.kind with
    | .perished | .withdrawn => .top
    | .other => .bottom
    | .unknown => missing "Untergang oder Entziehung ist rechtlich einzuordnen" refs
    | .disputed => disputed "Maßgeblicher Untergang oder Entziehung ist streitig" refs,
    observedThrough loss.occurred "Beobachtung von Untergang oder Entziehung" i.s.asOf refs,
    (match i.s.gift.will.executed.occurred, i.s.gift.will.executed.time, loss.occurred.occurred, loss.occurred.time with
     | .yes, some order, .yes, some event =>
       if event == order || event == i.s.key.fall then
         missing "Reihenfolge bei derselben Zeitmarke ist für Anordnung, Verlust und Erbfall nicht geklärt" refs
       else .check "Verlust liegt nach der Anordnung und vor dem Erbfall" (order < event && event < i.s.key.fall)
     | _, _, _, _ => missing "Belegte Zeiten von Anordnung und Verlust" refs)]

structure ValueClaim where
  key : ScopeKey
  claim : String
  holder : String
  debtor : String
  fromEvent : String
  atOpening : Tick
  claimForValueBecauseOfThisEvent : Evidence := .unknown
  reading : SubstituteReading
  deriving Repr

def ValueClaim.included (c : ValueClaim) (loss : Loss) (i : Item) : Guard :=
  let refs := [compensationSource]
  .all [i.legacy.guard refs, loss.review i,
    same (c.key == i.s.key && c.holder == i.s.key.testator && c.atOpening == i.s.key.fall && c.fromEvent == loss.event)
      "Wertersatzanspruch gehört zu Erblasser, Gegenstand, Erbfall und demselben Verlustereignis" refs,
    .check "Der konkret geprüfte Wertersatzanspruch und sein Schuldner sind bezeichnet"
      (!c.claim.isEmpty && !c.debtor.isEmpty && c.debtor != c.holder),
    premise "Dem Erblasser steht zum Erbfall der Anspruch auf Ersatz des Wertes gerade wegen dieses Ereignisses zu"
      c.claimForValueBecauseOfThisEvent refs,
    c.reading.includes i.s c.claim .valueClaim refs]

structure ObjectReview where
  item : Item
  beneficiary : String
  specificallyIdentifiedObject : Evidence := .unknown
  alienation : Option AlienationReview := none
  instruction : Option ForeignDirection := none
  possession : Option MerePossession := none
  performance : Option PerformanceClaim := none
  loss : Option Loss := none
  valueClaim : Option ValueClaim := none
  deriving Repr

def ObjectReview.scope (f : ObjectReview) (refs : List String) : Guard := .all [
  f.item.legacy.guard refs,
  .check "Bedachte Person ist im untersuchten Ausschnitt bezeichnet" !f.beneficiary.isEmpty,
  premise "Es ist ein bestimmter Gegenstand genau in diesem Ausschnitt zugewendet" f.specificallyIdentifiedObject refs]

def ObjectReview.obligedToAlienate (f : ObjectReview) : Guard :=
  match f.alienation with
  | some review => review.obliges f.item
  | none => missing "Eine etwaige Pflicht des Erblassers zur Veräußerung dieses Gegenstands wurde am Erbfall geprüft" [alienationSource]

def ObjectReview.foreignForSection2169 (f : ObjectReview) : Guard := .all [f.scope [foreignSource],
  .any [.deny (premise "Der konkrete Gegenstand gehört tatsächlich zum Nachlass beim Erbfall"
      f.item.partOfEstateAtOpening [foreignSource]), f.obligedToAlienate]]

def ObjectReview.direction (f : ObjectReview) : Guard :=
  let refs := [willSource]
  match f.instruction with
  | some d =>
    if d.key == f.item.s.key && d.beneficiary == f.beneficiary && d.assessedAt == f.item.s.asOf then
      premise "Der konkret ausgelegte Wille wendet diesen Gegenstand auch für den Fall fehlender Nachlasszugehörigkeit zu"
        d.grantsDespiteNonEstate refs
    else missing "Auslegung für dieselbe Klausel, denselben Bedachten und den geprüften Ausschnitt" refs
  | none => missing "Erblasserwille für den Fall fehlender Nachlasszugehörigkeit" refs

def ObjectReview.invalidAsSpecificObject (f : ObjectReview) : Guard :=
  .all [f.foreignForSection2169, .deny f.direction]

def ObjectReview.validUnderForeignObjectRule (f : ObjectReview) : Guard :=
  .all [f.foreignForSection2169, f.direction]

def ObjectReview.performanceClaimGuard (f : ObjectReview) : Guard :=
  match f.performance with
  | some claim => .all [f.scope [performanceSource], claim.included f.item]
  | none => missing "Anspruch des Erblassers auf Leistung des vermachten Gegenstands" [performanceSource]

def ObjectReview.valueClaimGuard (f : ObjectReview) : Guard :=
  match f.loss, f.valueClaim with
  | some loss, some claim => .all [f.scope [compensationSource], claim.included loss f.item]
  | _, _ => missing "Spezifischer Verlust und dazugehörender Wertersatzanspruch des Erblassers" [compensationSource]

def ObjectReview.rules (f : ObjectReview) : List (Branch String) :=
  let subject := f.item.s.subject
  let opening := some f.item.s.key.fall
  [issueReport "2169-alienation-duty-excludes-estate-membership-in-paragraph-one" subject
     "Für § 2169 Abs. 1 gilt der Gegenstand im geprüften Ausschnitt wegen der belegten Veräußerungspflicht als nicht zur Erbschaft gehörend."
     [alienationSource] (.all [f.scope [alienationSource], f.obligedToAlienate]) opening,
   issueReport "2169-object-legacy-ineffective-in-specified-non-estate-extent" subject
     "Die Zuwendung dieses bestimmten Gegenstands ist im bezeichneten nicht zur Erbschaft gehörenden Ausschnitt unwirksam."
     [foreignSource, willSource] f.invalidAsSpecificObject opening,
   issueReport "2169-non-estate-object-contained-by-intent" subject
     s!"Die konkrete Zuwendung an {f.beneficiary} ist nach § 2169 Abs. 1 aufgrund des belegten Willens auch für den Nichtnachlassfall wirksam."
     [willSource, foreignSource] f.validUnderForeignObjectRule opening,
   issueReport "2169-testator-performance-claim-included" subject
     s!"Der konkret festgestellte Leistungsanspruch ({f.performance.map (·.claim) |>.getD "offen"}) ist im geprüften Ausschnitt vermacht."
     [performanceSource] f.performanceClaimGuard opening,
   issueReport "2169-value-claim-for-matched-loss-included" subject
     s!"Der auf das belegte Ereignis bezogene Wertersatzanspruch ({f.valueClaim.map (·.claim) |>.getD "offen"}) ist im geprüften Ausschnitt vermacht."
     [compensationSource] f.valueClaimGuard opening] ++
   (match f.possession with
    | some p => [issueReport "2169-possession-included-in-doubt" subject
        s!"Die konkrete Besitzposition {p.possession} gilt im untersuchten Ausschnitt als vermacht."
        [possessionSource, advantageSource] (.all [f.scope [possessionSource], p.included f.item f.beneficiary]) opening,
        issueReport "2169-no-possessory-presumption-without-legal-advantage" subject
          "Der fehlende rechtliche Vorteil für die bedachte Person schließt die gesetzliche Besitzfiktion aus."
          [advantageSource] (.all [f.scope [advantageSource], p.excludedForNoAdvantage f.item f.beneficiary]) opening]
    | none => [issueReport "2169-possession-included-in-doubt" subject
        "Die Voraussetzungen der Einbeziehung der konkreten Besitzposition sind zu prüfen."
        [possessionSource, advantageSource] (missing "Besitzposition des Erblassers und Vorteil des Bedachten" [possessionSource])])

structure ProcurementKey where
  clause : ScopeKey
  procedure : String
  obliged : String
  beneficiary : String
  deriving BEq, Repr

structure AbilityReview where
  key : ProcurementKey
  asOf : Tick
  ableApartFromExpense : Evidence := .unknown
  possibleOnlyAtDisproportionateExpense : Evidence := .unknown
  deriving Repr

structure ValueReview where
  key : ProcurementKey
  valuedAt : Tick
  amount : Money
  particularValueAndValuationPointLegallyEstablished : Evidence := .unknown
  deriving Repr

structure ValuePayment where
  key : ProcurementKey
  payment : String
  payer : String
  recipient : String
  paid : Observed := {}
  amount : Money
  attributableAndReceivedForThisObligation : Evidence := .unknown
  deriving Repr

structure Procurement where
  object : ObjectReview
  procedure : String
  burden : TestamentaryLegacyAllocation.Burden.Facts
  beneficiaryRole : RoleAt
  otherObstaclesRuleOutProcurement : Evidence := .unknown
  ability : Option AbilityReview := none
  value : Option ValueReview := none
  payment : Option ValuePayment := none
  abilityAtPayment : Option AbilityReview := none
  deriving Repr

def Procurement.key (p : Procurement) : ProcurementKey :=
  ⟨p.object.item.s.key, p.procedure, p.burden.holder, p.object.beneficiary⟩

def Procurement.initialDuty (p : Procurement) : Guard :=
  let refs := [procurementSource, willSource, burdenSource]
  .all [p.object.validUnderForeignObjectRule,
    .check "Das Verschaffungsverhältnis und seine Parteien sind konkret bezeichnet"
      (!p.procedure.isEmpty && !p.burden.holder.isEmpty),
    same (p.burden.legacy.scope.key == p.key.clause)
      "Beschwerter gehört zu derselben zu beschaffenden Zuwendung und in denselben Ausschnitt" refs,
    p.burden.burdened,
    p.beneficiaryRole.isRole p.object.item.s p.key.beneficiary p.object.item.s.asOf .legatee refs,
    .deny (premise "Eine andere rechtliche Voraussetzung sperrt im betrachteten Ausschnitt die Verschaffungsfolge"
      p.otherObstaclesRuleOutProcurement refs)]

private def Procurement.abilityStatus (p : Procurement) (atTime : Tick) (expense : Bool)
    (refs : List String) : Guard :=
  let candidates := (p.ability.toList ++ p.abilityAtPayment.toList).filter (fun a => a.key == p.key && a.asOf == atTime)
  match candidates with
  | [] => missing s!"Verschaffungsprüfung für den konkret Beschwerten zum maßgeblichen Zeitpunkt {atTime}" refs
  | [assessment] =>
    if assessment.ableApartFromExpense == .no && assessment.possibleOnlyAtDisproportionateExpense == .yes then
      disputed "Beschaffbarkeit ist in derselben Akte zugleich verneint und als mit unverhältnismäßigem Aufwand möglich angegeben" refs
    else .all [premise "Der Beschwerte ist rechtlich und tatsächlich zur Verschaffung imstande"
        assessment.ableApartFromExpense refs,
      if expense then premise "Verschaffung ist nur mit unverhältnismäßigen Aufwendungen möglich"
        assessment.possibleOnlyAtDisproportionateExpense refs else .top]
  | _ => disputed "Mehrere Verschaffungsprüfungen betreffen dasselbe Rechtsverhältnis zum identischen Zeitpunkt" refs

def Procurement.mustPayValue (p : Procurement) : Guard := .all [p.initialDuty,
  .deny (p.abilityStatus p.object.item.s.asOf false [unavailableSource])]

def Procurement.mayPayValueInDischarge (p : Procurement) : Guard := .all [p.initialDuty,
  p.abilityStatus p.object.item.s.asOf true [excessiveSource]]

private def Procurement.valuedThrough (p : Procurement) (atTime : Tick) (refs : List String) : Guard :=
  match p.value with
  | none => missing "Konkreter rechtlich maßgeblicher Wert des Gegenstands" refs
  | some v =>
    if v.key != p.key then missing "Wertakte betrifft denselben Gegenstand und genau dieses Verschaffungsverhältnis" refs
    else if atTime < v.valuedAt then missing "Wert für den betreffenden Zeitpunkt der Wertentrichtung ist festgestellt" refs
    else .all [.check "Werteinheit ist bezeichnet" !v.amount.currencyUnit.isEmpty,
        premise "Wert, Berechnungsgrundlage und maßgeblicher Stichtag der Wertentrichtung sind rechtlich festgestellt"
          v.particularValueAndValuationPointLegallyEstablished refs]

def Procurement.valued (p : Procurement) (refs : List String) : Guard :=
  p.valuedThrough p.object.item.s.asOf refs

private def Procurement.coveredValueAt (p : Procurement) (payment : ValuePayment) (atTime : Tick)
    (refs : List String) : Guard :=
  let value := p.valuedThrough atTime refs
  match p.value with
  | some v =>
    if value.established then .all [value,
      .check "Die bezeichnete Wertentrichtung deckt den ermittelten Wert in derselben Einheit"
        (payment.amount.currencyUnit == v.amount.currencyUnit && v.amount.units ≤ payment.amount.units)]
    else value
  | none => value

def Procurement.dischargedByValue (p : Procurement) : Guard :=
  let refs := [excessiveSource]
  .all [p.initialDuty,
    match p.payment with
    | some paid =>
      if paid.key != p.key || paid.payer != p.key.obliged || paid.recipient != p.key.beneficiary || paid.payment.isEmpty then
        missing "Wertentrichtung ist derselben Pflicht und denselben beteiligten Personen zugeordnet" refs
      else if paid.paid.occurred != .yes then
        premise "Die entsprechende Wertentrichtung ist erfolgt" paid.paid.occurred refs
      else match paid.paid.time with
        | some atTime => .all [
          observedThrough paid.paid "Die entsprechende Wertentrichtung ist erfolgt" p.object.item.s.asOf refs,
          .check "Zeitpunkt der Wertentrichtung liegt beim oder nach dem Erbfall" (p.key.clause.fall ≤ atTime),
          p.abilityStatus atTime true refs, p.coveredValueAt paid atTime refs,
          premise "Der Bedachte hat diese Zahlung als Leistung des Beschwerten für dieses Rechtsverhältnis erhalten"
            paid.attributableAndReceivedForThisObligation refs]
        | none => missing "Zeitpunkt der tatsächlichen Wertentrichtung" refs
    | none => missing "Belegte Wertentrichtung durch den konkret Beschwerten an den konkret Bedachten" refs]

def Procurement.rules (p : Procurement) : List (Branch String) :=
  let subject := p.object.item.s.subject
  let finalValue := Guard.all [p.mustPayValue, p.valued [unavailableSource]]
  let figure := if finalValue.established then p.value.map (fun v => s!"{v.amount.units} {v.amount.currencyUnit}") |>.getD "offen" else "offen"
  [issueReport "2170-duty-to-procure-bequeathed-object" subject
      s!"{p.key.obliged} trifft hinsichtlich der belegten Zuwendung gegenüber {p.key.beneficiary} die Verschaffungsregel des § 2170 Abs. 1."
      [procurementSource, willSource, burdenSource] p.initialDuty (some p.key.clause.fall),
   issueReport "2170-duty-to-pay-value-for-subjective-unavailability" subject
      "Bei noch bestehender Verpflichtung führt die fehlende Verschaffungsmöglichkeit gerade des Beschwerten zur Pflicht, den Wert zu entrichten."
      [unavailableSource] p.mustPayValue (some p.object.item.s.asOf),
   issueReport "2170-amount-of-required-value-payment" subject
      s!"Der rechtlich bestimmte Wertbetrag für die bei fehlender Verschaffungsmöglichkeit zu erfüllende Pflicht ist {figure}."
      [unavailableSource] finalValue (some p.object.item.s.asOf),
   issueReport "2170-option-to-discharge-by-value-on-disproportionate-expense" subject
      "Bei noch bestehender Pflicht kann sich der Beschwerte durch Wertentrichtung befreien, wenn Verschaffung nur mit unverhältnismäßigen Aufwendungen möglich ist."
      [excessiveSource] p.mayPayValueInDischarge (some p.object.item.s.asOf),
   issueReport "2170-actual-discharge-by-matched-value-payment" subject
      "Der Beschwerte hat sich infolge der bestätigten Wertentrichtung im bezeichneten Verschaffungsverhältnis befreit."
      [excessiveSource] p.dischargedByValue (p.payment.bind (·.paid.time))]

namespace Examples

open TestamentaryDesignations (Evaluation Gift Will)
open TestamentaryLegacyAllocation.Burden (DirectionCheck)

private def testator := "Maren"
private def beneficiary := "Aydın"
private def heir := "Vera"
private def thing := "Geige A93"

private def review (id : String) (estate : Evidence := .no) (willCovers : Evidence := .yes)
    (duty : Evidence := .no) : ObjectReview :=
  let e : Evaluation := ⟨id, "", 60, .yes⟩
  let w : Will := ⟨e, "Testament M", testator, Observed.at 5⟩
  let gift : Gift := ⟨w, "Klausel V1", "Nachlass Maren", 30, .yes, .yes, .unknown, .unknown⟩
  let i : Item := ⟨⟨⟨gift, thing, "Einzelstück", .yes⟩, .yes⟩, .movableThing, .yes, estate⟩
  ⟨i, beneficiary, .yes, some ⟨i.s.key, testator, 30, duty⟩, some ⟨i.s.key, beneficiary, 60, willCovers⟩, none, none, none, none⟩

private def reading (f : ObjectReview) (t : String) (k : SubstituteKind) : SubstituteReading :=
  ⟨f.item.s.key, f.item.s.asOf, t, k, .statutoryDoubt, .yes⟩

private def possessionProof (f : ObjectReview) (adv : Evidence := .yes) : MerePossession :=
  let id := "Mittelbarer Besitz M9"
  ⟨f.item.s.key, id, testator, 30, beneficiary, .yes, adv, reading f id .possession⟩

private def possession (f : ObjectReview) (adv : Evidence := .yes) : ObjectReview :=
  {f with possession := some (possessionProof f adv)}

private def claim (f : ObjectReview) : ObjectReview :=
  let id := "Verschaffungsanspruch K8"
  {f with performance := some ⟨f.item.s.key, id, testator, "Karim", 30, .yes, reading f id .performanceClaim⟩}

private def valuedLoss (f : ObjectReview) (atTime : Tick) (relatedEvent : String := "Entziehung D4") : ObjectReview :=
  let id := "Wertersatz W9"
  {f with
    loss := some ⟨f.item.s.key, "Entziehung D4", .withdrawn, Observed.at atTime, .yes⟩,
    valueClaim := some ⟨f.item.s.key, id, testator, "Karim", relatedEvent, 30, .yes, reading f id .valueClaim⟩}

private def procure (f : ObjectReview) (able disproportionate : Evidence := .yes) : Procurement :=
  let i := f.item
  let key : ProcurementKey := ⟨i.s.key, "Verschaffung V1", heir, beneficiary⟩
  let direction : DirectionCheck := ⟨i.s.key, "Vollständige Prüfung der Zuweisung ergibt den Erben als Beschwerten", .yes⟩
  let burden : TestamentaryLegacyAllocation.Burden.Facts := ⟨i.legacy, heir, ⟨i.s.key, heir, .heir, 60, .yes⟩,
    .noOtherInstruction direction⟩
  {object := f, procedure := key.procedure, burden,
    beneficiaryRole := ⟨i.s.key, beneficiary, .legatee, 60, .yes⟩,
    otherObstaclesRuleOutProcurement := .no,
    ability := some ⟨key, 60, able, disproportionate⟩, value := some ⟨key, 42, ⟨85000, "Cent"⟩, .yes⟩}

private def withPayment (p : Procurement) (payer : String := heir) : Procurement :=
  {p with
    payment := some ⟨p.key, "Wertzahlung Z1", payer, beneficiary, Observed.at 51, ⟨85000, "Cent"⟩, .yes⟩,
    abilityAtPayment := some ⟨p.key, 51, .yes, .yes⟩}

private def earlierOrdinaryCost (p : Procurement) : Procurement :=
  {p with abilityAtPayment := some ⟨p.key, 51, .yes, .no⟩}

private def stillOpen (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (stillOpen g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem non_estate_disposition_distinguishes_will_and_known_duty_to_alienate :
    (review "1" .no .no).invalidAsSpecificObject.established = true ∧
    (review "2").validUnderForeignObjectRule.established = true ∧
    (review "3" .yes .yes .yes).validUnderForeignObjectRule.established = true ∧
    (review "4" .yes .yes .no).foreignForSection2169.established false = true ∧
    stillOpen (review "5" .yes .yes .unknown).validUnderForeignObjectRule ∧
    stillOpen (review "6" .no .unknown).invalidAsSpecificObject := by decide

theorem mere_possession_is_a_separate_position_and_needs_legal_advantage :
    let x := possession (review "7" .no .no)
    let noBenefit := possession (review "8" .no .no) .no
    let unknown := possession (review "9" .no .no) .unknown
    x.invalidAsSpecificObject.established = true ∧
    ((possessionProof x).included x.item x.beneficiary).established = true ∧
    ((possessionProof noBenefit .no).included noBenefit.item noBenefit.beneficiary).established false = true ∧
    ((possessionProof noBenefit .no).excludedForNoAdvantage noBenefit.item noBenefit.beneficiary).established = true ∧
    stillOpen ((possessionProof unknown .unknown).included unknown.item unknown.beneficiary) := by decide

theorem performance_and_value_claims_follow_their_own_title_and_event :
    let direct := claim (review "10")
    let replacement := valuedLoss (review "11") 20
    let early := valuedLoss (review "12") 4
    let foreign := valuedLoss (review "13") 20 "Anderes Ereignis"
    direct.performanceClaimGuard.established = true ∧ replacement.valueClaimGuard.established = true ∧
    early.valueClaimGuard.established false = true ∧ stillOpen foreign.valueClaimGuard := by decide

theorem personal_unavailability_and_disproportionate_cost_are_different :
    let unavailable := procure (review "14") .no .no
    let excessive := procure (review "15") .yes .yes
    let conflicting := procure (review "16") .no .yes
    let ordinary := procure (review "17") .yes .no
    unavailable.initialDuty.established = true ∧ unavailable.mustPayValue.established = true ∧
    unavailable.mayPayValueInDischarge.established false = true ∧
    excessive.mustPayValue.established false = true ∧ excessive.mayPayValueInDischarge.established = true ∧
    ordinary.mayPayValueInDischarge.established false = true ∧ stillOpen conflicting.mustPayValue ∧
    (procure (review "18" .no .no)).initialDuty.established false = true := by decide

theorem actual_value_payment_must_match_parties_and_basis :
    let excessive := procure (review "19") .yes .yes
    let rightPayment := withPayment excessive
    let alien := withPayment excessive "Luis"
    excessive.mayPayValueInDischarge.established = true ∧ stillOpen excessive.dischargedByValue ∧
    rightPayment.dischargedByValue.established = true ∧ stillOpen alien.dischargedByValue := by decide

theorem later_expenses_do_not_authorize_an_earlier_value_payment :
    let ordinaryWhenPaid := earlierOrdinaryCost (withPayment (procure (review "20") .yes .yes))
    let excessiveWhenPaid := withPayment (procure (review "21") .yes .no)
    let earlierUnchecked := { ordinaryWhenPaid with abilityAtPayment := none }
    let laterValuation := { excessiveWhenPaid with
      value := excessiveWhenPaid.value.map fun (v : ValueReview) => { v with valuedAt := 54 } }
    ordinaryWhenPaid.mayPayValueInDischarge.established = true ∧
    ordinaryWhenPaid.dischargedByValue.established false = true ∧
    excessiveWhenPaid.mayPayValueInDischarge.established false = true ∧
    excessiveWhenPaid.dischargedByValue.established = true ∧
    stillOpen earlierUnchecked.dischargedByValue ∧ stillOpen laterValuation.dischargedByValue := by decide

private def demo (o : ObjectReview) (description : String) : PackageCase :=
  ⟨o.item.s.key.caseId, description, o.rules, some o.item.s.asOf, [], []⟩

private def performanceDemo (p : Procurement) (description : String) : PackageCase :=
  ⟨p.object.item.s.key.caseId, description, p.object.rules ++ p.rules, some p.object.item.s.asOf, [], []⟩

def cases : List PackageCase := [
  demo (review "V2169-fremde-sache-ausgeschlossen" .no .no)
    "Die Geige gehört nicht zum Nachlass. Der ermittelte Wille erfasst diesen Fall nicht.",
  performanceDemo (procure (review "V2169-ausdruecklich-fremde-geige") .yes .no)
    "Die Geige soll der bedachten Person auch im Fall der Fremdheit verschafft werden. Der Beschwerte kann sie mit verhältnismäßigem Aufwand verschaffen.",
  demo (review "V2169-erblasser-zur-veraeusserung-verpflichtet" .yes .no .yes)
    "Die Geige gehört tatsächlich zum Nachlass. Der Erblasser war zum Erbfall rechtlich zu ihrer Veräußerung verpflichtet.",
  demo (review "V2169-wille-bei-fremdheit-offen" .no .unknown)
    "Die Fremdheit ist festgestellt. Der Wille für diesen Fall ist noch nicht ermittelt.",
  demo (possession (review "V2169-nur-vorteilhafter-besitz" .no .no))
    "Die Sache selbst fällt aus der Zuwendung. Der allein vorhandene Besitz gewährt dem Bedachten einen festgestellten rechtlichen Vorteil.",
  demo (possession (review "V2169-besitz-ohne-vorteil") .no)
    "Der bloße Besitz ist belegt. Ein rechtlicher Vorteil für den Bedachten ist ausdrücklich ausgeschlossen.",
  demo (possession (review "V2169-rechtlicher-vorteil-offen") .unknown)
    "Die rechtliche Vorteilhaftigkeit der belegten Besitzposition bleibt offen.",
  demo (claim (review "V2169-anspruch-auf-konkrete-geige"))
    "Ein beim Erbfall bestehender Anspruch des Erblassers auf Leistung gerade der vermachten Geige liegt vor.",
  demo (valuedLoss (review "V2169-wertersatz-nach-der-anordnung") 20)
    "Die Geige ist nach der Anordnung und vor dem Erbfall entzogen worden. Der belegte Wertersatzanspruch betrifft genau dieses Ereignis.",
  demo (valuedLoss (review "V2169-wertersatzverlust-vor-anordnung") 4)
    "Die Entziehung lag schon vor der Anordnung.",
  demo (valuedLoss (review "V2169-wertersatzanspruch-fremdes-ereignis") 20 "Anderes Ereignis")
    "Der angegebene Anspruch gehört zu einem anderen Ereignis. Eine Zuordnung zum Verlust des vermachten Gegenstands ist offen.",
  performanceDemo (procure (review "V2170-beschwerter-ausserstande") .no .no)
    "Der konkret Beschwerte kann den wirksam für den Fremdheitsfall vermachten Gegenstand persönlich nicht verschaffen. Der zu entrichtende Wert ist bestimmt.",
  performanceDemo ({ procure (review "V2170-beschwerter-ausserstande-wert-offen") .no .no with value := none })
    "Der konkrete Wert der durch den Beschwerten nicht beschaffbaren Sache ist noch nicht festgestellt.",
  performanceDemo (procure (review "V2170-unverhaeltnismaessige-kosten") .yes .yes)
    "Verschaffung ist möglich und nur mit unverhältnismäßigen Aufwendungen. Ein Zahlungsvorgang ist noch nicht belegt.",
  performanceDemo (withPayment (procure (review "V2170-befreiende-wertzahlung") .yes .yes))
    "Der Beschwerte hat bei unverhältnismäßigen Aufwendungen den rechtlich bestimmten Wert für genau dieses Verhältnis entrichtet.",
  performanceDemo (withPayment (procure (review "V2170-wertzahlung-durch-fremde-person") .yes .yes) "Luis")
    "Eine andere Person ist mit einer Zahlung angegeben. Die befreiende Leistung des Beschwerten ist damit weiterhin offen.",
  performanceDemo (earlierOrdinaryCost (withPayment (procure (review "V2170-kosten-erst-nach-zahlung-unverhaeltnismaessig") .yes .yes)))
    "Beim späteren Bewertungszeitpunkt ist die Verschaffung nur noch unverhältnismäßig teuer. An der früheren Zahlung bestand diese Voraussetzung nachweislich noch nicht.",
  performanceDemo (withPayment (procure (review "V2170-kosten-bei-zahlung-unverhaeltnismaessig") .yes .no))
    "Zur Zeit der Wertzahlung war die Verschaffung nur mit unverhältnismäßigem Aufwand möglich. Später wäre sie zu gewöhnlichen Kosten möglich."
]

end Examples

def package : Package := ⟨"testamentary-legacy-procurement", "Fremde Gegenstände und Verschaffungsvermächtnis (§§ 2169–2170 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyProcurement
