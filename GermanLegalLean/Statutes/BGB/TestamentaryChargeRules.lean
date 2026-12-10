import GermanLegalLean.Statutes.BGB.TestamentaryChargeExecution

namespace GermanLegalLean.BGB.TestamentaryChargeRules

open InheritanceAcceptance (Observed)
open TestamentaryChargeExecution (Charge Duty)
open TestamentaryLegacyAllocation
open TestamentaryDesignations
open Std.Internal (Rat mkRat)

abbrev delegationSource := "bgb.2192.1.corresponding-2065-for-personal-testamentary-decisions"
abbrev bearerSource := "bgb.2192.1.corresponding-2147-for-the-charge-bearer"
abbrev distributionSource := "bgb.2192.1.corresponding-2148-for-multiple-charge-bearers"
abbrev alternativeSource := "bgb.2192.1.corresponding-2154-for-alternative-charge-performance"
abbrev genusSource := "bgb.2192.1.corresponding-2155-for-generic-charge-performance"
abbrev purposeSource := "bgb.2192.1.corresponding-2156-for-purpose-bound-charge-performance"
abbrev retainedSource := "bgb.2192.1.corresponding-2161-after-the-original-bearer-fails-to-acquire"
abbrev possibilitySource := "bgb.2192.1.corresponding-2171-for-impossibility-and-prohibition"
abbrev defaultDueSource := "bgb.2192.1.corresponding-2181-for-performance-at-the-bearers-discretion"

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def contested (label : String) (refs : List String) : Guard := fact label .disputed refs

private def emit (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,outcome,g,if g.established then time else none⟩

def prohibitedEntrustment (c : Charge) (delegated : Entrustment.Facts) (decision : Entrustment.Decision) :
    Guard :=
  let refs := [delegationSource]
  let g := c.scope.gift
  .all [c.identified refs,
    .check "Drittbestimmung betrifft dasselbe Testament, dieselbe Auflage und denselben Fallstand"
      (delegated.will.id == g.will.id && delegated.will.testator == g.will.testator &&
        delegated.will.executed.time == g.will.executed.time && delegated.will.review.caseId == g.will.review.caseId &&
        delegated.will.review.asOf == c.scope.asOf && delegated.clause == g.clause && delegated.benefitKind == .charge),
    delegated.prohibited decision delegationSource]

def delegationFindings (c : Charge) (f : Entrustment.Facts) : List (Branch String) :=
  [emit "2192-2065-third-party-cannot-decide-if-charge-operates" c.scope.subject
      "Die Entscheidung über die Geltung der Auflage kann dem Dritten hier nicht überlassen werden."
      [delegationSource] (prohibitedEntrustment c f .operation),
   emit "2192-2065-third-party-cannot-determine-beneficiary-freely" c.scope.subject
      "Die überlassene Bestimmung der begünstigten Person überschreitet die geprüfte gesetzliche Befugnis."
      [delegationSource] (prohibitedEntrustment c f .recipient),
   emit "2192-2065-third-party-cannot-determine-performance-freely" c.scope.subject
      "Die überlassene Bestimmung der Leistung überschreitet die geprüfte gesetzliche Befugnis."
      [delegationSource] (prohibitedEntrustment c f .benefitObject)]

structure Bearer where
  charge : Charge
  person : String
  status : Burden.RoleAt
  direction : Burden.Direction := .unclear
  deriving Repr

def Bearer.hasRole (b : Bearer) (role : Burden.Role) (refs : List String) : Guard :=
  b.status.isRole b.charge.scope b.person b.charge.scope.asOf role refs

private def Bearer.instruction (b : Bearer) (d : Burden.DirectionCheck) : Guard :=
  let refs := [bearerSource]
  .all [.check "Auslegungsbefund betrifft dieselbe Auflage und benennt ihren Inhalt"
      (d.key == b.charge.scope.key && !d.instruction.isEmpty),
    fact "Die Zuordnung des Beschwerten wurde aus der konkreten Anordnung rechtlich bestimmt" d.legalInterpretation refs]

def Bearer.isBurdened (b : Bearer) : Guard :=
  let refs := [bearerSource]
  .all [b.charge.identified refs,.check "Als Beschwerter geprüfte Person ist bezeichnet" !b.person.isEmpty,
    match b.direction with
    | .appoints d named => .all [b.instruction d,
        .any [b.hasRole .heir refs,b.hasRole .legatee refs],
        .check "Der Erblasser hat diese Person für die Auflage als Beschwerten bestimmt" (b.person == named)]
    | .noOtherInstruction d => .all [b.instruction d,b.hasRole .heir refs]
    | .otherwise d => if (b.instruction d).established then .bottom
        else gap "Abweichende Zuordnung ist rechtlich geklärt" refs
    | .unclear => gap "Zuordnung durch den Erblasser oder gesetzliche Beschwer des Erben ist festgestellt" refs
    | .disputed => contested "Erblasserwille zur Person des Beschwerten ist streitig" refs]

def Bearer.finding (b : Bearer) : Branch String :=
  emit "2192-2147-identified-heir-or-legatee-is-burdened" b.person
    "Die Person ist für die bezeichnete Auflage nach der testamentarischen Zuordnung oder der gesetzlichen Erbenregel beschwert."
    [bearerSource] b.isBurdened

structure AllocationEntry where
  bearer : Bearer
  weight : Allocation.Base
  valuationOrShareVerified : Evidence := .unknown
  deriving Repr

def AllocationEntry.amount (e : AllocationEntry) (k : Allocation.Kind) (basis : String) : Option Rat :=
  match k,e.weight with
  | .amongHeirs,.heirShare q => if 0 < q && q ≤ 1 then some q else none
  | .amongLegatees,.benefitsValue amount index =>
    if 0 < amount && !basis.isEmpty && index == basis then some (mkRat (Int.ofNat amount) 1) else none
  | _,_ => none

structure Distribution where
  charge : Charge
  kind : Allocation.Kind
  entries : List AllocationEntry
  complete : Evidence := .unknown
  sameValuationBasis : String := ""
  contraryIntention : Evidence := .unknown
  deriving Repr

def Distribution.weights (d : Distribution) : List (String × Rat) :=
  d.entries.filterMap fun e => (e.amount d.kind d.sameValuationBasis).map (fun q => (e.bearer.person,q))

def Distribution.applies (d : Distribution) : Guard :=
  let refs := [distributionSource]
  let people := d.entries.map (·.bearer.person)
  .all [d.charge.identified refs,d.charge.scope.gift.inDoubt refs,
    .deny (fact "Der Erblasser hat die Last zwischen den Beschwerten abweichend verteilt" d.contraryIntention refs),
    fact "Alle im geprüften Umfang mit derselben Auflage Beschwerten sind erfasst" d.complete refs,
    .check "Mehrere unterschiedliche Personen sind im Teilungsbefund bezeichnet"
      (2 ≤ people.length && people.eraseDups.length == people.length),
    .all (d.entries.map fun e => .all [
      .check "Die ausgewiesene Beschwer betrifft dieselbe Auflage im selben Fallstand"
        (e.bearer.charge.scope.key == d.charge.scope.key && e.bearer.charge.scope.asOf == d.charge.scope.asOf),
      e.bearer.isBurdened,e.bearer.hasRole d.kind.role refs,
      fact "Erbquote oder Vermächtniswert wurde für dieselbe Verteilung festgestellt" e.valuationOrShareVerified refs,
      match e.weight with
      | .unclear => gap "Maßgebliche Gewichtsgrundlage des Beschwerten" refs
      | .disputed => contested "Die Gewichtsgrundlage des Beschwerten ist streitig" refs
      | _ => .check "Erbquote oder Vermächtniswert ist positiv und der geprüften Bemessungsgrundlage zugeordnet"
          (e.amount d.kind d.sameValuationBasis).isSome]),
    if d.kind == .amongHeirs then .check "Die Summe der belegten Erbteile übersteigt den Nachlass nicht"
      (d.weights.foldl (fun sum e => sum + e.2) 0 ≤ 1) else .top]

def Distribution.shares (d : Distribution) : Option (List (String × Rat)) :=
  if d.applies.established then
    let weights := d.weights
    let total := weights.foldl (fun sum (_,q) => sum + q) 0
    some (weights.map fun (who,q) => (who,q / total))
  else none

def Distribution.finding (d : Distribution) : Branch String :=
  let allocation := (d.shares.getD []).map fun (who,q) => s!"{who} {q}"
  let basis := if d.kind == .amongHeirs then "Erbteilen" else "Werten der Vermächtnisse"
  emit "2192-2148-default-charge-shares-follow-verified-weights" d.charge.scope.subject
    (s!"Die Beschwer wird im Verhältnis der {basis} aufgeteilt. " ++ String.intercalate ", " allocation)
    [distributionSource] d.applies

inductive ReturnedChoice where
  | inability (occurred : Observed) (couldNotDetermine noEarlierEffectiveChoice : Evidence)
  | probateTerm (firstExcluded : Tick) (orderAndApplicantQualified noEarlierEffectiveChoice : Evidence)
  | none | unknown | disputed
  deriving Repr

def ReturnedChoice.applies (p : ReturnedChoice) (d : Duty) (chosenAt : Tick) (refs : List String) : Guard :=
  match p with
  | .inability seen unable noChoice =>
    .all [seen.byTime "Unvermögen des Dritten zur Bestimmung dieser Leistung ist eingetreten" chosenAt refs,
      fact "Der konkret ausgewählte Dritte kann das ihm übertragene Recht nicht ausüben" unable refs,
      fact "Eine vorherige wirksame Bestimmung unterblieb" noChoice refs,
      match seen.time with
      | some atTime => .check "Unvermögen ist für den Fall ab Erbfall belegt" (d.scope.key.fall ≤ atTime)
      | Option.none => gap "Zeitpunkt des maßgeblichen Unvermögens" refs]
  | .probateTerm limit qualified noChoice => .all [
      .check "Die gerichtliche Frist ist beim geprüften Wechsel nach dem Erbfall abgelaufen"
        (d.scope.key.fall < limit && limit ≤ chosenAt),
      fact "Zuständiges Nachlassgericht setzte diese wirksame Frist auf Antrag eines hierzu Beteiligten" qualified refs,
      fact "Vor Fristablauf gab es keine wirksame Erklärung zur Wahl" noChoice refs]
  | .none => .bottom
  | .unknown => gap "Möglicher Übergang des Bestimmungsrechts auf den Beschwerten" refs
  | .disputed => contested "Der Übergang wegen Unvermögens oder Fristablaufs ist streitig" refs

inductive Selector where
  | bearer (authorized : Evidence)
  | third (person : String) (authorized : Evidence) (hasReturned : ReturnedChoice := .unknown)
  | beneficiary (person : String) (authorized : Evidence)
  | unknown | disputed
  deriving Repr

structure Determination where
  key : ScopeKey
  directive : String
  declaredAt : Tick
  actor : String
  object : String
  notifiedTo : String
  received : Observed := {}
  legallyNotifiedThisDetermination : Evidence := .unknown
  deriving Repr

def Determination.basis (n : Determination) (d : Duty) (directive : String) (refs : List String) : Guard :=
  .all [d.guard refs,.check "Ausgewählter Gegenstand und Befugnis betreffen dieselbe nach Erbfall geprüfte Auflage"
    (n.key == d.scope.key && n.directive == directive && !n.directive.isEmpty && !n.actor.isEmpty &&
      !n.object.isEmpty && d.scope.key.fall ≤ n.declaredAt && n.declaredAt ≤ d.scope.asOf)]

def Determination.byAuthorized (n : Determination) (d : Duty) (s : Selector)
    (beneficiaryAllowed : Bool) (refs : List String) : Guard :=
  match s with
  | .bearer authorized => .all [.check "Der bestimmte Beschwerte übt die Wahl aus" (n.actor == d.bearer),
      fact "Die Auflagenanordnung berechtigt genau diesen Beschwerten zur Wahl" authorized refs]
  | .third person authorized returned => .all [
      .check "Der bezeichnete Dritte ist vom Beschwerten und Erblasser verschieden"
        (!person.isEmpty && person != d.bearer && person != d.scope.key.testator),
      fact "Die Auflagenanordnung überlässt diesem Dritten die Bestimmung der Leistung" authorized refs,
      if n.actor == person then .all [
        .check "Der Dritte erklärt seine Wahl dem Beschwerten" (n.notifiedTo == d.bearer),
        n.received.byTime "Die Bestimmung ist dem Beschwerten zugegangen" d.scope.asOf refs,
        fact "Die mitgeteilte Erklärung betrifft genau diese rechtlich geprüfte Wahl" n.legallyNotifiedThisDetermination refs,
        match n.received.time with
        | some t => .all [.check "Die Bestimmung ging frühestens nach ihrer Erklärung zu" (n.declaredAt ≤ t),
            .deny (returned.applies d t refs)]
        | none => gap "Zugang der Bestimmung und etwaiger Übergang der Befugnis sind zeitlich geordnet" refs]
      else .all [.check "Der Beschwerte übt das auf ihn übergegangene Bestimmungsrecht aus" (n.actor == d.bearer),
        returned.applies d n.declaredAt refs]]
  | .beneficiary person authorized => .all [
      .check "Die bezeichnete begünstigte Person übt ein hierfür vorgesehenes Bestimmungsrecht aus"
        (beneficiaryAllowed && n.actor == person && person != d.bearer),
      fact "Genau dieser Person wurde die Bestimmung für die Auflage übertragen" authorized refs]
  | .unknown => gap "Rechtliche Zuordnung der Bestimmung der Leistung" refs
  | .disputed => contested "Die Befugnis zur Bestimmung der Leistung ist streitig" refs

structure Alternatives where
  duty : Duty
  directive : String
  objects : List String
  alternativesDeterminedByTestator : Evidence := .unknown
  selector : Selector := .unknown
  deriving Repr

def Alternatives.choiceApplies (a : Alternatives) : Guard := .all [a.duty.guard [alternativeSource],
  .check "Die Wahl betrifft einen von mehreren bezeichneten Gegenständen"
    (!a.directive.isEmpty && 2 ≤ a.objects.length && a.objects.all (!·.isEmpty) &&
      a.objects.eraseDups.length == a.objects.length),
  fact "Der Erblasser hat die Alternativen für die einzige geschuldete Leistung bestimmt"
    a.alternativesDeterminedByTestator [alternativeSource]]

def Alternatives.validChoice (a : Alternatives) (n : Determination) : Guard :=
  let refs := [alternativeSource]
  .all [a.choiceApplies,n.basis a.duty a.directive refs,n.byAuthorized a.duty a.selector false refs,
    .check "Die Auswahl bleibt innerhalb der testamentarisch festgelegten Alternativen" (a.objects.contains n.object)]

def Alternatives.finding (a : Alternatives) (n : Determination) : Branch String :=
  emit "2192-2154-valid-choice-of-one-charge-performance" n.object
    "Der gewählte einzelne Gegenstand ist als Leistung aus der Auflage geschuldet."
    [alternativeSource] (a.validChoice n) (n.received.time.or (some n.declaredAt))

structure Genus where
  duty : Duty
  directive : String
  description : String
  standardLegallyDetermined : Evidence := .unknown
  qualifiesAsGenericCharge : Evidence := .unknown
  selector : Selector := .unknown
  deriving Repr

def Genus.obligation (g : Genus) : Guard :=
  let refs := [genusSource]
  .all [g.duty.guard refs,.check "Die bestimmte Gattung ist in der Auflage bezeichnet"
    (!g.directive.isEmpty && !g.description.isEmpty),
    fact "Die Auflagenleistung ist nur nach ihrer Gattung und dem dafür festgestellten Zweck bezeichnet" g.qualifiesAsGenericCharge refs,
    fact "Die für eine geeignete Gattungssache maßgeblichen Umstände der Auflage sind rechtlich geklärt"
      g.standardLegallyDetermined refs]

def Genus.suitableItem (g : Genus) (item : String) (withinGenus fitsCharge : Evidence) : Guard :=
  let refs := [genusSource]
  .all [g.obligation,.check "Der Gegenstand für die gewöhnliche Leistung ist bezeichnet" !item.isEmpty,
    fact "Der Gegenstand gehört zur testamentarisch bezeichneten Gattung" withinGenus refs,
    fact "Der Gegenstand entspricht den für diese Auflage festgestellten Umständen" fitsCharge refs]

def Genus.suitableFinding (g : Genus) (item : String) (withinGenus fitsCharge : Evidence) : Branch String :=
  emit "2192-2155-item-is-suitable-for-ordinary-generic-performance" (g.duty.scope.subject ++ " · " ++ item)
    "Der bezeichnete Gegenstand erfüllt die geprüften Eignungsvoraussetzungen für die gewöhnliche Gattungsleistung."
    [genusSource] (g.suitableItem item withinGenus fitsCharge)

def Genus.selectionReviewed (g : Genus) (n : Determination) (inClass : Evidence) : Guard :=
  let refs := [genusSource]
  .all [g.obligation,n.basis g.duty g.directive refs,n.byAuthorized g.duty g.selector true refs,
    fact "Der gewählte Gegenstand gehört zur bezeichneten Gattung" inClass refs]

def Genus.ordinaryPerformance (g : Genus) (n : Determination) (inClass manifestMismatch : Evidence) : Guard :=
  .all [g.selectionReviewed n inClass,
    fact "Die besondere Auswahl entspricht den maßgeblichen Umständen offenbar nicht"
      manifestMismatch [genusSource]]

def Genus.finding (g : Genus) (n : Determination) (inClass manifestMismatch : Evidence) : Branch String :=
  emit "2192-2155-manifest-mismatch-restores-suitable-generic-performance" g.duty.scope.subject
    "Wegen der offenbar unpassenden Sonderauswahl ist eine nach den maßgeblichen Umständen geeignete Gattungssache zu leisten."
    [genusSource] (g.ordinaryPerformance n inClass manifestMismatch) (some n.declaredAt)

structure PurposePerformance where
  duty : Duty
  objective : String
  establishedByTestator : Evidence := .unknown
  authorizedBearerOrThird : Evidence := .unknown
  discretionaryDeterminationUnderEquity : Evidence := .unknown
  deriving Repr

def PurposePerformance.byEquity (p : PurposePerformance) : Guard :=
  let refs := [purposeSource]
  .all [p.duty.guard refs,.check "Der bestimmte Zweck der Auflage ist bezeichnet" !p.objective.isEmpty,
    fact "Erblasser hat den Zweck der Auflage selbst bestimmt" p.establishedByTestator refs,
    fact "Beschwerter oder bezeichnete dritte Person erhält die Befugnis, genau diese Leistung zu bestimmen"
      p.authorizedBearerOrThird refs,
    fact "Die Leistungsbestimmung ist für den festgelegten Zweck nach billigem Ermessen auszuüben"
      p.discretionaryDeterminationUnderEquity refs]

def PurposePerformance.finding (p : PurposePerformance) : Branch String :=
  emit "2192-2156-equitable-determination-of-charge-performance" p.duty.scope.subject
    "Die Bestimmung der Leistung ist an den vom Erblasser bestimmten Zweck und an billiges Ermessen gebunden. Die §§ 315 bis 319 sind entsprechend anzuwenden."
    [purposeSource] p.byEquity

structure BearerLoss where
  charge : Charge
  first : String
  succeeding : String
  loss : Observed := {}
  earlierRoleHeirOrLegatee : Evidence := .unknown
  firstFailsToAcquireByThisLoss : Evidence := .unknown
  succeedingBenefitsImmediately : Evidence := .unknown
  contraryIntention : Evidence := .unknown
  deriving Repr

def BearerLoss.retainsCharge (b : BearerLoss) : Guard :=
  let refs := [retainedSource]
  .all [b.charge.identified refs,.check "Zunächst Beschwerter und durch seinen Wegfall unmittelbar Begünstigter sind bezeichnet"
      (!b.first.isEmpty && !b.succeeding.isEmpty && b.first != b.succeeding),
    b.loss.byTime "Das Ereignis zum Wegfall ist für den bezeichneten Beschwerten eingetreten" b.charge.scope.asOf refs,
    fact "Die ursprüngliche Beschwer war an die vorgesehene Erben- oder Vermächtnisnehmerstellung geknüpft"
      b.earlierRoleHeirOrLegatee refs,
    fact "Der zuerst Beschwerte erwirbt diese Stellung wegen des Ereignisses rechtlich nicht"
      b.firstFailsToAcquireByThisLoss refs,
    .deny (fact "Nach der Auslegung soll die Auflage mit dem Wegfall des zunächst Beschwerten entfallen" b.contraryIntention refs)]

def BearerLoss.newBearer (b : BearerLoss) : Guard := .all [b.retainsCharge,
  fact "Der konkret untersuchten Person kommt der Wegfall der zuerst beschwerten Person unmittelbar zugute"
    b.succeedingBenefitsImmediately [retainedSource]]

def BearerLoss.findings (b : BearerLoss) : List (Branch String) :=
  let effect := b.loss.time.map (max b.charge.scope.key.fall)
  [emit "2192-2161-charge-remains-after-vacancy" b.charge.scope.subject
      "Die Auflage bleibt beim belegten Nichterwerb der vorgesehenen Stellung des zunächst Beschwerten wirksam."
      [retainedSource] b.retainsCharge effect,
   emit "2192-2161-immediate-vacancy-beneficiary-becomes-bearer" b.succeeding
      "Die Auflage beschwert die Person, der der Wegfall unmittelbar zugute kommt."
      [retainedSource] b.newBearer effect]

inductive CureClause where
  | none
  | ifPossible (curable andSpecificallyConditional : Evidence)
  | laterConditionOrTerm (qualified : Evidence) (starts removedImpossibility : Observed)
  | unknown | disputed
  deriving Repr

structure PossibilityAtOpening where
  charge : Charge
  checkedAt : Tick
  impossibleForAnyone : Evidence := .unknown
  legalProhibition : Evidence := .unknown
  cure : CureClause := .unknown
  deriving Repr

def PossibilityAtOpening.bound (p : PossibilityAtOpening) : Guard := .all [
  p.charge.identified [possibilitySource],
  .check "Unmöglichkeit und gesetzliches Verbot sind für den tatsächlichen Erbfall beurteilt"
    (p.checkedAt == p.charge.scope.key.fall)]

def PossibilityAtOpening.cureAllowed (p : PossibilityAtOpening) : Guard :=
  let refs := [possibilitySource]
  match p.cure with
  | .none => .bottom
  | .ifPossible curable conditional => .all [
      fact "Die Unmöglichkeit ist behebbar" curable refs,
      fact "Der Erblasser hat die Auflage für den Fall bestimmt, dass die Leistung möglich wird" conditional refs]
  | .laterConditionOrTerm qualified starts cure => .all [
      fact "Die Auflage steht unter einer anderen aufschiebenden Bedingung oder einem Anfangstermin" qualified refs,
      starts.byTime "Zeitpunkt des späteren Eintritts der Bedingung oder des Anfangstermins" p.charge.scope.asOf refs,
      cure.byTime "Unmöglichkeit der geschuldeten Leistung ist behoben" p.charge.scope.asOf refs,
      match cure.time,starts.time with
      | some cured,some start => .check "Unmöglichkeit wurde seit dem Erbfall und vor dem späteren Beginn behoben"
          (p.checkedAt ≤ cured && cured < start)
      | _,_ => gap "Behebung und Beginn sind in zeitlicher Reihenfolge festgestellt" refs]
  | .unknown => gap "Mögliche Ausnahme für die konkrete anfängliche Unmöglichkeit" refs
  | .disputed => contested "Ausnahme für anfängliche Unmöglichkeit ist streitig" refs

def PossibilityAtOpening.validUnderRule (p : PossibilityAtOpening) : Guard := .all [
  p.bound,.deny (fact "Die Auflage verstößt gegen ein zur Zeit des Erbfalls bestehendes gesetzliches Verbot" p.legalProhibition [possibilitySource]),
  .any [.deny (fact "Leistung ist zur Zeit des Erbfalls für jedermann unmöglich" p.impossibleForAnyone [possibilitySource]),
    p.cureAllowed]]

def PossibilityAtOpening.findings (p : PossibilityAtOpening) : List (Branch String) :=
  [emit "2192-2171-effective-under-impossibility-and-prohibition-rule" p.charge.scope.subject
      "Die Auflage erfüllt die geprüften Voraussetzungen für Wirksamkeit nach der Regel über Unmöglichkeit und gesetzliches Verbot."
      [possibilitySource] p.validUnderRule (some p.checkedAt)]

structure DiscretionaryTime where
  duty : Duty
  freeTimingLeftToBearer : Evidence := .unknown
  interpretiveDoubtAfterReview : Evidence := .unknown
  dueBeforeDeath : Evidence := .unknown
  accrualOrBindingDuty : Observed := {}
  bearerAtDeath : String
  death : Observed := {}
  sameBearerAtDeathLegallyVerified : Evidence := .unknown
  deriving Repr

def DiscretionaryTime.dueAtDeath (d : DiscretionaryTime) : Guard :=
  let refs := [defaultDueSource]
  .all [d.duty.guard refs,
    fact "Zeit der Erfüllung genau dieser Auflage steht im freien Belieben des Beschwerten" d.freeTimingLeftToBearer refs,
    fact "Nach Auslegung verbleibt der von der gesetzlichen Regel erfasste Zweifel" d.interpretiveDoubtAfterReview refs,
    .deny (fact "Die Auflage war nach rechtlich maßgeblicher Bestimmung schon vorher fällig" d.dueBeforeDeath refs),
    .check "Der Todesbeleg betrifft den für diese Vollziehung Beschwerten" (d.bearerAtDeath == d.duty.bearer),
    fact "Der Verstorbene war für diese Leistung beim Tod rechtlich der maßgebliche Beschwerte"
      d.sameBearerAtDeathLegallyVerified refs,
    d.accrualOrBindingDuty.byTime "Die bezeichnete Auflage ist rechtlich angefallen" d.duty.scope.asOf refs,
    d.death.byTime "Der bezeichnete Beschwerte ist gestorben" d.duty.scope.asOf refs,
    match d.accrualOrBindingDuty.time,d.death.time with
    | some binding,some death => .check "Bindung der Auflage lag ab Erbfall bis zum Tod des Beschwerten vor"
        (d.duty.scope.key.fall ≤ binding && binding < death)
    | _,_ => gap "Zeitpunkt der Bindung durch die Auflage und Tod des Beschwerten sind geordnet" refs]

def DiscretionaryTime.finding (d : DiscretionaryTime) : Branch String :=
  emit "2192-2181-performance-due-at-death-of-discretionary-bearer" d.duty.scope.subject
    "Die in freies zeitliches Belieben gestellte Leistung wird nach der gesetzlichen Auslegung beim Tod des Beschwerten fällig."
    [defaultDueSource] d.dueAtDeath d.death.time

namespace Examples

open TestamentaryChargeExecution.Examples (charge duty)

private def entrusts (c : Charge) (decision : Entrustment.Decision)
    (authority : Option Entrustment.Authority := none) : Entrustment.Facts :=
  ⟨c.scope.gift.will,c.scope.key.clause,"Luan",decision,.charge,.yes,authority,.yes⟩

private def recipientAuthority (c : Charge) : Entrustment.Authority :=
  ⟨c.scope.key.will,c.scope.key.clause,"Luan",.selectPurposeChargeRecipient "Ausbildung fördern",.yes⟩

private def bearer (c : Charge) (who : String) (role : Burden.Role) (express : Bool) : Bearer :=
  let review : Burden.DirectionCheck := ⟨c.scope.key,"Zuordnung der Auflage",.yes⟩
  ⟨c,who,⟨c.scope.key,who,role,c.scope.asOf,.yes⟩,
    if express then .appoints review who else .noOtherInstruction review⟩

private def byShares (id : String) : Distribution :=
  let c := charge id
  ⟨c,.amongHeirs,
    [⟨bearer c "Mara" .heir false,.heirShare (mkRat 1 2),.yes⟩,
     ⟨bearer c "Jan" .heir false,.heirShare (mkRat 1 4),.yes⟩],.yes,"",.no⟩

private def byValues (id : String) : Distribution :=
  let c := charge id
  ⟨c,.amongLegatees,
    [⟨bearer c "Kian" .legatee true,.benefitsValue 20000 "V14",.yes⟩,
     ⟨bearer c "Ria" .legatee true,.benefitsValue 80000 "V14",.yes⟩],.yes,"V14",.no⟩

private def alternatives (id : String) (selector : Selector := .third "Luan" .yes .none) : Alternatives :=
  ⟨duty id,"Instrumentenauswahl",["Flöte F","Gitarre G"],.yes,selector⟩

private def chooses (a : Alternatives) (actor := "Luan") (item := "Gitarre G") : Determination :=
  ⟨a.duty.scope.key,a.directive,34,actor,item,a.duty.bearer,Observed.at 36,.yes⟩

private def genus (id : String) : Genus :=
  ⟨duty id,"Leihinstrument","Musikinstrument der bezeichneten Stufe",.yes,.yes,.beneficiary "Nadja" .yes⟩

private def genusChoice (g : Genus) : Determination :=
  ⟨g.duty.scope.key,g.directive,39,"Nadja","Konkretes Instrument S14","",{},.unknown⟩

private def purpose (id : String) : PurposePerformance :=
  ⟨duty id,"Förderung einer angehenden Musikschülerin",.yes,.yes,.yes⟩

private def loss (id : String) : BearerLoss :=
  ⟨charge id,"Solveig","Pia",Observed.at 17,.yes,.yes,.yes,.no⟩

private def impossible (id : String) (cure : CureClause := .none) : PossibilityAtOpening :=
  let c := charge id
  ⟨c,c.scope.key.fall,.yes,.no,cure⟩

private def due (id : String) : DiscretionaryTime :=
  let d := duty id
  ⟨d,.yes,.yes,.no,Observed.at 22,d.bearer,Observed.at 60,.yes⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem corresponding_2065_forbids_entrusting_operation_and_keeps_the_purpose_exception :
    let c := charge "delegation"
    let r := recipientAuthority c
    (prohibitedEntrustment c (entrusts c .operation (some r)) .operation).established &&
    (prohibitedEntrustment c (entrusts c .recipient) .recipient).established &&
    (prohibitedEntrustment c (entrusts c .recipient (some r)) .recipient).established false &&
    (prohibitedEntrustment c (entrusts c .benefitObject) .benefitObject).established := by decide

theorem the_charge_can_attach_to_heirs_or_legatees_and_share_by_distinct_weights :
    let c := charge "bearer"
    let inherited := byShares "heirs"
    let bequeathed := byValues "legatees"
    (bearer c "Mara" .heir false).isBurdened.established &&
    (bearer c "Kian" .legatee false).isBurdened.established false &&
    (bearer c "Kian" .legatee true).isBurdened.established &&
    (bearer c "Pio" .other true).isBurdened.established false &&
    inherited.shares == some [("Mara",mkRat 2 3),("Jan",mkRat 1 3)] &&
    bequeathed.shares == some [("Kian",mkRat 1 5),("Ria",mkRat 4 5)] &&
    ({bequeathed with contraryIntention := .yes}.shares).isNone &&
    ({bequeathed with sameValuationBasis := "Andere Bewertungsbasis"}.shares).isNone := by decide

theorem alternative_and_generic_performance_use_the_correct_selection :
    let a := alternatives "alternatives"
    let choice := chooses a
    let returned := alternatives "alternatives" (.third "Luan" .yes (.probateTerm 32 .yes .yes))
    let g := genus "genus"
    (a.validChoice choice).established &&
    (a.validChoice (chooses a "Luan" "Gegenstand aus anderem Testament")).established false &&
    (a.validChoice {choice with notifiedTo := "Nadja"}).established false &&
    (returned.validChoice (chooses returned returned.duty.bearer)).established &&
    (returned.validChoice (chooses returned)).established false &&
    (g.ordinaryPerformance (genusChoice g) .yes .yes).established &&
    (g.suitableItem "Ersatzinstrument E" .yes .yes).established &&
    (g.suitableItem "Ersatzinstrument E" .yes .no).established false &&
    (g.ordinaryPerformance (genusChoice g) .yes .no).established false := by decide

theorem purpose_and_retention_treat_contrary_facts_for_the_same_charge :
    let p := purpose "purpose"
    let b := loss "loss"
    p.byEquity.established &&
    ({p with establishedByTestator := .no}.byEquity).established false &&
    b.newBearer.established &&
    ({b with succeedingBenefitsImmediately := .no}.retainsCharge).established &&
    ({b with succeedingBenefitsImmediately := .no}.newBearer).established false &&
    ({b with firstFailsToAcquireByThisLoss := .no}.retainsCharge).established false &&
    ({b with contraryIntention := .yes}.newBearer).established false := by decide

theorem curing_impossibility_and_initial_legal_prohibition_have_separate_requirements :
    let absolute := impossible "absolute"
    let conditional := impossible "condition" (.ifPossible .yes .yes)
    let cured := impossible "term" (.laterConditionOrTerm .yes (Observed.at 43) (Observed.at 42))
    let uncured := impossible "term" (.laterConditionOrTerm .yes (Observed.at 43) (Observed.at 44))
    absolute.validUnderRule.established false &&
    conditional.validUnderRule.established &&
    cured.validUnderRule.established &&
    uncured.validUnderRule.established false &&
    ({conditional with legalProhibition := .yes}.validUnderRule).established false &&
    openGuard ({cured with cure := .laterConditionOrTerm .yes (Observed.at 43) {}}.validUnderRule) := by decide

theorem discretion_defaults_to_death_of_the_matching_bearer_only_in_doubt :
    let d := due "due"
    d.dueAtDeath.established &&
    ({d with bearerAtDeath := "Eine andere Person"}.dueAtDeath).established false &&
    ({d with dueBeforeDeath := .yes}.dueAtDeath).established false &&
    ({d with interpretiveDoubtAfterReview := .no}.dueAtDeath).established false &&
    openGuard ({d with death := {}}.dueAtDeath) := by decide

private def showCase (c : Charge) (description : String) (branches : List (Branch String)) : PackageCase :=
  ({c.scope.gift.will.review with description} : Evaluation).toCase branches
    ["Die entsprechende Anwendbarkeit wird für die konkret bezeichnete Auflage und die jeweilige Rechtsfrage geprüft.",
     "Bestimmte Personen, Fristen, Befugnisse und die konkret maßgebliche rechtliche Bewertung von Leistungen sind als Fallbelege ausgewiesen."]

def cases : List PackageCase := [
  (let c := charge "A2192-2065-geltung-der-auflage"
   showCase c "Ein Dritter soll darüber entscheiden, ob die Auflage gelten soll."
     (delegationFindings c (entrusts c .operation))),
  (let c := charge "A2192-2065-zweckgebundene-personenwahl"
   showCase c "Die Befugnis des Dritten ist als Auswahl der begünstigten Person für den vom Erblasser selbst bestimmten Zweck der Auflage geprüft."
     (delegationFindings c (entrusts c .recipient (some (recipientAuthority c))))),
  (let c := charge "A2192-2147-erbe-oder-vermaechtnisnehmer"
   showCase c "Mangels abweichender Anordnung ist die Erbin beschwert. Ein Vermächtnisnehmer kann ausdrücklich beschwert sein."
     [(bearer c "Mara" .heir false).finding,(bearer c "Jan" .legatee false).finding,(bearer c "Kian" .legatee true).finding]),
  (let f := byShares "A2192-2148-mehrere-erben"
   showCase f.charge "Die beiden Beschwerten haben Erbquoten von einer Hälfte und einem Viertel. Der Erblasser bestimmt keine abweichende Lastenverteilung."
     [f.finding]),
  (let f := byValues "A2192-2148-mehrere-vermaechtnisnehmer"
   showCase f.charge "Zwei durch dieselbe Auflage beschwerte Vermächtnisnehmer erhalten unterschiedlich wertvolle Zuwendungen."
     [f.finding]),
  (let f := alternatives "A2192-2154-dritter-waehlt-zugunsten-der-auflage"
   showCase f.duty.charge "Der Dritte wählt aus zwei testamentarisch benannten Leistungen und erklärt seine Wahl dem Beschwerten."
     [f.finding (chooses f)]),
  (let f := alternatives "A2192-2154-gerichtlicher-fristablauf" (.third "Luan" .yes (.probateTerm 32 .yes .yes))
   showCase f.duty.charge "Die gerichtliche Erklärungsfrist ist abgelaufen. Der Beschwerte übt das übergegangene Wahlrecht aus."
     [f.finding (chooses f f.duty.bearer)]),
  (let g := genus "A2192-2155-auswahl-offenbar-unpassend"
   showCase g.duty.charge "Die bestimmte Sache gehört zur Gattung, passt aber offenbar nicht zu den für die Auflage maßgeblichen Umständen."
     [g.finding (genusChoice g) .yes .yes,g.suitableFinding "Instrument E" .yes .yes]),
  (let f := purpose "A2192-2156-leistung-nach-billigem-ermessen"
   showCase f.duty.charge "Der Erblasser legt den Ausbildungszweck fest und überlässt die Wahl der geeigneten Förderleistung nach billigem Ermessen."
     [f.finding]),
  (let f := loss "A2192-2161-unmittelbarer-nachfolger"
   showCase f.charge "Die zunächst Beschwerte erwirbt die vorgesehene Stellung wegen Vorversterbens nicht. Die Auflage bleibt wirksam und beschwert die unmittelbar Begünstigte."
     f.findings),
  (let f := impossible "A2192-2171-leistung-nach-rechtzeitiger-behebung" (.laterConditionOrTerm .yes (Observed.at 43) (Observed.at 42))
   showCase f.charge "Die zunächst für jedermann unmögliche Leistung wird vor dem späteren Beginn der Auflage möglich."
     f.findings),
  (let f := impossible "A2192-2171-rechtliches-verbot-beim-erbfall" (.ifPossible .yes .yes)
   showCase f.charge "Die Unmöglichkeit wäre behebbar. Ein beim Erbfall bestehendes gesetzliches Verbot steht der Auflage entgegen."
     ({f with legalProhibition := .yes}.findings)),
  (let f := due "A2192-2181-faelligkeit-beim-tod"
   showCase f.duty.charge "Der Beschwerte hatte die Zeit der Erfüllung frei zu bestimmen. Sein Tod ist eindeutig festgestellt."
     [f.finding])]

end Examples

def package : Package :=
  ⟨"testamentary-charge-rules", "Entsprechende Anwendung vermächtnisrechtlicher Regeln auf Auflagen (§ 2192 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryChargeRules
