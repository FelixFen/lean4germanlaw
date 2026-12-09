import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.PurchaseCureAndDeadlines

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence Record)
open PurchaseDefectRemediesAndLimitation
  (DefectCase WarrantyContext DatedOccurrence RemedialPeriod WaiverAuthority WaiverPurpose WithdrawalConditions)

abbrev choiceSource := "bgb.439.1.1.cure-choice"
abbrev costsSource := "bgb.439.2.1.necessary-cure-costs"
abbrev installationSource := "bgb.439.3.1.installed-goods-expenses"
abbrev refusalSource := "bgb.439.4.1.disproportionate-cost-refusal"
abbrev factorsSource := "bgb.439.4.2.cost-disproportion-factors"
abbrev otherSource := "bgb.439.4.3.alternative-cure"
abbrev secondRefusalSource := "bgb.439.4.3.refusal-of-the-other-kind"
abbrev provideSource := "bgb.439.5.1.make-goods-available"
abbrev returnSource := "bgb.439.6.1.return-defective-thing-after-replacement"
abbrev returnCostSource := "bgb.439.6.2.seller-takes-back-at-own-cost"
abbrev generalSources := "bgb.440.1.ordinary-deadline-exceptions-retained"
abbrev bothSource := "bgb.440.1.both-kinds-lawfully-refused"
abbrev failedSource := "bgb.440.1.available-cure-failed"
abbrev unreasonableSource := "bgb.440.1.available-cure-unreasonable"
abbrev twoSource := "bgb.440.2.second-unsuccessful-repair"
abbrev contrarySource := "bgb.440.2.repair-presumption-rebuttal"
abbrev consumerNoUseSource := "bgb.475.3.1.no-use-value-after-replacement"
abbrev consumerRefurbishedSource := "bgb.475.6.4.refurbished-replacement-only-on-express-request"
abbrev consumerWithdrawSource := "bgb.475d.1.1.special-withdrawal-deadline-exceptions"
abbrev consumerDelaySource := "bgb.475d.1.1.1.no-cure-after-reasonable-time-from-notice"
abbrev consumerAttemptSource := "bgb.475d.1.1.2.defect-shows-despite-attempt"
abbrev consumerSeveritySource := "bgb.475d.1.1.3.severe-defect-justifies-early-withdrawal"
abbrev consumerRefusedSource := "bgb.475d.1.1.4.refusal-of-proper-cure"
abbrev consumerObviousSource := "bgb.475d.1.1.5.obvious-failure-to-cure-properly"
abbrev consumerDamagesSource := "bgb.475d.2.1.consumer-damages-deadline-exceptions"
abbrev consumerDisplacementSource := "bgb.475d.2.2.ordinary-damages-exceptions-displaced"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"purchase-cure-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

inductive Kind where
  | repair | replacement
  deriving BEq, DecidableEq, Repr

def Kind.label : Kind → String
  | .repair => "Nachbesserung"
  | .replacement => "Nachlieferung"

def Kind.other : Kind → Kind
  | .repair => .replacement
  | .replacement => .repair

structure Matter where
  sale : String
  thing : String
  defect : String
  reference : Tick
  deriving BEq, Repr

def Matter.from (d : DefectCase) : Matter :=
  ⟨d.statutory.sale.id, d.statutory.sale.thing, d.defect, d.reference⟩

def Matter.scope (m : Matter) (w : WarrantyContext) : Guard :=
  .check "Beleg betrifft denselben Kauf, dieselbe Kaufsache, denselben Mangel und dessen Bezugspunkt"
    (m == Matter.from w.defect)

def defectWindow (d : DefectCase) (e : Occurrence) (label source : String) : Guard := .all [
  .check "Das hier geprüfte Ereignis ist bezeichnet und folgt auf den maßgeblichen Mangelbezugspunkt"
    (!e.name.isEmpty && d.reference ≤ e.atTime),
  e.observed d.statutory.sale.asOf label [source]]

private def subjectFor (w : WarrantyContext) (kind : Kind) : String :=
  s!"{w.defect.subject}, {kind.label}"

structure Choice where
  matter : Matter
  kind : Kind
  buyer : String
  seller : String
  occurred : Occurrence
  lawfullyExercised : Evidence := .unknown
  deriving Repr

def Choice.scope (choice : Choice) (w : WarrantyContext) (kind : Kind) (source : String) : Guard := .all [
  choice.matter.scope w,
  .check "Wahl derselben Nacherfüllungsart durch den Käufer gegenüber dem Verkäufer"
    (choice.kind == kind && choice.buyer == w.defect.statutory.sale.buyer && choice.seller == w.defect.statutory.sale.seller),
  defectWindow w.defect choice.occurred "Nacherfüllungswahl des Käufers" source,
  .fact "Die Wahl wurde in der konkreten Beziehung rechtlich ausgeübt" choice.lawfullyExercised [source]]

def cureChoiceRightRule (w : WarrantyContext) (kind : Kind) : Branch String :=
  branch (if kind == .repair then "buyer-may-choose-repair" else "buyer-may-choose-replacement")
    [choiceSource] (subjectFor w kind)
    s!"Der Käufer kann die {kind.label} als Art der Nacherfüllung wählen. Eine spätere Sperre dieser Art kann sich aus der gesonderten Prüfung ergeben."
    (w.scope choiceSource)

def chosenCureRule (w : WarrantyContext) (choice : Choice) (kind : Kind) : Branch String :=
  branch "buyer-exercises-the-cure-choice" [choiceSource] (subjectFor w kind)
    s!"Die Wahl der {kind.label} ist gegenüber dem Verkäufer ausgeübt."
    (.all [w.scope choiceSource, choice.scope w kind choiceSource]) (some choice.occurred.atTime)

inductive CostKind where
  | transport | travel | labour | material | other | removal | fittingOrAttachment
  deriving BEq, Repr

def CostKind.label : CostKind → String
  | .transport => "Transportkosten" | .travel => "Wegekosten" | .labour => "Arbeitskosten"
  | .material => "Materialkosten" | .other => "andere Nacherfüllungskosten"
  | .removal => "Entfernungskosten" | .fittingOrAttachment => "Einbau- oder Anbringungskosten"

def CostKind.fittingRelated : CostKind → Bool
  | .removal | .fittingOrAttachment => true
  | _ => false

structure Expense where
  id : String
  matter : Matter
  kind : CostKind
  quantifiedAmount : Option Nat
  unit : String
  neededForCure : Evidence := .unknown
  amountLegallyDetermined : Evidence := .unknown
  deriving Repr

def Expense.qualifies (expense : Expense) (w : WarrantyContext) (source : String) : Guard := .all [
  expense.matter.scope w,
  .check "Aufwand ist konkret bezeichnet" !expense.id.isEmpty,
  .fact "Aufwand ist für diese konkrete Nacherfüllung erforderlich" expense.neededForCure [source]]

def Expense.amountScope (expense : Expense) (source : String) : Guard := .all [
  .check "Rechnungseinheit für den bestimmten Aufwand ist festgelegt" !expense.unit.isEmpty,
  .fact "Die rechtlich anzusetzende Höhe dieses Aufwands ist festgestellt"
    (if expense.quantifiedAmount.isSome then expense.amountLegallyDetermined else .unknown) [source]]

def Expense.label (expense : Expense) : String :=
  s!"{expense.id}, {expense.kind.label}" ++ match expense.quantifiedAmount with
    | some amount => s!", {amount} {expense.unit}"
    | none => ""

def expenseUnder439Para2 (w : WarrantyContext) (expense : Expense) : Guard := .all [
  w.scope costsSource, expense.qualifies w costsSource,
  .check "Für diesen allgemeinen Kostenzweig gehört der Aufwand zu § 439 Abs. 2" !expense.kind.fittingRelated]

def necessaryCostDutyRule (w : WarrantyContext) (expense : Expense) : Branch String :=
  branch "seller-is-responsible-for-necessary-cure-cost" [costsSource]
    (w.defect.subject ++ ", " ++ expense.id ++ ", " ++ expense.kind.label)
    "Der Verkäufer trägt den bezeichneten erforderlichen Aufwand dem Grunde nach. Die konkrete Höhe wird gesondert geprüft."
    (expenseUnder439Para2 w expense)

def necessaryCostsRule (w : WarrantyContext) (expense : Expense) : Branch String :=
  branch "seller-bears-cure-cost" [costsSource] (w.defect.subject ++ ", " ++ expense.label)
    "Der Verkäufer trägt den bezeichneten erforderlichen Aufwand in der rechtlich bestimmten Höhe."
    (.all [expenseUnder439Para2 w expense, expense.amountScope costsSource])

inductive FittingKind where
  | fitted | attached
  deriving Repr

inductive ApparentDefect where
  | firstAppeared (event : Occurrence) (qualifiedAsApparent : Evidence)
  | notApparentThrough (time : Tick) (established : Evidence)
  | unknown | disputed
  deriving Repr

structure Installation where
  matter : Matter
  fittedByBuyer : String
  hostThing : String
  kind : FittingKind
  occurred : Occurrence
  consistentWithNatureAndIntendedUse : Evidence := .unknown
  apparent : ApparentDefect := .unknown
  deriving Repr

def Installation.scope (i : Installation) (w : WarrantyContext) : Guard :=
  let src := installationSource
  let comparison := match i.apparent with
    | .firstAppeared e qualified => .all [
        .check "Zum Offenbarwerden ist ein Ereignis bezeichnet" !e.name.isEmpty,
        e.observed w.defect.statutory.sale.asOf "Offenbarwerden des zugeordneten Mangels" [src],
        .fact "Der konkrete Mangel wurde hier im Rechtssinn offenbar" qualified [src],
        if e.atTime == i.occurred.atTime then .fact "Reihenfolge Einbau oder Anbringen und Offenbarwerden bei gleicher Zeitmarke" .unknown [src]
        else .check "Einbau oder Anbringen liegt vor Offenbarwerden" (i.occurred.atTime < e.atTime)]
    | .notApparentThrough t e => .all [
        .check "Belegter Zeitraum erfasst den Einbau, endet spätestens bei Bewertung" (i.occurred.atTime ≤ t && t ≤ w.defect.statutory.sale.asOf),
        .fact "Der zugeordnete Mangel war bis einschließlich der geprüften Zeitmarke noch nicht offenbar" e [src]]
    | .unknown => .fact "Zeitliches Verhältnis zum Offenbarwerden des konkreten Mangels" .unknown [src]
    | .disputed => .fact "Zeitliches Verhältnis zum Offenbarwerden des konkreten Mangels" .disputed [src]
  .all [i.matter.scope w,
    .check "Käufer baut die Kaufsache in eine konkret bezeichnete andere Sache ein oder bringt sie daran an"
      (i.fittedByBuyer == w.defect.statutory.sale.buyer && !i.hostThing.isEmpty && i.hostThing != i.matter.thing),
    .check "Kauf und bezeichnetes Einbau- oder Anbringungsereignis sind chronologisch zugeordnet"
      (!i.occurred.name.isEmpty && w.defect.statutory.sale.conclusion.atTime ≤ i.occurred.atTime),
    i.occurred.observed w.defect.statutory.sale.asOf (match i.kind with | .fitted => "Einbau" | .attached => "Anbringung") [src],
    .fact "Einbau oder Anbringen entsprechen Art und Verwendungszweck der Kaufsache"
      i.consistentWithNatureAndIntendedUse [src], comparison]

structure InstallationExpense where
  installation : Installation
  expense : Expense
  forThisRemovalOrNewFitting : Evidence := .unknown
  deriving Repr

def InstallationExpense.scope (f : InstallationExpense) (w : WarrantyContext) : Guard :=
  let src := installationSource
  .all [w.scope src, f.installation.scope w, f.expense.qualifies w src,
    .check "Geprüfter Aufwand betrifft Entfernung oder erneutes Einbauen oder Anbringen" f.expense.kind.fittingRelated,
    .fact "Der Aufwand betrifft genau diesen Einbau- oder Anbringungsfall und seine Nacherfüllung"
      f.forThisRemovalOrNewFitting [src]]

def installationExpenseDutyRule (w : WarrantyContext) (f : InstallationExpense) : Branch String :=
  branch "seller-is-responsible-for-installation-expense" [installationSource]
    (w.defect.subject ++ ", " ++ f.expense.id ++ ", " ++ f.expense.kind.label)
    "Der Verkäufer trägt den konkret zugeordneten notwendigen Ausbau-, Einbau- oder Anbringungsaufwand dem Grunde nach."
    (f.scope w)

def installationExpenseRule (w : WarrantyContext) (f : InstallationExpense) : Branch String :=
  let src := installationSource
  branch "seller-reimburses-removal-or-new-fitting" [src] (w.defect.subject ++ ", " ++ f.expense.label)
    "Der Verkäufer hat den bezeichneten erforderlichen Aufwand für Entfernen oder für Einbau oder Anbringen der nachgebesserten oder mangelfreien Ersatzsache zu ersetzen."
    (.all [f.scope w, f.expense.amountScope src])

structure Disproportionality where
  matter : Matter
  kind : Kind
  incurredOnlyAtDisproportionateCosts : Evidence := .unknown
  valueIfConformingConsidered : Evidence := .unknown
  significanceOfThisDefectConsidered : Evidence := .unknown
  whetherOtherKindAvoidsSeriousDisadvantageConsidered : Evidence := .unknown
  deriving Repr

def Disproportionality.factors (f : Disproportionality) (w : WarrantyContext) (kind : Kind) : Guard :=
  let src := factorsSource
  .all [f.matter.scope w, .check "Abwägung betrifft die geprüfte Nacherfüllungsart" (f.kind == kind),
    .fact "Wert der Kaufsache im mangelfreien Zustand berücksichtigt" f.valueIfConformingConsidered [src],
    .fact "Bedeutung des konkret betroffenen Mangels berücksichtigt" f.significanceOfThisDefectConsidered [src],
    .fact "Berücksichtigt, ob die andere Art ohne erhebliche Nachteile für diesen Käufer verfügbar ist"
      f.whetherOtherKindAvoidsSeriousDisadvantageConsidered [src]]

def costFactorsRule (w : WarrantyContext) (f : Disproportionality) (kind : Kind) : Branch String :=
  branch "cost-assessment-considers-the-statutory-factors" [factorsSource] (subjectFor w kind)
    "Die konkret bezeichnete Kostenabwägung berücksichtigt die drei ausdrücklich genannten Faktoren."
    (.all [w.scope factorsSource, f.factors w kind])

def Disproportionality.qualifies (f : Disproportionality) (w : WarrantyContext) (k : Kind) : Guard :=
  .all [f.factors w k, .fact "Geprüfte Art ist nach der konkret festgestellten Abwägung nur mit unverhältnismäßigen Kosten möglich"
    f.incurredOnlyAtDisproportionateCosts [refusalSource]]

structure Refusal where
  assessment : Disproportionality
  seller : String
  buyer : String
  occurred : Occurrence
  refusalMadeEffective : Evidence := .unknown
  deriving Repr

def Refusal.qualifies (f : Refusal) (w : WarrantyContext) (k : Kind) (source : String) : Guard := .all [
  f.assessment.qualifies w k,
  .check "Diese Verweigerung wurde vom Verkäufer gegenüber dem Käufer erklärt"
    (f.seller == w.defect.statutory.sale.seller && f.buyer == w.defect.statutory.sale.buyer),
  defectWindow w.defect f.occurred "Verweigerung dieser Nacherfüllungsart" source,
  .fact "Für die bezeichnete Art wirksam ausgeübte Verweigerung nach § 439 Abs. 4 Satz 1" f.refusalMadeEffective [source]]

structure CureChoices where
  context : WarrantyContext
  choice : Choice
  repairRefusal : Record Refusal := {}
  replacementRefusal : Record Refusal := {}
  deriving Repr

def CureChoices.refusal (f : CureChoices) (kind : Kind) : Record Refusal :=
  match kind with | .repair => f.repairRefusal | .replacement => f.replacementRefusal

def CureChoices.refusalGuard (f : CureChoices) (k : Kind) (source : String)
    (after : Option Occurrence := none) : Guard :=
  (f.refusal k).guard "Genau zugeordnete wirksame Verweigerung dieser Art" [source] fun r => .all [
    r.qualifies f.context k source,
    match after with
    | none => .top
    | some event => .check "Verweigerung wurde nicht vor diesem maßgeblichen Nacherfüllungsereignis ausgeübt"
        (event.atTime ≤ r.occurred.atTime)]

def mayRefuseChoiceRule (w : WarrantyContext) (choice : Choice) (f : Disproportionality) : Branch String :=
  branch "seller-may-refuse-the-chosen-kind-for-cost" [refusalSource] (subjectFor w choice.kind)
    "Der Verkäufer kann die gewählte Art aufgrund belegter unverhältnismäßiger Kosten verweigern. Eigenständige Leistungsverweigerungsrechte nach § 275 Abs. 2 oder 3 bleiben gesondert prüfbar."
    (.all [w.scope refusalSource, choice.scope w choice.kind refusalSource, f.qualifies w choice.kind])

def refusedChoiceRule (f : CureChoices) : Branch String :=
  let src := refusalSource
  branch "seller-validly-refuses-chosen-kind" [src] (subjectFor f.context f.choice.kind)
    "Der Verkäufer hat die bereits gewählte Nacherfüllungsart nach § 439 Abs. 4 Satz 1 wirksam verweigert."
    (.all [f.context.scope src, f.choice.scope f.context f.choice.kind src,
      f.refusalGuard f.choice.kind src (some f.choice.occurred)]) ((f.refusal f.choice.kind).selected.map (·.occurred.atTime))

def CureChoices.shiftGuard (f : CureChoices) (source : String) : Guard := .all [
  f.context.scope source, f.choice.scope f.context f.choice.kind source,
  f.refusalGuard f.choice.kind source (some f.choice.occurred)]

def remainingKindRule (f : CureChoices) : Branch String :=
  branch "claim-is-limited-to-other-kind-after-refusal" [otherSource] (subjectFor f.context f.choice.kind.other)
    "Der Anspruch ist nach der wirksamen Verweigerung der gewählten Art auf die andere Art beschränkt. Ob diese ihrerseits verweigert werden kann, wird getrennt geprüft."
    (f.shiftGuard otherSource) ((f.refusal f.choice.kind).selected.map (·.occurred.atTime))

def mayAlsoRefuseOtherRule (f : CureChoices) (assessment : Disproportionality) : Branch String :=
  branch "other-kind-has-its-own-disproportionate-cost-refusal" [secondRefusalSource]
    (subjectFor f.context f.choice.kind.other)
    "Auch für die verbleibende Art steht dem Verkäufer bei eigener Unverhältnismäßigkeit das Leistungsverweigerungsrecht zu."
    (.all [f.shiftGuard secondRefusalSource, assessment.qualifies f.context f.choice.kind.other])

structure MakingAvailable where
  matter : Matter
  providedBy : String
  recipient : String
  purpose : Evidence := .unknown
  event : Option Occurrence := none
  enabledExaminationOrCure : Evidence := .unknown
  deriving Repr

def makeAvailableDutyRule (w : WarrantyContext) : Branch String :=
  branch "buyer-must-make-the-thing-available" [provideSource] w.defect.subject
    "Der Käufer hat dem Verkäufer die Kaufsache für die konkrete Nacherfüllung zur Verfügung zu stellen."
    (w.scope provideSource)

def madeAvailableRule (w : WarrantyContext) (f : MakingAvailable) : Branch String :=
  let src := provideSource
  branch "buyer-has-made-the-thing-available" [src] w.defect.subject
    "Die konkrete Kaufsache ist dem Verkäufer zum Zweck der Nacherfüllung tatsächlich zur Verfügung gestellt."
    (.all [w.scope src, f.matter.scope w,
      .check "Bereitstellung durch Käufer an Verkäufer"
        (f.providedBy == w.defect.statutory.sale.buyer && f.recipient == w.defect.statutory.sale.seller),
      .fact "Bereitstellung für die geprüfte Nacherfüllung" f.purpose [src],
      .fact "Prüfung oder Nacherfüllung konkret ermöglicht" f.enabledExaminationOrCure [src],
      match f.event with
      | some e => defectWindow w.defect e "Tatsächliche Bereitstellung" src
      | none => .fact "Ereignis der tatsächlichen Bereitstellung" .unknown [src]])
    (f.event.map (·.atTime))

inductive SuppliedItem where
  | notRefurbished
  | refurbished (consumerExpresslyRequestedIt : Evidence)
  | unknown | disputed
  deriving Repr

structure ReplacementSupply where
  matter : Matter
  replacementItem : String
  suppliedBy : String
  toBuyer : String
  delivery : Occurrence
  conformingAndForCure : Evidence := .unknown
  refurbished : SuppliedItem := .unknown
  deriving Repr

def ReplacementSupply.scope (f : ReplacementSupply) (w : WarrantyContext) (source : String) : Guard := .all [
  w.scope source, f.matter.scope w,
  .check "Andere konkret bezeichnete Sache vom Verkäufer an den Käufer geliefert"
    (!f.replacementItem.isEmpty && f.replacementItem != f.matter.thing && f.suppliedBy == w.defect.statutory.sale.seller && f.toBuyer == w.defect.statutory.sale.buyer),
  defectWindow w.defect f.delivery "Tatsächliche Lieferung zum Zweck der Nacherfüllung" source,
  .fact "Gelieferte Sache ist mangelfrei und Erfüllung des konkreten Ersatzlieferungswegs" f.conformingAndForCure [source],
  .any [w.defect.statutory.setting false source, .all [w.defect.statutory.setting true source,
    match f.refurbished with
    | .notRefurbished => .top
    | .refurbished requested => .fact "Verbraucher hat die überholte Nachlieferung ausdrücklich verlangt"
        requested [source, consumerRefurbishedSource]
    | .unknown => .fact "Auswahl einer gegebenenfalls überholten Nachlieferung nach § 475 Abs. 6 Satz 4"
        .unknown [source, consumerRefurbishedSource]
    | .disputed => .fact "Auswahl einer gegebenenfalls überholten Nachlieferung" .disputed [source, consumerRefurbishedSource]]]]

structure RestitutionRequest where
  matter : Matter
  buyer : String
  seller : String
  returnOfThingWithin346To348 : Evidence := .unknown
  useValueRequested : Bool := false
  deriving Repr

def returnAfterReplacementRule (w : WarrantyContext) (f : ReplacementSupply) (r : RestitutionRequest) : Branch String :=
  let src := returnSource
  branch "seller-may-demand-return-of-defective-thing" [src] (w.defect.subject ++ ", Rückgewähr des Originalstücks")
    "Nach Lieferung der mangelfreien Ersatzsache kann der Verkäufer Rückgewähr der ersetzten mangelhaften Sache im bezeichneten Umfang verlangen. Die weiteren Rückgewährfolgen werden nach §§ 346 bis 348 beurteilt."
    (.all [f.scope w src, r.matter.scope w,
      .check "Geprüfte Rückgewähr der ersetzten Sache betrifft Verkäufer und Käufer in diesem Kauf"
        (r.buyer == w.defect.statutory.sale.buyer && r.seller == w.defect.statutory.sale.seller && !r.useValueRequested),
      .fact "Reichweite des geprüften Sachrückgewähranspruchs ist nach §§ 346 bis 348 bestimmt"
        r.returnOfThingWithin346To348 [src]]) (some f.delivery.atTime)

def sellerTakesBackRule (w : WarrantyContext) (f : ReplacementSupply) : Branch String :=
  branch "seller-takes-back-replaced-thing-at-own-cost" [returnCostSource] w.defect.subject
    "Der Verkäufer hat die konkret ersetzte Sache auf eigene Kosten zurückzunehmen."
    (f.scope w returnCostSource) (some f.delivery.atTime)

def consumerNoUseValueRule (w : WarrantyContext) (f : ReplacementSupply) : Branch String :=
  branch "consumer-does-not-owe-use-value-on-replacement" [consumerNoUseSource] w.defect.subject
    "Obwohl der Ersatzlieferungsvorgang § 439 Abs. 6 unterfällt, schuldet dieser Verbraucher nach § 475 Abs. 3 keine Herausgabe der Nutzungen und keinen Wertersatz dafür."
    (.all [f.scope w returnSource, w.defect.statutory.setting true returnSource]) (some f.delivery.atTime)

def consumerMayReceiveRefurbishedReplacement (w : WarrantyContext) (f : ReplacementSupply) : Branch String :=
  branch "consumer-expressly-requested-refurbished-replacement" [consumerRefurbishedSource] w.defect.subject
    "Für die bezeichnete überholte Nachlieferung liegt das ausdrückliche Verlangen des Verbrauchers vor."
    (.all [f.scope w consumerRefurbishedSource, w.defect.statutory.setting true consumerRefurbishedSource,
      match f.refurbished with
      | .refurbished _ => .top
      | .notRefurbished => .bottom
      | .unknown => .fact "Die Art der gelieferten Ersatzware steht fest" .unknown [consumerRefurbishedSource]
      | .disputed => .fact "Die Art der gelieferten Ersatzware ist streitig" .disputed [consumerRefurbishedSource]])
    (some f.delivery.atTime)

inductive RemedyRoute where
  | withdrawal | damages
  deriving BEq, Repr

def RemedyRoute.label : RemedyRoute → String
  | .withdrawal => "Rücktritt" | .damages => "Schadensersatz statt Leistung"

def RemedyRoute.generalProvision : RemedyRoute → String
  | .withdrawal => "§ 323 Abs. 2" | .damages => "§ 281 Abs. 2"

structure OrdinaryException where
  matter : Matter
  specificallyApplies : Evidence := .unknown
  route : RemedyRoute
  deriving Repr

def ordinaryCureExceptionRule (w : WarrantyContext) (f : OrdinaryException) (r : RemedyRoute) : Branch String :=
  let src := generalSources
  branch "ordinary-deadline-ground-retained" [src] (w.defect.subject ++ ", " ++ r.label)
    s!"Die zusätzliche Fristausnahme des § 440 lässt den konkret belegten selbständigen Ausnahmeweg nach {r.generalProvision} bestehen."
    (.all [w.scope src, w.defect.statutory.setting false src, f.matter.scope w,
      .check "Selbständiger Ausnahmeweg gehört zum geprüften Rechtsbehelf" (f.route == r),
      .fact s!"Selbständige Fristausnahme nach {r.generalProvision} ist für diese konkrete Prüfung belegt"
        f.specificallyApplies [src]])

inductive EntitlementBasis where
  | chosen | otherAfterRefusal
  deriving Repr

structure StillOwed where
  matter : Matter
  kind : Kind
  basis : EntitlementBasis
  noOtherRestrictionInThisCase : Evidence := .unknown
  deriving Repr

def StillOwed.scope (a : StillOwed) (f : CureChoices) (source : String) : Guard :=
  let route := match a.basis with
    | .chosen => Guard.all [f.choice.scope f.context a.kind source,
        .deny (f.refusalGuard a.kind source (some f.choice.occurred))]
    | .otherAfterRefusal => .all [f.shiftGuard source,
        .check "Geprüft ist die andere Art nach Ausübung der ersten Verweigerung" (a.kind == f.choice.kind.other),
        .deny (f.refusalGuard a.kind source ((f.refusal f.choice.kind).selected.map (·.occurred)))]
  .all [a.matter.scope f.context, route,
    .fact "Der Käufer ist auf genau diese Nacherfüllungsart berechtigt. Weitere Sperren wie § 275 sind ausgeschlossen"
      a.noOtherRestrictionInThisCase [source]]

def StillOwed.afterRouteBegan (a : StillOwed) (f : CureChoices) (when : Tick) (source : String) : Guard :=
  let start := match a.basis with
    | .chosen => some f.choice.occurred
    | .otherAfterRefusal => (f.refusal f.choice.kind).selected.map (fun (r : Refusal) => r.occurred)
  match start with
  | some e => .check "Zeitpunkt liegt frühestens beim belegten Beginn dieser Nacherfüllungsart" (e.atTime ≤ when)
  | none => .fact "Beginn der nach wirksamer Verweigerung verbliebenen Nacherfüllungsart" .unknown [source]

structure Attempt where
  matter : Matter
  action : Occurrence
  kind : Kind
  bySeller : String
  forBuyer : String
  actuallyAttempted : Evidence := .unknown
  unsuccessfullyCompleted : Evidence := .unknown
  deriving Repr

def Attempt.eventScope (f : Attempt) (w : WarrantyContext) (kind : Kind) (source : String) : Guard := .all [
  .check "Versuch betrifft denselben Kauf und dieselbe Kaufsache"
    (f.matter.sale == w.defect.statutory.sale.id && f.matter.thing == w.defect.statutory.sale.thing),
  .check "Konkrete Nacherfüllungsart und die beiden Parteien stimmen überein"
    (f.kind == kind && f.bySeller == w.defect.statutory.sale.seller && f.forBuyer == w.defect.statutory.sale.buyer),
  .check "Nacherfüllungsversuch ist dem zeitlich einschlägigen ersten Mangelbezug zugeordnet"
    (!f.matter.defect.isEmpty && !f.action.name.isEmpty &&
      w.defect.statutory.sale.conclusion.atTime ≤ f.matter.reference && f.matter.reference ≤ f.action.atTime),
  f.action.observed w.defect.statutory.sale.asOf "Tatsächlicher Nacherfüllungsversuch" [source],
  .fact "Genau diese Art wurde zum Zweck der Nacherfüllung tatsächlich versucht" f.actuallyAttempted [source]]

def Attempt.scope (f : Attempt) (w : WarrantyContext) (kind : Kind) (source : String) : Guard := .all [
  f.matter.scope w, f.eventScope w kind source]

def Attempt.failed (f : Attempt) (w : WarrantyContext) (kind : Kind) (source : String) : Guard := .all [
  f.scope w kind source, .fact "Konkreter Versuch wurde rechtlich erfolglos abgeschlossen" f.unsuccessfullyCompleted [source]]

structure CureFailure where
  matter : Matter
  kind : Kind
  determinedAt : Occurrence
  failedUnderOtherParticularCircumstances : Evidence := .unknown
  deriving Repr

structure Unreasonableness where
  matter : Matter
  kind : Kind
  buyer : String
  justification : String
  objectivelyUnreasonableForThisBuyer : Evidence := .unknown
  deriving Repr

structure GeneralDeadline where
  choices : CureChoices
  owed : StillOwed
  attempts : List Attempt := []
  relevantHistoryComplete : Evidence := .unknown
  circumstancesDisplacePresumption : Evidence := .unknown
  otherwiseFailed : Record CureFailure := {}
  unreasonable : Option Unreasonableness := none
  deriving Repr

def GeneralDeadline.general (f : GeneralDeadline) (source : String) : Guard := .all [
  f.choices.context.scope source, f.choices.context.defect.statutory.setting false source]

def GeneralDeadline.twoAttempts (f : GeneralDeadline) : Guard :=
  let src := twoSource
  let other := Guard.fact "Weitere einschlägige Nachbesserungsversuche in der Fallakte"
    (absentEvidence f.relevantHistoryComplete) [src]
  let byParty := f.choices.context
  let pairs := f.attempts.flatMap fun a => f.attempts.map fun b => .all [
    a.failed byParty .repair src, b.failed byParty .repair src,
    .check "Zwei verschiedene tatsächliche Versuche" (a.action.name != b.action.name),
    if a.action.atTime == b.action.atTime then .fact "Reihenfolge der zwei Versuche bei gleicher Zeitmarke" .unknown [src]
    else .check "Erster Versuch ging dem zweiten voraus" (a.action.atTime < b.action.atTime),
    f.owed.afterRouteBegan f.choices a.action.atTime src]
  .all [.check "Der konkret zustehende Weg ist Nachbesserung" (f.owed.kind == .repair), .any (pairs ++ [other])]

def GeneralDeadline.evidenceOfFailure (f : GeneralDeadline) : Guard := .any [
  .all [f.twoAttempts, .deny (.fact "Art der Sache, Art des Mangels oder sonstige Umstände ergeben eine abweichende Beurteilung"
    f.circumstancesDisplacePresumption [contrarySource])],
  f.otherwiseFailed.guard "Eigenständig festgestellte andere Umstände des Fehlschlagens" [failedSource] fun h => .all [
    h.matter.scope f.choices.context,
    .check "Festgestelltes Fehlschlagen betrifft die geschuldete Art" (h.kind == f.owed.kind),
    f.owed.afterRouteBegan f.choices h.determinedAt.atTime failedSource,
    defectWindow f.choices.context.defect h.determinedAt "Eigenständig festgestelltes Fehlschlagen" failedSource,
    .fact "Die geschuldete Art der Nacherfüllung ist aus anderen rechtlich festgestellten Umständen fehlgeschlagen"
      h.failedUnderOtherParticularCircumstances [failedSource]]]

def twoRepairsPresumptionRule (f : GeneralDeadline) : Branch String :=
  branch "second-unsuccessful-repair-triggers-presumption" [twoSource] (subjectFor f.choices.context .repair)
    "Die konkret geschuldete Nachbesserung gilt nach zwei erfolglosen Versuchen mangels festgestellten Gegengrunds als fehlgeschlagen."
    (.all [f.general twoSource, f.owed.scope f.choices twoSource, f.twoAttempts,
      .deny (.fact "Art der Sache, Art des Mangels oder sonstige Umstände ergeben eine abweichende Beurteilung"
        f.circumstancesDisplacePresumption [contrarySource])])

def differingRepairCircumstancesRule (f : GeneralDeadline) : Branch String :=
  branch "specific-circumstances-displace-ordinary-repair-presumption" [contrarySource]
    (subjectFor f.choices.context .repair)
    "Die für den konkreten Fall festgestellten besonderen Umstände verdrängen die Regelvermutung nach zwei erfolglosen Versuchen. Andere Gründe für Fehlschlagen bleiben getrennt prüfbar."
    (.all [f.general contrarySource, f.owed.scope f.choices contrarySource, f.twoAttempts,
      .fact "Abweichung ist nach Art der Sache, Art des Mangels oder sonstigen Umständen festgestellt"
        f.circumstancesDisplacePresumption [contrarySource]])

inductive GeneralGround where
  | bothRefused | failed | unreasonable
  deriving Repr

def GeneralGround.source : GeneralGround → String
  | .bothRefused => bothSource | .failed => failedSource | .unreasonable => unreasonableSource

def GeneralGround.key : GeneralGround → String
  | .bothRefused => "both-kinds-lawfully-refused" | .failed => "owed-kind-has-failed" | .unreasonable => "owed-kind-is-unreasonable"

def GeneralGround.label : GeneralGround → String
  | .bothRefused => "Beide Nacherfüllungsarten wurden nach § 439 Abs. 4 wirksam verweigert."
  | .failed => "Die dem Käufer zustehende Art der Nacherfüllung ist fehlgeschlagen."
  | .unreasonable => "Die dem Käufer zustehende Art der Nacherfüllung ist ihm im bezeichneten Fall unzumutbar."

def GeneralDeadline.groundGuard (f : GeneralDeadline) (g : GeneralGround) : Guard :=
  let src := g.source
  let w := f.choices.context
  .all [f.general src,
    match g with
    | .bothRefused => .all [f.choices.refusalGuard .repair src, f.choices.refusalGuard .replacement src]
    | .failed => .all [f.owed.scope f.choices src, f.evidenceOfFailure]
    | .unreasonable => .all [f.owed.scope f.choices src,
        match f.unreasonable with
        | some u => .all [u.matter.scope w,
            .check "Unzumutbarkeit der geschuldeten Art betrifft genau diesen Käufer und ist begründet"
              (u.kind == f.owed.kind && u.buyer == w.defect.statutory.sale.buyer && !u.justification.isEmpty),
            .fact ("Die konkret verbleibende Art ist unzumutbar: " ++ u.justification)
              u.objectivelyUnreasonableForThisBuyer [src]]
        | none => .fact "Begründete Unzumutbarkeit der noch zustehenden Art für diesen Käufer" .unknown [src]]]

def generalDeadlineExceptionRule (f : GeneralDeadline) (g : GeneralGround) (route : RemedyRoute) : Branch String :=
  branch g.key [g.source] (f.choices.context.defect.subject ++ ", " ++ route.label)
    (g.label ++ " Für den geprüften Rechtsbehelf entfällt nach § 440 das Erfordernis einer weiteren Fristsetzung.")
    (f.groundGuard g)

structure Notice where
  matter : Matter
  communicatedBy : String
  receivedBy : String
  received : Occurrence
  adequateNoticeOfThisDefect : Evidence := .unknown
  deriving Repr

def Notice.scope (n : Notice) (w : WarrantyContext) (source : String) : Guard := .all [
  n.matter.scope w,
  .check "Unterrichtung des Verkäufers durch den Verbraucher in diesem Kauf"
    (n.communicatedBy == w.defect.statutory.sale.buyer && n.receivedBy == w.defect.statutory.sale.seller),
  defectWindow w.defect n.received "Empfang der Mangelunterrichtung" source,
  .fact "Genau dieser Mangel ist rechtlich ausreichend mitgeteilt" n.adequateNoticeOfThisDefect [source]]

structure DelayedConsumerCure where
  notice : Notice
  firstExpired : DatedOccurrence
  reasonableEndGivenNaturePurposeAndNotice : Evidence := .unknown
  noProperCureByDeadline : Evidence := .unknown
  deriving Repr

def DelayedConsumerCure.qualifies (f : DelayedConsumerCure) (w : WarrantyContext) (source : String) : Guard := .all [
  f.notice.scope w source,
  f.firstExpired.scope w.defect.statutory.sale.asOf "Erreichte Grenze der angemessenen Frist" source,
  .check "Fristablauf liegt nach der Unterrichtung" (f.notice.received.atTime < f.firstExpired.occurrence.atTime),
  .fact "Das rechtlich bestätigte Fristende berücksichtigt Ware, Verwendungszweck und den nachgewiesenen Beginn"
    f.reasonableEndGivenNaturePurposeAndNotice [source],
  .fact "Keine ordnungsgemäße Nacherfüllung bis zum rechtlich bestimmten angemessenen Fristablauf"
    f.noProperCureByDeadline [source]]

structure ManifestationAfterAttempt where
  attempt : Attempt
  visibleAgain : Occurrence
  pertainsToThisDefect : Evidence := .unknown
  deriving Repr

def ManifestationAfterAttempt.qualifies (m : ManifestationAfterAttempt) (w : WarrantyContext) (source : String) : Guard := .all [
  m.attempt.eventScope w m.attempt.kind source,
  defectWindow w.defect m.visibleAgain "Auftreten des konkreten Mangels trotz Nacherfüllungsversuchs" source,
  .check "Festgestelltes Auftreten folgt zeitlich auf den Versuch" (m.attempt.action.atTime < m.visibleAgain.atTime),
  .fact "Auftreten des konkret geltend gemachten Mangels ist trotz des zugeordneten Nacherfüllungsversuchs für § 475d Abs. 1 Nr. 2 rechtlich erheblich"
    m.pertainsToThisDefect [source]]

inductive ConsumerGround where
  | overdue | afterAttempt | severe | properCureRefused | properCureObviouslyFails
  deriving BEq, Repr

def ConsumerGround.number : ConsumerGround → Nat
  | .overdue => 1 | .afterAttempt => 2 | .severe => 3 | .properCureRefused => 4 | .properCureObviouslyFails => 5

def ConsumerGround.source : ConsumerGround → String
  | .overdue => consumerDelaySource | .afterAttempt => consumerAttemptSource | .severe => consumerSeveritySource
  | .properCureRefused => consumerRefusedSource | .properCureObviouslyFails => consumerObviousSource

def ConsumerGround.condition : ConsumerGround → String
  | .overdue => "Unterrichtung und angemessener Fristablauf ohne ordnungsgemäße Nacherfüllung"
  | .afterAttempt => "Mangel zeigt sich trotz tatsächlichem Nacherfüllungsversuch"
  | .severe => "Mangel ist so schwerwiegend, dass sofortige Lösung gerechtfertigt ist"
  | .properCureRefused => "Verkäufer verweigert ordnungsgemäße Nacherfüllung gemäß § 439 Abs. 1 oder 2 oder § 475 Abs. 6"
  | .properCureObviouslyFails => "Unterbleiben ordnungsgemäßer Nacherfüllung ist nach den konkreten Umständen offensichtlich"

structure ConsumerAssessment where
  matter : Matter
  actor : String
  reason : ConsumerGround
  evaluatedAt : Occurrence
  statutoryThresholdMet : Evidence := .unknown
  deriving Repr

def ConsumerAssessment.qualifies (a : ConsumerAssessment) (w : WarrantyContext) (g : ConsumerGround) (source : String) : Guard := .all [
  a.matter.scope w,
  .check "Beurteilung gehört zu diesem Verkäufer und genau dem gesetzlich bezeichneten Zweig"
    (a.actor == w.defect.statutory.sale.seller && a.reason == g),
  defectWindow w.defect a.evaluatedAt "Wahrnehmbarer Zeitpunkt des konkreten gesetzlichen Fristgrunds" source,
  .fact g.condition a.statutoryThresholdMet [source]]

structure ConsumerDeadline where
  context : WarrantyContext
  late : Record DelayedConsumerCure := {}
  manifestation : Record ManifestationAfterAttempt := {}
  severe : Record ConsumerAssessment := {}
  refusal : Record ConsumerAssessment := {}
  obviousFailure : Record ConsumerAssessment := {}
  deriving Repr

def ConsumerDeadline.groundGuard (f : ConsumerDeadline) (g : ConsumerGround) : Guard :=
  let source := g.source
  let w := f.context
  .all [w.scope source, w.defect.statutory.setting true source,
    match g with
    | .overdue => f.late.guard g.condition [source] (·.qualifies w source)
    | .afterAttempt => f.manifestation.guard g.condition [source] (·.qualifies w source)
    | .severe => f.severe.guard g.condition [source] (·.qualifies w g source)
    | .properCureRefused => f.refusal.guard g.condition [source] (·.qualifies w g source)
    | .properCureObviouslyFails => f.obviousFailure.guard g.condition [source] (·.qualifies w g source)]

def consumerDeadlineExceptionRule (f : ConsumerDeadline) (g : ConsumerGround) (route : RemedyRoute) : Branch String :=
  let para := if route == .withdrawal then 1 else 2
  let source := if route == .withdrawal then consumerWithdrawSource else consumerDamagesSource
  branch s!"consumer-waiver-{para}-{g.number}" [source, g.source] (f.context.defect.subject ++ ", " ++ route.label)
    s!"Für den geprüften Verbrauchsgüterkauf ist die Fristsetzung nach § 475d Abs. {para} entbehrlich. Der einschlägige Grund steht in Abs. 1 Nr. {g.number}."
    (f.groundGuard g)

def ordinaryConsumerCureExceptionsDisplaced (w : WarrantyContext) (r : RemedyRoute) : Branch String :=
  let source := if r == .withdrawal then consumerWithdrawSource else consumerDisplacementSource
  branch "ordinary-cure-deadline-exceptions-displaced" [source] (w.defect.subject ++ ", " ++ r.label)
    s!"Für den bezeichneten Verbrauchsgüterkauf werden die zusätzlichen Fristgründe nach {r.generalProvision} und § 440 durch die besondere Prüfung nach § 475d verdrängt."
    (.all [w.defect.defectGuard source, w.defect.statutory.setting true source])

private def toWaiver (authority : WaiverAuthority) (f : DefectCase) (route : RemedyRoute) (guard : Guard) : RemedialPeriod :=
  let purpose := if route == .withdrawal then WaiverPurpose.withdrawalOrReduction else .damagesOrExpenses
  .derivedWaiver authority f.statutory.sale.id f.statutory.sale.thing f.defect f.reference f.statutory.sale.asOf purpose guard

def generalDeadlineFor (f : GeneralDeadline) (r : RemedyRoute) (ordinary : OrdinaryException) : RemedialPeriod :=
  toWaiver .ordinaryPurchase f.choices.context.defect r (.any [
    (ordinaryCureExceptionRule f.choices.context ordinary r).guard,
    f.groundGuard .bothRefused, f.groundGuard .failed, f.groundGuard .unreasonable])

def consumerDeadlineFor (f : ConsumerDeadline) (route : RemedyRoute) : RemedialPeriod :=
  toWaiver .consumerGoodsPurchase f.context.defect route
    (.any ([.overdue, .afterAttempt, .severe, .properCureRefused, .properCureObviouslyFails].map f.groundGuard))

private def dated (name : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let cal : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 m d, 0⟩
  ⟨⟨name, cal.tick?.getD 0, .yes⟩, cal, .yes⟩

private def bought := dated "Wirksamer Vertrag K" 8 3
private def asOf := (dated "Bewertung" 12 20).occurrence.atTime
private def riskReference := (dated "Gefahrübergang" 8 8).occurrence.atTime
private def record (event : α) : Record α := ⟨some event, .yes⟩
private def absent : Record α := { closed := .yes }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def warranty (consumer : Evidence) : WarrantyContext :=
  let sale : PurchaseObligationsAndLegalDefects.Sale := ⟨"K", "V", "B", "Kaufsache S", bought.occurrence, asOf, .yes, .no⟩
  let w : PurchaseDefectRemediesAndLimitation.StatutoryScope := ⟨sale, some bought, consumer, .yes⟩
  ⟨⟨w, "Undichte Naht", .material, riskReference, .external ⟨sale.id, sale.thing, "Undichte Naht", riskReference, .material, .yes⟩⟩, .yes⟩

private def standard := warranty .no
private def consumer := warranty .yes
private def matter := Matter.from standard.defect
private def chosen : Choice := ⟨matter, .repair, "B", "V", (dated "B wählt Nachbesserung" 8 15).occurrence, .yes⟩
private def assessment (kind : Kind) : Disproportionality := ⟨matter, kind, .yes, .yes, .yes, .yes⟩
private def refuseRepair : Refusal := ⟨assessment .repair, "V", "B", (dated "V verweigert Nachbesserung" 9 2).occurrence, .yes⟩
private def refuseReplacement : Refusal := ⟨assessment .replacement, "V", "B", (dated "V verweigert Nachlieferung" 9 4).occurrence, .yes⟩
private def unrestricted : CureChoices := ⟨standard, chosen, absent, absent⟩
private def oneRefusal : CureChoices := { unrestricted with repairRefusal := record refuseRepair }
private def bothRefusals : CureChoices := { oneRefusal with replacementRefusal := record refuseReplacement }
private def bothRefusalsBeforeChoice : CureChoices := { bothRefusals with
  choice := { chosen with lawfullyExercised := .no } }
private def unprovedReplacement : Disproportionality := { assessment .replacement with significanceOfThisDefectConsidered := .unknown }
private def deniedReplacement : Disproportionality := { assessment .replacement with incurredOnlyAtDisproportionateCosts := .no }
private def expenses : Expense := ⟨"Rechnung T-50", matter, .transport, some 5000, "Cent", .yes, .yes⟩
private def installed : Installation := ⟨matter, "B", "Gegenstand F", .fitted, (dated "B hat S in F eingebaut" 8 12).occurrence,
  .yes, .firstAppeared (dated "Mangel ist offenbar geworden" 8 13).occurrence .yes⟩
private def installedCosts : InstallationExpense := ⟨installed, { expenses with id := "Ausbau X", kind := .removal }, .yes⟩
private def afterDefect : Installation := { installed with
  apparent := .firstAppeared (dated "Frühes Offenbarwerden" 8 11).occurrence .yes }
private def attached : Installation := { installed with kind := .attached }
private def made : MakingAvailable := ⟨matter, "B", "V", .yes, some (dated "S zur Prüfung bereitgestellt" 8 22).occurrence, .yes⟩
private def supplied : ReplacementSupply := ⟨matter, "Mangelfreie Ersatzsache E", "V", "B",
  (dated "Ersatzsache E geliefert" 9 4).occurrence, .yes, .notRefurbished⟩
private def returnClaim : RestitutionRequest := ⟨matter, "B", "V", .yes, false⟩

private def firstRepair : Attempt := ⟨matter, (dated "Erster Nachbesserungsversuch" 9 7).occurrence, .repair, "V", "B", .yes, .yes⟩
private def secondRepair : Attempt := ⟨matter, (dated "Zweiter Nachbesserungsversuch" 9 16).occurrence, .repair, "V", "B", .yes, .yes⟩
private def remedial : GeneralDeadline := ⟨unrestricted, ⟨matter, .repair, .chosen, .yes⟩, [firstRepair, secondRepair], .yes, .no, absent, none⟩
private def oneTry : GeneralDeadline := { remedial with attempts := [firstRepair] }
private def switching : GeneralDeadline := { remedial with
  choices := oneRefusal
  owed := ⟨matter, .replacement, .otherAfterRefusal, .yes⟩ }
private def noOrdinary : OrdinaryException := ⟨matter, .no, .withdrawal⟩
private def ordinary : OrdinaryException := ⟨matter, .yes, .withdrawal⟩
private def wrongfulSecondRefusal : CureChoices := { oneRefusal with
  replacementRefusal := record { refuseReplacement with assessment := deniedReplacement } }
private def validOtherRemedy : GeneralDeadline := { switching with
  otherwiseFailed := record ⟨matter, .replacement, (dated "Geschuldete Nachlieferung fehlgeschlagen" 9 15).occurrence, .yes⟩ }
private def unfairOtherRemedy : GeneralDeadline := { switching with
  unreasonable := some ⟨matter, .replacement, "B", "Die konkret festgestellte weitere Belastung ist nach den Umständen unzumutbar", .yes⟩ }
private def postRepair : ManifestationAfterAttempt :=
  ⟨firstRepair, (dated "Gleicher Mangel zeigt sich erneut" 9 14).occurrence, .yes⟩
private def notice : Notice := ⟨matter, "B", "V", (dated "V über die Naht unterrichtet" 8 18).occurrence, .yes⟩
private def late : DelayedConsumerCure := ⟨notice, dated "Ablauf der konkret angemessenen Frist" 9 15, .yes, .yes⟩
private def consumerAssessment (g : ConsumerGround) : ConsumerAssessment :=
  ⟨matter, "V", g, (dated "Konkrete Umstände des Fristgrunds festgestellt" 9 28).occurrence, .yes⟩
private def consumerRemedy : ConsumerDeadline := ⟨consumer, absent, record postRepair, absent, absent, absent⟩
private def manifestationAfterOtherDefect : ManifestationAfterAttempt := { postRepair with
  attempt := { firstRepair with matter := { matter with defect := "Früherer anderer Mangel" } } }
private def consumerRemedyForAnotherDefect : ConsumerDeadline := { consumerRemedy with
  manifestation := record manifestationAfterOtherDefect }
private def consumerRemedyAssignmentMissing : ConsumerDeadline := { consumerRemedy with
  manifestation := record { manifestationAfterOtherDefect with pertainsToThisDefect := .unknown } }

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem choiceExpenseAndFittingCases :
    (cureChoiceRightRule standard .repair).supported = true ∧
    (cureChoiceRightRule standard .replacement).supported = true ∧
    (chosenCureRule standard chosen .repair).eventAt = some chosen.occurred.atTime ∧
    (chosenCureRule standard chosen .replacement).guard.established false = true ∧
    (necessaryCostsRule standard expenses).supported = true ∧
    (necessaryCostDutyRule standard { expenses with quantifiedAmount := none }).supported = true ∧
    isOpen (necessaryCostsRule standard { expenses with quantifiedAmount := none }) = true ∧
    (necessaryCostsRule standard installedCosts.expense).guard.established false = true ∧
    (installationExpenseRule standard installedCosts).supported = true ∧
    (installationExpenseDutyRule standard { installedCosts with expense := { installedCosts.expense with quantifiedAmount := none } }).supported = true ∧
    (installationExpenseRule standard { installedCosts with installation := attached }).supported = true ∧
    (installationExpenseRule standard { installedCosts with installation := afterDefect }).guard.established false = true ∧
    isOpen (installationExpenseRule standard { installedCosts with installation := { installed with apparent := .unknown } }) = true := by decide

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 8192 in
theorem independentRefusalAndActualReplacementCases :
    (mayRefuseChoiceRule standard chosen (assessment .repair)).supported = true ∧
    (remainingKindRule unrestricted).guard.established false = true ∧
    (remainingKindRule oneRefusal).eventAt = some refuseRepair.occurred.atTime ∧
    (mayAlsoRefuseOtherRule oneRefusal (assessment .replacement)).supported = true ∧
    (mayAlsoRefuseOtherRule oneRefusal deniedReplacement).guard.established false = true ∧
    isOpen (mayAlsoRefuseOtherRule oneRefusal unprovedReplacement) = true ∧
    (makeAvailableDutyRule standard).supported = true ∧
    isOpen (madeAvailableRule standard { made with event := none }) = true ∧
    (returnAfterReplacementRule standard supplied returnClaim).supported = true ∧
    (returnAfterReplacementRule standard { supplied with conformingAndForCure := .no } returnClaim).guard.established false = true ∧
    (sellerTakesBackRule standard supplied).eventAt = some supplied.delivery.atTime ∧
    (consumerNoUseValueRule consumer supplied).supported = true ∧
    (sellerTakesBackRule consumer { supplied with refurbished := .refurbished .no }).guard.established false = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem distinctAttemptsExceptionsAndIndependentRoutes :
    (ordinaryCureExceptionRule standard ordinary .withdrawal).supported = true ∧
    (ordinaryCureExceptionRule standard ordinary .damages).guard.established false = true ∧
    (generalDeadlineExceptionRule { switching with choices := bothRefusals } .bothRefused .withdrawal).supported = true ∧
    (generalDeadlineExceptionRule { switching with choices := bothRefusalsBeforeChoice } .bothRefused .withdrawal).supported = true ∧
    (generalDeadlineExceptionRule switching .bothRefused .withdrawal).guard.established false = true ∧
    (generalDeadlineExceptionRule { switching with choices := wrongfulSecondRefusal } .bothRefused .damages).guard.established false = true ∧
    (twoRepairsPresumptionRule remedial).supported = true ∧
    (twoRepairsPresumptionRule oneTry).guard.established false = true ∧
    (twoRepairsPresumptionRule { remedial with attempts := [firstRepair, firstRepair] }).guard.established false = true ∧
    (twoRepairsPresumptionRule { remedial with attempts := [firstRepair, { secondRepair with kind := .replacement }] }).guard.established false = true ∧
    isOpen (twoRepairsPresumptionRule { remedial with circumstancesDisplacePresumption := .unknown }) = true ∧
    (differingRepairCircumstancesRule { remedial with circumstancesDisplacePresumption := .yes }).supported = true ∧
    (generalDeadlineExceptionRule { remedial with circumstancesDisplacePresumption := .yes } .failed .withdrawal).guard.established false = true ∧
    (generalDeadlineExceptionRule validOtherRemedy .failed .withdrawal).supported = true ∧
    (generalDeadlineExceptionRule unfairOtherRemedy .unreasonable .damages).supported = true := by decide

private def underlined (w : WarrantyContext) (period : RemedialPeriod) : WithdrawalConditions :=
  ⟨w, .yes, .yes, .yes, .yes, .no, period⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem consumerExceptionsAndLinkToRemedyCases :
    (consumerDeadlineExceptionRule consumerRemedy .afterAttempt .withdrawal).supported = true ∧
    (consumerDeadlineExceptionRule consumerRemedy .afterAttempt .damages).supported = true ∧
    (consumerDeadlineExceptionRule consumerRemedyForAnotherDefect .afterAttempt .withdrawal).supported = true ∧
    isOpen (consumerDeadlineExceptionRule consumerRemedyAssignmentMissing .afterAttempt .withdrawal) = true ∧
    (consumerDeadlineExceptionRule { consumerRemedy with context := standard } .afterAttempt .withdrawal).guard.established false = true ∧
    (twoRepairsPresumptionRule { remedial with choices := { unrestricted with context := consumer } }).guard.established false = true ∧
    (consumerDeadlineExceptionRule { consumerRemedy with late := record late } .overdue .withdrawal).supported = true ∧
    (consumerDeadlineExceptionRule { consumerRemedy with severe := record (consumerAssessment .severe) } .severe .withdrawal).supported = true ∧
    (consumerDeadlineExceptionRule { consumerRemedy with refusal := record (consumerAssessment .properCureRefused) } .properCureRefused .damages).supported = true ∧
    (consumerDeadlineExceptionRule { consumerRemedy with obviousFailure := record (consumerAssessment .properCureObviouslyFails) } .properCureObviouslyFails .withdrawal).supported = true ∧
    (PurchaseDefectRemediesAndLimitation.withdrawalRouteConditionsRule (underlined consumer (consumerDeadlineFor consumerRemedy .withdrawal)) false).supported = true ∧
    (PurchaseDefectRemediesAndLimitation.withdrawalRouteConditionsRule (underlined consumer (consumerDeadlineFor consumerRemedy .damages)) false).guard.established false = true ∧
    (PurchaseDefectRemediesAndLimitation.withdrawalRouteConditionsRule (underlined standard (generalDeadlineFor remedial .withdrawal noOrdinary)) false).supported = true := by decide

set_option maxHeartbeats 2600000 in
theorem consumerDisplacementAppliesEvenWithOrdinaryDeadlineAssessment :
    (ordinaryConsumerCureExceptionsDisplaced consumer .withdrawal).supported ∧
    (ordinaryConsumerCureExceptionsDisplaced consumer .damages).supported ∧
    (ordinaryConsumerCureExceptionsDisplaced standard .damages).guard.established false ∧
    (ordinaryCureExceptionRule consumer ordinary .withdrawal).guard.established false ∧
    (RemedialPeriod.scope (.waivedUnder .ordinaryPurchase .damagesOrExpenses .yes) consumer.defect
      consumerDisplacementSource .damagesOrExpenses).established false ∧
    (RemedialPeriod.scope (.waivedUnder .consumerGoodsPurchase .damagesOrExpenses .yes) consumer.defect
      consumerDamagesSource .damagesOrExpenses).established := by decide

set_option maxHeartbeats 2100000 in
theorem refurbishedReplacementRequiresExactConsumerRequest :
    (consumerMayReceiveRefurbishedReplacement consumer { supplied with refurbished := .refurbished .yes }).supported ∧
    (consumerMayReceiveRefurbishedReplacement consumer { supplied with refurbished := .refurbished .no }).guard.established false ∧
    isOpen (consumerMayReceiveRefurbishedReplacement consumer { supplied with refurbished := .refurbished .unknown }) ∧
    (consumerMayReceiveRefurbishedReplacement standard { supplied with refurbished := .refurbished .yes }).guard.established false := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"NE-" ++ id, description, findings, some asOf, [], issues⟩

private def fulfilmentCases : List PackageCase := [
  demo "KAEUFERWAHL" "Seine Kaufsache hat bei Gefahrübergang den bezeichneten Mangel. Der Käufer übt sodann gegenüber dem Verkäufer die Wahl der Nachbesserung aus."
    [cureChoiceRightRule standard .repair, cureChoiceRightRule standard .replacement, chosenCureRule standard chosen .repair,
      chosenCureRule standard chosen .replacement],
  demo "NOTWENDIGE-TRANSPORTKOSTEN" "Der für die Nacherfüllung erforderliche Transport kostet 5000 Cent. Beleg und rechtliche Erforderlichkeit betreffen dieselbe Sache."
    [necessaryCostsRule standard expenses],
  demo "KOSTENHOEHE-OFFEN" "Der Transport ist der Nacherfüllung zugeordnet. Die Höhe der relevanten Kosten ist noch offen."
    [necessaryCostDutyRule standard { expenses with quantifiedAmount := none },
      necessaryCostsRule standard { expenses with quantifiedAmount := none }],
  demo "EINBAU-VOR-OFFENBARWERDEN" "Der Käufer baut die Sache ihrem Zweck entsprechend in eine andere Sache ein. Der Mangel wird am Folgetag offenbar. Die erforderlichen Entfernungskosten sind bestimmt."
    [installationExpenseRule standard installedCosts],
  demo "ANBRINGEN-VOR-OFFENBARWERDEN" "Die Sache wird entsprechend ihrer Art und ihrem Zweck angebracht, bevor der Mangel offenbar wird. Die notwendigen Kosten für das erneute Anbringen sind konkret festgestellt."
    [installationExpenseRule standard { installedCosts with
        installation := attached
        expense := { installedCosts.expense with kind := .fittingOrAttachment } }],
  demo "EINBAU-NACH-OFFENBARWERDEN" "Derselbe Mangel wurde bereits vor dem Einbau rechtlich offenbar."
    [installationExpenseRule standard { installedCosts with installation := afterDefect }],
  demo "EINBAU-MANGELZEIT-OFFEN" "Für Einbau und Aufwand liegt ein Beleg vor. Ob der Mangel bereits offenbar war, ist ungeklärt."
    [installationExpenseRule standard { installedCosts with installation := { installed with apparent := .unknown } }],
  demo "EINBAU-FREMDER-GEGENSTAND" "Der Gutachtensbefund wurde versehentlich einer anderen Kaufsache zugeordnet."
    [installationExpenseRule standard { installedCosts with installation := { installed with matter := { matter with thing := "Andere Sache S2" } } }],
  demo "AUSBAUKOSTEN-HOEHE-OFFEN" "Der Ausbau für die Nacherfüllung wurde als notwendig festgestellt. Die Höhe ist noch nicht rechtlich bestimmt."
    [installationExpenseDutyRule standard { installedCosts with expense := { installedCosts.expense with quantifiedAmount := none } },
      installationExpenseRule standard { installedCosts with expense := { installedCosts.expense with quantifiedAmount := none } }],
  demo "UNVERHAELTNISMAESSIGE-REPARATUR" "Der Käufer hat Nachbesserung gewählt. Der Verkäufer legt eine konkret zugeordnete und vollständig abgewogene Unverhältnismäßigkeit dar und verweigert diese Art wirksam."
    [costFactorsRule standard (assessment .repair) .repair, mayRefuseChoiceRule standard chosen (assessment .repair), refusedChoiceRule oneRefusal],
  demo "VERWEIGERUNGSRECHT-NICHT-AUSGEUEBT" "Die Kostenbeurteilung könnte die Verweigerung tragen. Der Verkäufer hat nach der vollständigen Fallakte diese Art bislang nicht verweigert."
    [mayRefuseChoiceRule standard chosen (assessment .repair), refusedChoiceRule unrestricted, remainingKindRule unrestricted],
  demo "ANDERE-ART-NACH-VERWEIGERUNG" "Der Verkäufer hat die gewählte Nachbesserung wirksam wegen unverhältnismäßiger Kosten verweigert. Die andere Art wird gesondert beurteilt."
    [remainingKindRule oneRefusal],
  demo "ANDERE-ART-EIGENE-KOSTENVERWEIGERUNG" "Auch die konkret verbliebene Nachlieferung ist nach eigener Abwägung unverhältnismäßig."
    [mayAlsoRefuseOtherRule oneRefusal (assessment .replacement)],
  demo "ANDERE-ART-VERWEIGERUNG-NICHT-BERECHTIGT" "Die verbleibende Nachlieferung ist nach eigener Kostenprüfung verhältnismäßig."
    [mayAlsoRefuseOtherRule oneRefusal deniedReplacement],
  demo "ANDERE-ART-ABWAEGUNG-OFFEN" "Ein Faktor der erforderlichen Abwägung zur noch geschuldeten Nachlieferung fehlt."
    [costFactorsRule standard unprovedReplacement .replacement, mayAlsoRefuseOtherRule oneRefusal unprovedReplacement],
  demo "BEREITSTELLEN-PFLICHT-UND-TATSACHE" "Der Käufer hat die Sache für die Nachbesserung auf rechtlich ausreichende Weise bereitgestellt."
    [makeAvailableDutyRule standard, madeAvailableRule standard made],
  demo "BEREITSTELLEN-TATSAECHLICHE-ERFUELLUNG-OFFEN" "Die Pflicht zur Bereitstellung besteht. Der Fall enthält keinen sicheren Beleg, dass der Käufer sie erfüllt hat."
    [makeAvailableDutyRule standard, madeAvailableRule standard { made with event := none }],
  demo "NACHLIEFERUNG-RUECKGEWAEHR-UND-KOSTEN" "Der Verkäufer hat für genau den Mangel eine mangelfreie Ersatzsache geliefert. Die Sache selbst ist zurückzugewähren. Die Rücknahmekosten treffen den Verkäufer."
    [returnAfterReplacementRule standard supplied returnClaim, sellerTakesBackRule standard supplied],
  demo "MANGELHAFTER-ERSATZ" "Die gelieferte Ersatzsache war nach ausdrücklicher Feststellung im geprüften Umfang nicht mangelfrei."
    [returnAfterReplacementRule standard { supplied with conformingAndForCure := .no } returnClaim,
      sellerTakesBackRule standard { supplied with conformingAndForCure := .no }],
  demo "VERBRAUCHER-KEIN-NUTZUNGSERSATZ" "Nach einer ordnungsgemäßen Nachlieferung im Verbrauchsgüterkauf prüft der Fall sowohl die Sachrückgabe als auch die nur mögliche Nutzungsfrage."
    [returnAfterReplacementRule consumer supplied returnClaim, consumerNoUseValueRule consumer supplied],
  demo "VERBRAUCHER-UEBERHOLT-AUF-VERLANGEN" "Der Verbraucher hat die konkret überholte Ersatzsache ausdrücklich verlangt."
    [consumerMayReceiveRefurbishedReplacement consumer { supplied with refurbished := .refurbished .yes },
      returnAfterReplacementRule consumer { supplied with refurbished := .refurbished .yes } returnClaim],
  demo "VERBRAUCHER-UEBERHOLT-UNAUFGEFORDERT" "Der Verbraucher hat eine überholte Ersatzsache ausdrücklich nicht verlangt."
    [consumerMayReceiveRefurbishedReplacement consumer { supplied with refurbished := .refurbished .no },
      returnAfterReplacementRule consumer { supplied with refurbished := .refurbished .no } returnClaim]]

private def ordinaryCases : List PackageCase := [
  demo "SELBSTAENDIGE-FRISTAUSNAHME-323" "Im allgemeinen Kaufrecht ist die konkret passende Fristausnahme für Rücktritt aus § 323 Abs. 2 belegt. Derselbe Beleg gehört nicht zum Schadensersatzweg."
    [ordinaryCureExceptionRule standard ordinary .withdrawal, ordinaryCureExceptionRule standard ordinary .damages],
  demo "SELBSTAENDIGE-FRISTAUSNAHME-281" "Die konkret bezeichnete gesonderte Ausnahme nach § 281 Abs. 2 ist für Schadensersatz statt Leistung festgestellt."
    [ordinaryCureExceptionRule standard { ordinary with route := .damages } .damages],
  demo "BEIDE-ARTEN-WIRKSAM-VERWEIGERT" "Der Verkäufer hat Nachbesserung und Nachlieferung nach § 439 Abs. 4 einzeln wirksam verweigert."
    [generalDeadlineExceptionRule { switching with choices := bothRefusals } .bothRefused .withdrawal],
  demo "BEIDE-ARTEN-VERWEIGERT-KEINE-GESONDERTE-WAHL" "Für beide Arten ist die wirksame Verweigerung nach § 439 Abs. 4 ausdrücklich festgestellt. Eine gesonderte Käuferwahl wurde im Fall nicht ausgeübt."
    [generalDeadlineExceptionRule { switching with choices := bothRefusalsBeforeChoice } .bothRefused .withdrawal],
  demo "EINE-ART-WIRKSAM-VERWEIGERT" "Die wirksame Verweigerung erfasst ausschließlich Nachbesserung. Der zweite Weg ist nicht verweigert."
    [generalDeadlineExceptionRule switching .bothRefused .withdrawal],
  demo "ZWEITE-ART-ZU-UNRECHT-VERWEIGERT" "Der Verkäufer hat beide Arten abgelehnt. Die Voraussetzungen für die wirksame Ablehnung der Nachlieferung liegen ausdrücklich nicht vor."
    [generalDeadlineExceptionRule { switching with choices := wrongfulSecondRefusal } .bothRefused .damages],
  demo "ZWEI-GESCHEITERTE-NACHBESSERUNGEN" "Derselbe Verkäufer repariert dieselbe Sache im Rahmen derselben Nacherfüllung zweimal erfolglos. Ein besonderer Gegengrund ist ausgeschlossen."
    [twoRepairsPresumptionRule remedial, generalDeadlineExceptionRule remedial .failed .withdrawal,
      PurchaseDefectRemediesAndLimitation.withdrawalRouteConditionsRule (underlined standard (generalDeadlineFor remedial .withdrawal noOrdinary)) false],
  demo "EINE-GESCHEITERTE-NACHBESSERUNG" "Ein einziger Versuch ist nach der vollständigen Fallakte gescheitert. Ein eigenständiges Fehlschlagen ist rechtlich ausgeschlossen."
    [twoRepairsPresumptionRule oneTry, generalDeadlineExceptionRule oneTry .failed .withdrawal],
  demo "VERDOPPELTE-VERSUCHSAKTE" "Zwei identische Kopien desselben Versuchs liegen vor. Die Fallakte bestätigt keinen weiteren Versuch."
    [twoRepairsPresumptionRule { remedial with attempts := [firstRepair, firstRepair] }],
  demo "GEGENUMSTAENDE-VERDRAENGEN-VERMUTUNG" "Ein aus Art der Sache oder des Mangels beziehungsweise aus den weiteren Umständen rechtlich maßgeblicher Gegengrund ist genau für diesen Fall belegt."
    [differingRepairCircumstancesRule { remedial with circumstancesDisplacePresumption := .yes },
      twoRepairsPresumptionRule { remedial with circumstancesDisplacePresumption := .yes }],
  demo "GEGENUMSTAENDE-OFFEN" "Zwei Nachbesserungen sind gescheitert. Ob gesetzlich beachtliche besondere Umstände die gewöhnliche Vermutung verdrängen, bleibt offen."
    [twoRepairsPresumptionRule { remedial with circumstancesDisplacePresumption := .unknown }],
  demo "GESCHULDETE-NACHLIEFERUNG-FEHLGESCHLAGEN" "Die wirksam verbliebene Nachlieferung ist nach eigenständiger rechtlicher Beurteilung fehlgeschlagen."
    [generalDeadlineExceptionRule validOtherRemedy .failed .withdrawal],
  demo "UNZUMUTBARE-VERBLEIBENDE-ART" "Die verbleibende Art wäre dem Käufer wegen der ausdrücklich belegten besonderen Umstände unzumutbar."
    [generalDeadlineExceptionRule unfairOtherRemedy .unreasonable .damages],
  demo "UNZUMUTBARKEIT-OFFEN" "Die Nachlieferung ist die verbleibende Art. Ihr tatsächlicher und rechtlicher Zumutbarkeitsbefund fehlt."
    [generalDeadlineExceptionRule switching .unreasonable .damages]]

private def consumerCases : List PackageCase := [
  demo "VERBRAUCHER-EIN-VERSUCH-MANGEL-ERNEUT" "Der Mangel zeigt sich nach dem ersten tatsächlich versuchten Nachbessern. Der Kauf ist für genau diese Komponente ein Verbrauchsgüterkauf."
    [consumerDeadlineExceptionRule consumerRemedy .afterAttempt .withdrawal, consumerDeadlineExceptionRule consumerRemedy .afterAttempt .damages,
      twoRepairsPresumptionRule { remedial with choices := { unrestricted with context := consumer } },
      ordinaryConsumerCureExceptionsDisplaced consumer .withdrawal,
      PurchaseDefectRemediesAndLimitation.withdrawalRouteConditionsRule (underlined consumer (consumerDeadlineFor consumerRemedy .withdrawal)) false],
  demo "VERBRAUCHER-ANGEMESSENE-FRIST" "Der Verbraucher hat den Verkäufer über denselben Mangel unterrichtet. Der Verkäufer hat bis zum zugeordneten Ende der angemessenen Frist nicht ordnungsgemäß nacherfüllt."
    [consumerDeadlineExceptionRule { consumerRemedy with late := record late } .overdue .withdrawal],
  demo "VERBRAUCHER-ANDERER-MANGEL-RECHTLICH-ZUGEORDNET" "Der Versuch bezog sich auf einen früheren anderen Mangel derselben Ware. Der jetzt auftretende Mangel ist im Verhältnis zu diesem Versuch für den konkreten Verbraucherrechtsbehelf rechtlich beurteilt."
    [consumerDeadlineExceptionRule consumerRemedyForAnotherDefect .afterAttempt .withdrawal],
  demo "VERBRAUCHER-FRIST-FALSCHER-EMPFAENGER" "Die Unterrichtung wurde der rechtlich unbeteiligten Person X zugeordnet."
    [consumerDeadlineExceptionRule { consumerRemedy with late := record { late with notice := { notice with receivedBy := "X" } } } .overdue .withdrawal],
  demo "VERBRAUCHER-SCHWERWIEGENDER-MANGEL" "Für genau den Mangel ist der Schweregrad für ein sofortiges gesetzliches Lösungsrecht festgestellt."
    [consumerDeadlineExceptionRule { consumerRemedy with severe := record (consumerAssessment .severe) } .severe .withdrawal],
  demo "VERBRAUCHER-ORDNUNGSGEMAESS-VERWEIGERT" "Der tatsächliche Verweigerungsakt betrifft die ordnungsgemäß geschuldete Nacherfüllung im Verbrauchsgüterkauf."
    [consumerDeadlineExceptionRule { consumerRemedy with refusal := record (consumerAssessment .properCureRefused) } .properCureRefused .damages],
  demo "VERBRAUCHER-OFFENSICHTLICHE-NICHTERFUELLUNG" "Die konkrete Sachlage belegt, dass der Verkäufer offensichtlich nicht ordnungsgemäß nacherfüllen wird."
    [consumerDeadlineExceptionRule { consumerRemedy with obviousFailure := record (consumerAssessment .properCureObviouslyFails) } .properCureObviouslyFails .withdrawal],
  demo "VERBRAUCHERFRISTWERK-FREMDER-KAUF" "Beim inhaltlich gleichen Prüfauftrag ist der geprüfte Kauf kein Verbrauchsgüterkauf."
    [consumerDeadlineExceptionRule { consumerRemedy with context := standard } .afterAttempt .withdrawal,
      ordinaryConsumerCureExceptionsDisplaced standard .damages],
  demo "VERBRAUCHER-VERDRAENGT-ALLGEMEINE-FRISTAUSNAHMEN" "Im Verbrauchsgüterkauf gilt für die Schadensersatzfrist § 475d, auch wenn Angaben zu einem allgemeinen gesetzlichen Ausnahmegrund vorliegen."
    [ordinaryConsumerCureExceptionsDisplaced consumer .damages,
      ordinaryCureExceptionRule consumer { ordinary with route := .damages } .damages]]

def package : Package := {
  id := "purchase-cure-and-deadlines"
  title := "Nacherfüllung und Ausnahmen von der Fristsetzung (§§ 439–440 BGB)"
  cases := fulfilmentCases ++ ordinaryCases ++ consumerCases
}

end GermanLegalLean.BGB.PurchaseCureAndDeadlines
