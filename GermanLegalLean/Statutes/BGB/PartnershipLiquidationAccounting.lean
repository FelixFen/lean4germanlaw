import GermanLegalLean.Statutes.BGB.PartnershipLiquidationOperations
import GermanLegalLean.Statutes.BGB.PartnershipMemberContributions

namespace GermanLegalLean.BGB.PartnershipLiquidationAccounting

open PartnershipFormationAndSeat (Company distinctPeople)
open PartnershipLiquidationBasis (WindingUp ChapterReview LiquidationTopic)
open PartnershipLiquidationOperations (SettlementStage)
open PaidBusinessManagement (chronology fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev creditorPrioritySource := "bgb.736d.4.1.creditors-are-satisfied-first"
abbrev reserveNotDueSource := "bgb.736d.4.2.reserve-for-obligation-not-yet-due"
abbrev reserveDisputedSource := "bgb.736d.4.2.reserve-for-legally-disputed-obligation"
abbrev reimbursementSource := "bgb.736d.5.1.refund-performed-contributions-after-creditors"
abbrev inKindValueSource := "bgb.736d.5.2.nonmoney-contribution-valued-at-contribution"
abbrev servicesSource := "bgb.736d.5.3.service-contributions-in-doubt-not-reimbursed"
abbrev loanOfUseSource := "bgb.736d.5.3.use-of-object-contributions-in-doubt-not-reimbursed"
abbrev surplusSource := "bgb.736d.6.1.distribute-surplus-by-profit-and-loss-ratios"
abbrev deficitSource := "bgb.737.0.1.members-cover-deficit-by-profit-and-loss-ratios"
abbrev uncoveredSource := "bgb.737.0.2.others-cover-an-uncollectible-share-in-the-same-ratios"

inductive CreditorTreatment where | satisfy | holdNotDue | holdDisputed | holdNotDueAndDisputed | unknown | disputedAssessment
  deriving BEq, Repr

def CreditorTreatment.source : CreditorTreatment → String
  | .holdNotDue | .holdNotDueAndDisputed => reserveNotDueSource
  | .holdDisputed => reserveDisputedSource
  | _ => creditorPrioritySource

structure CreditorPosition where
  stage : SettlementStage
  debt : String
  creditor : String
  assessed : Occurrence
  treatment : CreditorTreatment
  remainingCents : Datum Nat
  legallyRankedAsCreditorPosition : Evidence := .unknown
  treatmentActuallyApplies : Evidence := .unknown
  deriving Repr

def CreditorPosition.assigned (d : CreditorPosition) (c : Company) (stage : SettlementStage) : Guard :=
  let s := d.treatment.source
  .all [
    .check "Gesellschaftsverband, konkret zugeordnete Verbindlichkeit und Gläubiger sind individuell bestimmt"
      (d.stage.matches c stage.trigger stage.evaluated && !d.debt.isEmpty && !d.creditor.isEmpty && !d.assessed.name.isEmpty),
    d.assessed.observed stage.evaluated "Die konkrete Gläubigerposition wurde zum maßgeblichen Rechnungsstand ermittelt" [s],
    chronology s [c.formation.founded,stage.trigger,d.assessed],
    fact s "Diese Position hat nach individueller rechtlicher Prüfung den Rang einer vorweg zu berichtigenden oder zu sichernden Verbindlichkeit"
      d.legallyRankedAsCreditorPosition,
    match d.treatment with
    | .unknown => gap s "Konkrete Forderung ist als laufend zu befriedigen, noch nicht fällig oder streitig einzuordnen"
    | .disputedAssessment => fact s "Rechtliche Behandlung genau dieser Gläubigerposition ist streitig" .disputed
    | .satisfy => fact s "Genau diese Position ist als zu befriedigende Verbindlichkeit rechtlich eingeordnet" d.treatmentActuallyApplies
    | .holdNotDue => fact s "Gerade diese Verbindlichkeit ist noch nicht fällig" d.treatmentActuallyApplies
    | .holdDisputed => fact s "Gerade diese Verbindlichkeit ist streitig, sodass zunächst ein Betrag zurückzubehalten ist" d.treatmentActuallyApplies
    | .holdNotDueAndDisputed => fact s "Genau diese Verbindlichkeit ist zugleich noch nicht fällig und streitig; derselbe Betrag wird einmal zurückgestellt"
        d.treatmentActuallyApplies]

def CreditorPosition.withRequired (d : CreditorPosition) (c : Company) (stage : SettlementStage) (next : Nat → Guard) : Guard := .all [
  d.assigned c stage,
  d.remainingCents.checked "Individuell noch zu zahlender oder in den angesetzten Ressourcen enthaltener zurückzubehaltender Betrag"
    [d.treatment.source] next]

def CreditorPosition.hasPriorityTreatment (d : CreditorPosition) (c : Company) (stage : SettlementStage) (expected : CreditorTreatment)
    (amount : Nat → Guard) : Guard :=
  if d.treatment == .unknown || d.treatment == .disputedAssessment then d.assigned c stage
  else .all [
    .check "Konkrete Verbindlichkeit gehört zu der behaupteten Behandlungsart"
      (d.treatment == expected || (d.treatment == .holdNotDueAndDisputed && (expected == .holdNotDue || expected == .holdDisputed))),
    d.withRequired c stage (fun cents => .all [.check "Ein positiver offener oder zu sichernder Betrag ist belegt" (cents > 0),amount cents])]

def CreditorPosition.ordinaryPriority (d : CreditorPosition) (c : Company) (w : WindingUp) (rule : ChapterReview)
    (expected : CreditorTreatment) (amount : Nat → Guard) : Guard := .all [
  rule.statutoryFor c w .creditorSatisfaction,d.hasPriorityTreatment c (SettlementStage.ofLiquidation w c) expected amount]

inductive ContributionValue where
  | cash (paidCents : Datum Nat)
  | asset (valueAtActualContribution : Datum Nat)
  | services (agreedSpecialPayment : Datum (Option Nat))
  | useOfObject (agreedSpecialPayment : Datum (Option Nat))
  deriving Repr

def ContributionValue.source : ContributionValue → String
  | .cash _ => reimbursementSource
  | .asset _ => inKindValueSource
  | .services _ => servicesSource
  | .useOfObject _ => loanOfUseSource

def ContributionValue.withOriginalValue (r : ContributionValue) (next : Nat → Guard) : Guard :=
  match r with
  | .cash n => n.checked "Als Beitrag tatsächlich geleisteter Geldbetrag" [reimbursementSource] next
  | .asset n => n.checked "Wert des tatsächlich eingebrachten Gegenstands im damaligen Einbringungszeitpunkt" [inKindValueSource] next
  | .services a | .useOfObject a => a.checked "Wirksame gesonderte Wertabrede oder ausdrücklich geklärtes Fehlen einer solchen Abrede" [r.source] fun
      | none => next 0
      | some amount => next amount

structure ContributionPosition where
  stage : SettlementStage
  position : String
  partner : String
  given : Occurrence
  value : ContributionValue
  alreadyRefundedCents : Datum Nat
  qualifyingActualContribution : Evidence := .unknown
  valueAssessmentExactlyForThisContribution : Evidence := .unknown
  deriving Repr

def ContributionPosition.assigned (r : ContributionPosition) (c : Company) (s : SettlementStage) : Guard :=
  let source := r.value.source
  .all [
    .check "Tatsächlich geleisteter Beitrag ist genau dieser Abwicklung und dem einzelnen Gesellschafter zugeordnet"
      (r.stage.matches c s.trigger s.evaluated && !r.position.isEmpty && !r.partner.isEmpty && !r.given.name.isEmpty),
    r.given.observed s.evaluated "Tatsächlich erbrachter Beitrag des konkreten Gesellschafters" [source],
    chronology source [c.formation.founded,s.trigger,r.given],
    fact source "Dieser individuell zugeordnete Vorgang war ein nachweislich tatsächlich geleisteter Beitrag und ist hier zu berücksichtigen"
      r.qualifyingActualContribution]

def ContributionPosition.withBalance (r : ContributionPosition) (c : Company) (s : SettlementStage) (next : Nat → Guard) : Guard :=
  let source := r.value.source
  .all [r.assigned c s,
    fact source "Die konkrete Bewertung und alle erfassten früheren Rückerstattungen sind genau diesem Beitrag zugeordnet"
      r.valueAssessmentExactlyForThisContribution,
    r.value.withOriginalValue fun initial =>
      r.alreadyRefundedCents.checked "Der konkrete Rückerstattungsbetrag für genau diese Position, der bereits gezahlt wurde" [source] fun paid =>
        if paid > initial then fact source "Ausgewiesene Rückzahlung übersteigt den festgestellten ursprünglichen Wert derselben Position" .disputed
        else next (initial - paid)]

structure CreditorStageClosed where
  stage : SettlementStage
  completion : Occurrence
  currentlyEnoughAssetsAfterSatisfaction : Evidence := .unknown
  actualTrackAllCreditorsSatisfiedOrReserved : Evidence := .unknown
  deriving Repr

def ContributionPosition.withReimbursement (r : ContributionPosition) (e : CreditorStageClosed) (c : Company) (s : SettlementStage)
    (next : Nat → Guard) : Guard := .all [
  .check "Gläubigerbefund gehört genau zu der beurteilten Abwicklungsrechnung"
    (e.stage.matches c s.trigger s.evaluated && !e.completion.name.isEmpty),
  e.completion.observed s.evaluated "Befriedigung beziehungsweise Rückstellung der Vorrangpositionen ist vor der Rückerstattung tatsächlich abgeschlossen" [reimbursementSource],
  chronology reimbursementSource [c.formation.founded,s.trigger,e.completion,r.given],
  fact reimbursementSource "Die geprüften vorrangigen Verbindlichkeiten sind berichtigungs- oder rückstellungsbezogen abgedeckt" e.actualTrackAllCreditorsSatisfiedOrReserved,
  fact reimbursementSource "Im nach den Vorrangpositionen verbliebenen Bestand ist für genau diese Rückerstattung ausreichendes Vermögen belegt" e.currentlyEnoughAssetsAfterSatisfaction,
  r.withBalance c s (fun amount => .all [.check "Der noch offene Rückerstattungsbetrag ist positiv" (amount > 0),next amount])]

def ContributionPosition.ordinaryReimbursement (r : ContributionPosition) (e : CreditorStageClosed) (c : Company) (w : WindingUp)
    (review : ChapterReview) (next : Nat → Guard) : Guard := .all [
  review.statutoryFor c w .reimbursement,r.withReimbursement e c (SettlementStage.ofLiquidation w c) next]

def ContributionPosition.noRefundByDefault (r : ContributionPosition) (c : Company) (s : SettlementStage) : Guard :=
  match r.value with
  | .services agreement | .useOfObject agreement => .all [r.assigned c s,
    agreement.checked "Vollständig geprüfter Vertrag für genau diesen Dienst- oder Nutzungsbeitrag" [r.value.source] fun
      | none => .top
      | some _ => .bottom]
  | _ => .check "Die Sonderregel betrifft einen tatsächlich geleisteten Dienst- oder Nutzungsbeitrag" false

structure ClosingBalance where
  resources : Nat
  creditorPriorityTotal : Nat
  reimbursementTotal : Nat
  deriving Repr

def ClosingBalance.required (r : ClosingBalance) : Nat := r.creditorPriorityTotal + r.reimbursementTotal

def ClosingBalance.surplus (r : ClosingBalance) : Nat := r.resources - r.required

def ClosingBalance.deficit (r : ClosingBalance) : Nat := r.required - r.resources

structure Ledger where
  stage : SettlementStage
  id : String
  remainingPoolBeforeListedAllocations : Datum Nat
  liabilities : List CreditorPosition
  contributions : List ContributionPosition
  allRelevantPositionsIncluded : Evidence := .unknown
  quantitiesComparableAndCountedOnce : Evidence := .unknown
  deriving Repr

private def withSum {α : Type} (read : α → (Nat → Guard) → Guard) : List α → (Nat → Guard) → Guard
  | [],next => next 0
  | first :: rest,next => read first (fun a => withSum read rest (fun b => next (a + b)))

def Ledger.withBalance (r : Ledger) (c : Company) (stage : SettlementStage) (source : String) (next : ClosingBalance → Guard) : Guard :=
  let dates := chronology source (c.formation.founded :: stage.trigger ::
    (r.liabilities.filter (fun item => item.stage.matches c stage.trigger stage.evaluated)).map (·.assessed) ++
    (r.contributions.filter (fun item => item.stage.matches c stage.trigger stage.evaluated)).map (·.given))
  if !dates.established then dates
  else .all [
    .check "Eindeutige Bilanz für die konkret beurteilte Abwicklung ohne doppelt geführte Verbindlichkeit oder Rückerstattungsposition"
      (r.stage.matches c stage.trigger stage.evaluated && !r.id.isEmpty && distinctPeople (r.liabilities.map (·.debt)) &&
        distinctPeople (r.contributions.map (·.position)) && stage.evaluated ≤ c.formation.asOf),
    (if r.allRelevantPositionsIncluded == .no then gap source "Für eine abschließende Rechnung sind weitere rechtlich erhebliche Positionen zu bestimmen"
     else fact source "Alle bis zur Prüfung rechtlich erheblichen Positionen der konkreten Schlussrechnung sind erfasst" r.allRelevantPositionsIncluded),
    fact source "Ressourcen und Verpflichtungen sind auf derselben Basis ermittelt; Zahlungen und Rückstellungen werden nur einmal gezählt"
      r.quantitiesComparableAndCountedOnce,
    r.remainingPoolBeforeListedAllocations.checked "Für die ausgewiesenen Verpflichtungen noch verfügbarer Geldbestand einschließlich derselben ausgewiesenen Rückstellungen" [source] fun money =>
      withSum (fun d use => d.withRequired c stage use) r.liabilities fun creditors =>
      withSum (fun a use => a.withBalance c stage use) r.contributions fun refunds =>
      next ⟨money,creditors,refunds⟩]

def Ledger.withSurplus (r : Ledger) (c : Company) (s : SettlementStage) (next : Nat → Guard) : Guard :=
  r.withBalance c s surplusSource fun balance => .all [
    .check "Nach Berichtigung der Verbindlichkeiten und Rückerstattung der Beiträge bleibt ein positiver Betrag übrig" (balance.surplus > 0),
    next balance.surplus]

def Ledger.withDeficit (r : Ledger) (c : Company) (s : SettlementStage) (next : Nat → Guard) : Guard :=
  r.withBalance c s deficitSource fun balance => .all [
    .check "Die erfassten Ressourcen reichen für die Verbindlichkeiten und Beitragsrückerstattungen nicht aus" (balance.deficit > 0),
    next balance.deficit]

structure ShareWeight where
  participant : String
  weight : Rat
  deriving Repr

structure AllocationWeights where
  stage : SettlementStage
  ledger : String
  shares : List ShareWeight
  coversEveryLegallyInvolvedPartner : Evidence := .unknown
  weightsPreciselyReflectApplicableProfitAndLossRatios : Evidence := .unknown
  deriving Repr

def AllocationWeights.total (r : AllocationWeights) : Rat := r.shares.foldl (fun sum row => sum + row.weight) 0

def AllocationWeights.assigned (r : AllocationWeights) (c : Company) (s : SettlementStage) (ledger : Ledger) (source : String) : Guard := .all [
  .check "Gewinn- und Verlustanteile gehören zu genau dieser vollständig bezeichneten Schlussrechnung und sind rechnerisch zulässig"
    (r.stage.matches c s.trigger s.evaluated && r.ledger == ledger.id && distinctPeople (r.shares.map (·.participant)) &&
      r.shares.all (fun x => x.weight ≥ 0) && r.total > 0),
  fact source "Alle rechtlich zur Verteilung oder zum Fehlbetragsausgleich beteiligten Gesellschafter sind berücksichtigt"
    r.coversEveryLegallyInvolvedPartner,
  fact source "Die eingegebenen Gewichte entsprechen gerade den rechtlich maßgeblichen Gewinn- und Verlustanteilen"
    r.weightsPreciselyReflectApplicableProfitAndLossRatios]

def AllocationWeights.withShare (r : AllocationWeights) (person : String) (amount : Nat) (source : String) (next : Rat → Guard) : Guard :=
  match r.shares.find? (fun row => row.participant == person) with
  | none => gap source "Der individuelle Gewinn- und Verlustanteil des konkret bezeichneten Beteiligten ist zu ermitteln"
  | some row => next (mkRat (Int.ofNat amount) 1 * row.weight / r.total)

structure DistributionReady where
  stage : SettlementStage
  ledger : String
  completedAllocations : Occurrence
  priorityLiabilitiesWereActuallyPaidOrProtected : Evidence := .unknown
  contributionsWereActuallyPaidBackWhenDue : Evidence := .unknown
  deriving Repr

def DistributionReady.afterPriorSteps (a : DistributionReady) (r : Ledger) (c : Company) (s : SettlementStage) : Guard := .all [
  .check "Die tatsächlich abgeschlossenen vorherigen Schritte betreffen genau dieselbe Schlussrechnung"
    (a.stage.matches c s.trigger s.evaluated && a.ledger == r.id && !a.completedAllocations.name.isEmpty),
  a.completedAllocations.observed s.evaluated "Befriedigung, Rückstellungen und erforderliche Rückerstattungen sind bereits vorgenommen" [surplusSource],
  chronology surplusSource (c.formation.founded :: s.trigger :: a.completedAllocations ::
    (r.liabilities.filter (fun item => item.stage.matches c s.trigger s.evaluated)).map (·.assessed) ++
    (r.contributions.filter (fun item => item.stage.matches c s.trigger s.evaluated)).map (·.given)),
  fact surplusSource "Die vorrangigen Verbindlichkeiten sind im konkreten Fall getilgt oder ordnungsgemäß geschützt"
    a.priorityLiabilitiesWereActuallyPaidOrProtected,
  fact surplusSource "Die aus dem verbleibenden Gesellschaftsvermögen geschuldeten Beiträge sind bereits tatsächlich rückerstattet"
    a.contributionsWereActuallyPaidBackWhenDue]

def Ledger.ordinarySurplus (r : Ledger) (ready : DistributionReady) (weights : AllocationWeights) (c : Company) (w : WindingUp) (rules : ChapterReview)
    (person : String) (next : Rat → Guard) : Guard :=
  let s := SettlementStage.ofLiquidation w c
  .all [rules.statutoryFor c w .surplus,ready.afterPriorSteps r c s,weights.assigned c s r surplusSource,
    r.withSurplus c s (fun amount => weights.withShare person amount surplusSource next)]

def Ledger.ordinaryDeficit (r : Ledger) (weights : AllocationWeights) (c : Company) (w : WindingUp) (rules : ChapterReview)
    (person : String) (next : Rat → Guard) : Guard :=
  let s := SettlementStage.ofLiquidation w c
  .all [rules.statutoryFor c w .deficit,weights.assigned c s r deficitSource,
    r.withDeficit c s (fun amount => weights.withShare person amount deficitSource next)]

structure UncollectibleShare where
  stage : SettlementStage
  ledger : String
  member : String
  recovery : Occurrence
  alreadyCollected : Datum Rat
  additionallyUncollectible : Datum Rat
  specificallyDueButNotRecoverable : Evidence := .unknown
  deriving Repr

def UncollectibleShare.withUncollected (a : UncollectibleShare) (c : Company) (s : SettlementStage) (r : Ledger)
    (ratios : AllocationWeights) (deficit : Nat) (next : Rat → Guard) : Guard := .all [
  .check "Uneinbringlichkeit betrifft den nach dieser Schlussrechnung konkret haftenden Gesellschafter"
    (a.stage.matches c s.trigger s.evaluated && a.ledger == r.id && !a.member.isEmpty && !a.recovery.name.isEmpty),
  a.recovery.observed s.evaluated "Konkreter Ausfall ist aus dem abgegrenzten Beitreibungsbefund zeitlich bekannt" [uncoveredSource],
  chronology uncoveredSource [c.formation.founded,s.trigger,a.recovery],
  fact uncoveredSource "Der genau bezeichnete Teil des rechtsbegründet geschuldeten Fehlbetrags ist bei dieser Person nicht zu erlangen"
    a.specificallyDueButNotRecoverable,
  ratios.withShare a.member deficit uncoveredSource fun originally =>
    a.alreadyCollected.checked "Bereits tatsächlich erlangter Anteil für diesen Anspruch" [uncoveredSource] fun collected =>
      a.additionallyUncollectible.checked "Übriger individuell nachweislich uneinbringlicher Betrag für diesen Anspruch" [uncoveredSource] fun lost =>
        .all [
          .check "Tatsächlich gezahlte und zusätzlich uneinbringliche Beträge überschreiten die tatsächliche Erstbeteiligung nicht"
            (collected ≥ 0 && lost > 0 && collected + lost ≤ originally),
          next lost]]

def Ledger.reallocateUncollectibleShare (r : Ledger) (a : UncollectibleShare) (ratios : AllocationWeights) (c : Company)
    (s : SettlementStage) (person : String) (next : Rat → Rat → Guard) : Guard := .all [
  ratios.assigned c s r uncoveredSource,
  .check "Umlegung des Ausfalls betrifft einen der anderen konkret beteiligten Gesellschafter" (person != a.member),
  r.withDeficit c s fun missing => a.withUncollected c s r ratios missing fun uncollectible =>
    ratios.withShare person missing uncoveredSource fun initial =>
      let others := ratios.shares.filter (fun row => row.participant != a.member)
      let weightOfOthers := others.foldl (fun total row => total + row.weight) 0
      match others.find? (fun row => row.participant == person) with
      | none => gap uncoveredSource "Gewicht des konkret zusätzlich beteiligten Gesellschafters in der verbleibenden Gruppe"
      | some row => .all [
        .check "Die verbleibenden Gesellschafter haben ein positives Gesamtgewicht im Verlustverhältnis" (weightOfOthers > 0),
        next initial (uncollectible * row.weight / weightOfOthers)]]

def Ledger.ordinaryDeficitReallocated (r : Ledger) (a : UncollectibleShare) (ratios : AllocationWeights) (c : Company)
    (w : WindingUp) (rules : ChapterReview) (person : String) (next : Rat → Rat → Guard) : Guard := .all [
  rules.statutoryFor c w .deficit,r.reallocateUncollectibleShare a ratios c (SettlementStage.ofLiquidation w c) person next]

end GermanLegalLean.BGB.PartnershipLiquidationAccounting
