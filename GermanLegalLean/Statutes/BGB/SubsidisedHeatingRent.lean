import GermanLegalLean.Statutes.BGB.HeatPumpRentCosts
import GermanLegalLean.Statutes.BGB.ModernisationDutyPresumptions
import GermanLegalLean.Statutes.BGB.ModernisationRentDeclaration

namespace GermanLegalLean.BGB.SubsidisedHeatingRent

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (ProjectRef)
open ModernisationRentIncrease (Works Increase CostLedger FundingLedger CapLedger HardshipLedger cents fact gap)
open ModernisationRentIncrease (EarlierBasis FundingPosition LoanOrigin)
open Obligations (Datum)
open ResidentialRentAgreements (Scope ProtectedRentClause)
open Std.Internal (Rat mkRat)

abbrev increaseSource := "bgb.559e.1.1.ten-percent-with-eligible-heating-and-actual-third-party-funding"
abbrev fallbackSource := "bgb.559e.1.2.section-559-route-when-eligible-funding-does-not-occur"
abbrev maintenanceSource := "bgb.559e.2.1.fifteen-percent-flat-maintenance-deduction"
abbrev gasSource := "bgb.559e.2.2.excludes-section-43-heating-costs-from-flat-deduction"
abbrev heatingCapSource := "bgb.559e.3.1.fifty-cents-per-square-metre-over-six-years"
abbrev combinedCapSource := "bgb.559e.3.2.concurrent-section-559-increases-remain-within-general-limits"
abbrev referenceSource := "bgb.559e.4.1.corresponding-application-of-allocation-hardship-and-rent-increase-rules"
abbrev simplifiedSource := "bgb.559e.4.1.corresponding-simplified-procedure-consequences-open"
abbrev protectedSource := "bgb.559e.5.1.adverse-agreement-is-ineffective"

structure FundingFacts where
  project : ProjectRef
  eligibleInPrincipleForPublicBudgetSubsidy : Evidence := .unknown
  actuallyObtainedQualifyingFunding : Evidence := .unknown
  publicSupportActuallyOccurred : Evidence := .unknown
  deriving Repr

def FundingFacts.eligible (f : FundingFacts) (w : Works) : Guard := .all [
  .check "Förderfähigkeit betrifft genau den konkreten Einbau für die betroffene Wohnung" (f.project == w.project),
  fact increaseSource "Der Heizungsmodernisierung stehen öffentliche Zuschüsse nach den Voraussetzungen dem Grunde nach offen"
    f.eligibleInPrincipleForPublicBudgetSubsidy]

def FundingFacts.drawn (f : FundingFacts) (w : Works) : Guard := .all [f.eligible w,
  fact increaseSource "Für diese Modernisierung hat der Vermieter die konkret zugeordneten Drittmittel in Anspruch genommen"
    f.actuallyObtainedQualifyingFunding]

private def publicOrigin : LoanOrigin → Bool
  | .publicBudget | .federalFinancialInstitution | .stateFinancialInstitution => true
  | _ => false

private def actualPublicFunding (p : FundingPosition) (w : Works) (c : CostLedger) : Bool :=
  let qualifies := match p.kind with
    | .coversCost .grantFromPublicBudget .. | .coversCost .grantFromFederalFinancialInstitution ..
    | .coversCost .grantFromStateFinancialInstitution .. => true
    | .subsidisedInterest loan => publicOrigin loan.origin
    | .runningAmount origin .. => publicOrigin origin
    | _ => false
  qualifies && ((p.adjustment w c).any (fun (cost,annual) => decide (0 < cost || 0 < annual)))

def FundingFacts.consistent (f : FundingFacts) (w : Works) (ledger : FundingLedger) (c : CostLedger) : Guard :=
  if f.project == w.project && ledger.project == w.project &&
     f.publicSupportActuallyOccurred == .no && ledger.components.any (fun p => actualPublicFunding p w c) then
    fact fallbackSource "Eine konkret zugeordnete öffentliche Förderung widerspricht der bescheinigten Nichtförderung" .disputed
  else .top

structure GasCostAllocation where
  project : ProjectRef
  relatedToSection43Cents : Datum Nat := .unknown
  necessaryMaintenanceInSection43ShareCents : Datum Nat := .unknown
  allocationLegallyEstablished : Evidence := .unknown
  ordinaryMaintenanceDeductionAppliesToSection43Share : Evidence := .unknown
  deriving Repr

def GasCostAllocation.separated (a : GasCostAllocation) (w : Works) (gross : Nat) : Guard := .all [
  .check "Kostenaufteilung betrifft genau dieselbe Modernisierung und Wohnung" (a.project == w.project),
  fact gasSource "Der Kostenanteil nach § 43 GModG an den Aufwendungen für diese Wohnung ist vollständig abgegrenzt"
    a.allocationLegallyEstablished,
  a.relatedToSection43Cents.checked "Belegter §-43-Anteil der Aufwendungen in Cent" [gasSource]
    (fun gas => .check "§-43-Anteil liegt innerhalb der zugeordneten Ausgaben" (gas ≤ gross))]

def GasCostAllocation.maintenanceOnSection43Share (a : GasCostAllocation) (gas : Nat) : Guard :=
  if gas == 0 then .top
  else .all [
    fact gasSource "Die notwendige Erhaltung im erfassten §-43-Anteil ist nach § 559 Abs. 2 Satz 1 für diesen Fall geprüft"
      a.ordinaryMaintenanceDeductionAppliesToSection43Share,
    a.necessaryMaintenanceInSection43ShareCents.checked "Konkret erforderliche Erhaltungskosten im §-43-Anteil" [gasSource]
      (fun maintenance => .check "Erhaltungsabzug übersteigt die Ausgaben dieses Anteils nicht" (maintenance ≤ gas))]

/-- Kostenbezogene Kopplung an die gesondert geprüfte Nachweisregel des § 559f. -/
inductive PumpBasis where
  | absent (noPumpCostsIncluded : Evidence)
  | considered (review : HeatPumpRentCosts.Review) (building : HeatPumpRentCosts.BuildingFile)
      (proofs : HeatPumpRentCosts.ProofFile) (allocated : HeatPumpRentCosts.AllocatedCosts)
      (separateFromGasAndIncludedInGross : Evidence)
  | unknown | disputed
  deriving Repr

def PumpBasis.adjustedGross (p : PumpBasis) (w : Works) (s : Scope) (gross gas : Nat) : Guard × Option Rat :=
  match p with
  | .absent verified =>
    let g := fact increaseSource "Die bezeichneten Aufwendungen umfassen keine Kosten einer nach § 559f zu beurteilenden Anlage"
      verified
    (g,if g.established then some (cents gross) else none)
  | .considered r b proofs allocation distinguished =>
    let binding := Guard.all [
      .check "Wärmepumpenprüfakte betrifft dieselbe Maßnahme, denselben Abschluss, dasselbe Mietverhältnis und denselben Bewertungszeitpunkt"
        (r.works.measure.ref == w.measure.ref && (r.works.completion.when?.bind Moment.tick?) == (w.completion.when?.bind Moment.tick?) &&
          r.context.lease.key == s.lease.key && r.context.atTime.tick? == s.atTime.tick? &&
          r.route == .special559e),
      fact increaseSource "Der geprüfte Wärmepumpenbetrag ist in den Gesamtkosten enthalten und vom §-43-Anteil getrennt"
        distinguished,
      allocation.amountCents.checked "Gesonderter Wärmepumpenanteil in Cent" [increaseSource]
        (fun amount => .check "Wärmepumpenanteil und §-43-Anteil liegen gemeinsam im zugeordneten Gesamtbetrag" (gas + amount ≤ gross))]
    let (full,fullAmount) := r.fullCostBasis b proofs allocation
    let (half,halfAmount) := r.halfCostBasis b proofs allocation
    let checked := Guard.all [binding,.any [full,half]]
    let chosen := fullAmount.orElse (fun _ => halfAmount)
    (checked,if checked.established then
      chosen.bind (fun amount => allocation.amountCents.value?.map (fun original => cents gross - cents original + amount))
     else none)
  | .unknown => (gap increaseSource "Wärmepumpenkosten und die dafür gegebenenfalls einschlägige Kostenbasis nach § 559f",none)
  | .disputed => (fact increaseSource "Kostengrundlage nach § 559f ist streitig" .disputed,none)

def flatMaintenanceDeduction (base : Rat) : Rat := base * mkRat 15 100

structure ProjectCosts where
  raw : CostLedger
  gasShare : GasCostAllocation
  pumpShare : PumpBasis := .unknown
  deriving Repr

def ProjectCosts.eligibleAmount (c : ProjectCosts) (w : Works) (s : Scope) : Guard × Option Rat :=
  match c.raw.share?,c.gasShare.relatedToSection43Cents.value? with
  | some share,some gas =>
    let baseline := c.pumpShare.adjustedGross w s share.spentShareCents gas
    let gasMaintenance := if gas == 0 then some 0 else c.gasShare.necessaryMaintenanceInSection43ShareCents.value?
    let checked := Guard.all [c.raw.assigned w,c.gasShare.separated w share.spentShareCents,baseline.1,
      c.gasShare.maintenanceOnSection43Share gas]
    let total := do
      let adjusted ← baseline.2
      let individual ← gasMaintenance
      return adjusted - flatMaintenanceDeduction (adjusted - cents gas) - cents individual
    (checked,if checked.established then total else none)
  | _,_ => (gap maintenanceSource "Wohnungsanteil und Kosten der rechtlich abgegrenzten Heizung nach § 43 GModG",none)

structure OrdinaryCompanion where
  review : ModernisationRentIncrease.Review
  separateEligibleIncreaseForSameRent : Evidence := .unknown
  deriving Repr

inductive CombinedIncrease where
  | accompanied (ownOrdinary : OrdinaryCompanion)
  | onlySpecial (noConcurrentOrdinaryIncrease : Evidence)
  | unknown | disputed
  deriving Repr

structure Review where
  works : Works
  increase : Increase
  grants : FundingFacts
  costs : ProjectCosts
  funding : FundingLedger
  caps : CapLedger
  hardship : HardshipLedger
  companion : CombinedIncrease := .unknown
  currentHeatingProvisionApplies : Evidence := .unknown
  deriving Repr

def Review.referenceScope (r : Review) (s : Scope) (source : String) : Guard := .all [
  s.residential.withinForProvision .rentIncreases,
  r.works.measure.category s.lease .heating,
  .check "Die konkret geprüfte Fassung enthält den seit 29. Juli 2026 geltenden §-43-Zusatz"
    ((compare date("2026-07-29") s.atTime.day).isLE),
  fact source "Der geprüfte Heizungsmodernisierungsstand ist für diese Maßnahme und Mieterhöhung zeitlich einschlägig"
    r.currentHeatingProvisionApplies]

def Review.scope (r : Review) (s : Scope) (source : String) : Guard :=
  .all [r.referenceScope s source,r.works.completed s]

def Review.usesSpecialRoute (r : Review) (s : Scope) : Guard := .all [
  r.scope s increaseSource,r.grants.drawn r.works,
  r.grants.consistent r.works r.funding r.costs.raw,
  match r.funding.adjustments r.works r.costs.raw with
  | some (cost,annual) => .check "Für dieses Vorhaben ist eine positive anrechenbare Drittmittelposition erfasst"
      (decide (0 < cost || 0 < annual))
  | none => gap increaseSource "Anrechenbare Drittmittel und ihre Zuordnung zu dieser Wohnung"]

def Review.ordinaryWithoutGrant (r : Review) (s : Scope) (other : ModernisationRentIncrease.Review) : Guard := .all [
  r.scope s fallbackSource,r.grants.eligible r.works,
  r.grants.consistent r.works r.funding r.costs.raw,
  r.grants.consistent other.works other.funding other.costs,
  .deny (fact fallbackSource "Die dem Grunde nach einschlägige öffentliche Förderung ist tatsächlich erfolgt"
    r.grants.publicSupportActuallyOccurred),
  .check "Die Prüfung nach § 559 betrifft dieselbe Maßnahme und dieselbe verlangte Erhöhung"
    (other.works.measure.ref == r.works.measure.ref && other.increase.id == r.increase.id &&
      (other.works.completion.when?.bind Moment.tick?) == (r.works.completion.when?.bind Moment.tick?) &&
      other.increase.project == r.increase.project && other.increase.effectiveDay == r.increase.effectiveDay &&
      other.increase.monthlyCents.value? == r.increase.monthlyCents.value? &&
      other.increase.rentComponent == r.increase.rentComponent),
  other.permits s]

def Review.maximumAnnual (r : Review) (s : Scope) : Guard × Option Rat :=
  let checked := Guard.all [r.usesSpecialRoute s,(r.costs.eligibleAmount r.works s).1]
  let amount := do
    let base ← (r.costs.eligibleAmount r.works s).2
    let (fundedCost,annualReduction) ← r.funding.adjustments r.works r.costs.raw
    let annual := (base - fundedCost) * mkRat 10 100 - annualReduction
    return if annual < 0 then 0 else annual
  (checked,if checked.established then amount else none)

private def lesser (a b : Rat) : Rat := if a ≤ b then a else b

def Review.heatingRemainder (r : Review) : Option Rat := do
  let area ← r.caps.areaHundredthsOfSquareMetre.value?
  let (_,earlierHeating) ← r.caps.history r.increase
  if area == 0 then none
  else
    let balance := mkRat (Int.ofNat (area * 50)) 100 - cents earlierHeating
    return if balance < 0 then 0 else balance

private def effectiveWindow (c : CapLedger) (i : Increase) :
    Option (List (String × Deadlines.Date × (Nat × Nat))) := do
  let _ ← c.history i
  let counted := c.earlier.filter fun entry =>
    match entry.basis with
    | .counted _ => entry.began.value?.any i.inSixYearWindow
    | _ => false
  counted.mapM fun entry => do
    let began ← entry.began.value?
    let amounts ← entry.contribution i
    return (entry.separateIncrease,began,amounts)

def Review.compoundCapAgreement (r : Review) (other : ModernisationRentIncrease.Review) : Guard :=
  match r.caps.areaAndRent,other.caps.areaAndRent,effectiveWindow r.caps r.increase,effectiveWindow other.caps other.increase with
  | some basis,some otherBasis,some used,some otherUsed =>
    if basis == otherBasis && used.length == otherUsed.length && used.all otherUsed.contains then .top
    else fact combinedCapSource "Zwei vollständige Kappungsakten für dieselbe Miete enthalten verschiedene Vergleichswerte oder Vorerhöhungen" .disputed
  | _,_,_,_ => gap combinedCapSource "Übereinstimmende Bezugsdaten und rechtlich maßgebliche Erhöhungschronik beider Erhöhungen"

def Review.maximumMonthly (r : Review) (s : Scope) : Guard × Option Rat :=
  let (annualEstablished,annual) := r.maximumAnnual s
  let agreement := match r.companion with
    | .accompanied companion => r.compoundCapAgreement companion.review
    | _ => .top
  let amount := do
    let financeMax ← annual
    let heatingRoom ← r.heatingRemainder
    let specialLimit := lesser (financeMax / 12) heatingRoom
    match r.companion with
    | .onlySpecial .yes => return specialLimit
    | .accompanied companion =>
      let i := companion.review.increase
      if i.project.lease != r.increase.project.lease || i.rentComponent != r.increase.rentComponent ||
         i.effectiveDay != r.increase.effectiveDay || i.project == r.increase.project || i.id == r.increase.id ||
         r.caps.earlier.any (fun entry => entry.separateIncrease == i.id) ||
         companion.separateEligibleIncreaseForSameRent != .yes || !agreement.established ||
         !(companion.review.permits s).established then none
      else
        let ordinary ← i.monthlyCents.value?
        let generalRoom ← r.caps.generalRemainder r.increase
        let roomAfterOrdinary := generalRoom - cents ordinary
        return lesser specialLimit (if roomAfterOrdinary < 0 then 0 else roomAfterOrdinary)
    | _ => none
  let complete := match amount with
    | some value => fact combinedCapSource s!"Geprüfter monatlicher Höchstbetrag für die konkret verbundene Heizungs- und Kappungsprüfung ist {value} Cent" .yes
    | none => gap combinedCapSource "Fläche und Sechsjahresverlauf sowie gegebenenfalls die gemeinsam begrenzte andere Erhöhung sind vollständig zugeordnet"
  let checked := Guard.all [annualEstablished,r.increase.bound r.works,agreement,complete]
  (checked,if checked.established then amount else none)

def Review.amountPermitted (r : Review) (s : Scope) : Guard :=
  let (computed,amount) := r.maximumMonthly s
  .all [computed,
    s.during (.occurred ⟨r.increase.effectiveDay,0⟩) heatingCapSource,
    (match r.works.completion.when? with
    | some completed => .check "Der Erhöhungsbeginn liegt nicht vor dem Abschluss der Heizungsmodernisierung"
        (completed.noLaterThan ⟨r.increase.effectiveDay,0⟩)
    | none => gap increaseSource "Abschluss dieser Heizungsmodernisierung liegt bis zum zulässigen Beginn der Erhöhung vor"),
    r.increase.monthlyCents.checked "Tatsächlich geltend gemachter Monatsmehrbetrag dieser Heizungsmodernisierung"
      [heatingCapSource,combinedCapSource] (fun demand => match amount with
        | some limit => .check "Geforderter positiver Monatsmehrbetrag hält die errechnete Grenze ein" (0 < demand && cents demand ≤ limit)
        | none => gap heatingCapSource "Ausreichend belegter Vergleichsbetrag für die Höchstgrenze"),
    r.hardship.permits r.increase r.works s]

inductive RelatedRule where
  | allocation559Three | hardship559Four | binding559Five | declaration559b | simplified559c | presumption559d
  deriving BEq, Repr

def RelatedRule.citation : RelatedRule → String
  | .allocation559Three => "§ 559 Abs. 3 BGB"
  | .hardship559Four => "§ 559 Abs. 4 BGB"
  | .binding559Five => "§ 559 Abs. 5 BGB"
  | .declaration559b => "§ 559b BGB"
  | .simplified559c => "§ 559c BGB"
  | .presumption559d => "§ 559d BGB"

def Review.corresponds (r : Review) (s : Scope) (target : RelatedRule) : Guard :=
  match target with
  | .presumption559d => r.referenceScope s referenceSource
  | _ => r.scope s referenceSource

open ModernisationRentDeclaration (Declaration PreviousAnnouncement)

def Review.declarationInputs (r : Review) : ModernisationRentIncrease.Review :=
  ⟨r.works,r.increase,r.costs.raw,r.funding,r.caps,r.hardship⟩

structure SpecialDeclaration where
  filing : Declaration
  announcement : PreviousAnnouncement
  explainsSpecialRateCostsAndDeductions : Evidence := .unknown
  deriving Repr

def SpecialDeclaration.complies (d : SpecialDeclaration) (r : Review) (s : Scope) : Guard := .all [
  r.corresponds s .declaration559b,d.filing.complies r.declarationInputs s,
  fact referenceSource "Die Erklärung erläutert den besonderen Erhöhungsweg mit Kosten, Abzügen und Fördermitteln für diese Wohnung"
    d.explainsSpecialRateCostsAndDeductions]

def SpecialDeclaration.commencement (d : SpecialDeclaration) (r : Review) (s : Scope) : Option Deadlines.Date :=
  if (d.complies r s).established then d.filing.commencement d.announcement r.declarationInputs s else none

def SpecialDeclaration.owed (d : SpecialDeclaration) (r : Review) (s : Scope) : Guard := .all [
  d.complies r s,r.amountPermitted s,
  match d.commencement r s with
  | some firstCharged =>
    .check "Der geprüfte Erhöhungsbeginn entspricht dem gesetzlichen Beginn nach Zugang der Erklärung"
      (firstCharged == r.increase.effectiveDay)
  | none => gap referenceSource "Der Zugang oder die rechtlich einschlägige Grund- oder Verlängerungsfrist nach § 559b ist offen"]

def Review.conductFinding (r : Review) (s : Scope) (project : ModernisationDutyPresumptions.Review)
    (conduct : ModernisationDutyPresumptions.Conduct) (reason : ModernisationDutyPresumptions.ReasonFile) :
    ModernisationDutyPresumptions.Finding :=
  let f := project.finding conduct reason
  { f with trigger := .all [r.corresponds s .presumption559d,
      .check "Die geprüfte Ausführung gehört zum selben Heizungsprojekt und Mietverhältnis"
        (project.project.measure.ref == r.works.measure.ref && project.tenancy.lease.key == s.lease.key &&
          project.tenancy.atTime.tick? == s.atTime.tick?), f.trigger] }

def Review.adverseInvalid (r : Review) (s : Scope) (clause : ProtectedRentClause) : Guard := .all [
  r.referenceScope s protectedSource,clause.ineffectiveUnder s protectedSource]

end GermanLegalLean.BGB.SubsidisedHeatingRent
