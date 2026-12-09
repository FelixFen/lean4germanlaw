import GermanLegalLean.Statutes.BGB.LeaseOperatingStatements
import GermanLegalLean.Statutes.BGB.Receipt
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.LeaseOperatingCostAllocation

open LeaseOperatingCosts (fact gap residentialContract CostRef)
open LeaseOperatingStatements (AccountingRef)
open LeaseObligationsAndRentReduction (LeaseContext LeaseRef AgreedRent)
open LeaseTermEndAndRenewal (startOfDayTick)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open Std.Internal (Rat mkRat)

abbrev areaSource := "bgb.556a.1.1.default-allocation-by-residential-area"
abbrev measuredSource := "bgb.556a.1.2.allocation-reflects-recorded-consumption-or-causation"
abbrev changeSource := "bgb.556a.2.1.landlord-may-change-agreed-allocation-in-text-form"
abbrev advanceSource := "bgb.556a.2.2.change-declaration-must-precede-accounting-period"
abbrev reductionSource := "bgb.556a.2.3.reduce-rent-for-costs-previously-included"
abbrev ownershipSource := "bgb.556a.3.1.owner-allocation-standard-applies-to-rented-condominium"
abbrev equitySource := "bgb.556a.3.2.unreasonable-owner-standard-restores-paragraph-one"
abbrev deviationSource := "bgb.556a.4.1.adverse-departure-from-paragraph-two-is-ineffective"

private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"556a-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

structure PoolRef where
  cost : CostRef
  period : AccountingRef
  component : String
  deriving Repr, BEq

def PoolRef.label (r : PoolRef) : String := r.period.label ++ " · " ++ r.cost.id ++ " · " ++ r.component

structure ExpensePool where
  ref : PoolRef
  lease : LeaseContext
  assessedAt : Tick
  firstDay : Deadlines.Date
  lastIncludedDay : Deadlines.Date
  unit : String
  allCostCents : Datum Nat := .unknown
  legallyAChargeableOperatingCostPool : Evidence := .unknown
  legallyIdentifiedPeriodForThisPool : Evidence := .unknown
  deriving Repr

def ExpensePool.scope (p : ExpensePool) (source : String) : Guard := .all [
  p.ref.cost.context p.lease p.assessedAt source,
  .check "Einheit, Betriebskostenkomponente, Zeitraum und Mietobjekt sind demselben Vertrag zugeordnet"
    (p.ref.period.lease == p.lease.key && !p.ref.period.period.isEmpty && !p.ref.component.isEmpty && !p.unit.isEmpty),
  .check "Erster und letzter ganzer Kalendertag der Abrechnungsperiode sind in der richtigen Reihenfolge"
    (compare p.firstDay p.lastIncludedDay != .gt),
  fact source "Die Position ist in ihrem bezeichneten sachlichen und zeitlichen Umfang rechtlich als umlagefähige Betriebskosten festgestellt"
    p.legallyAChargeableOperatingCostPool,
  fact source "Der bezeichnete Abrechnungszeitraum ist für die konkrete Betriebskostenkomponente rechtlich festgestellt"
    p.legallyIdentifiedPeriodForThisPool]

inductive SpecialAllocationLaw where
  | generalBGBRulesApply (noDifferentOverridingAllocationRule : Evidence)
  | assessedDifferentRule (reference : String) (actuallyControlsThisCostPool : Evidence)
  | unknown | disputed
  deriving Repr

def SpecialAllocationLaw.clearsGeneralRule (law : SpecialAllocationLaw) (source : String) : Guard :=
  match law with
  | .generalBGBRulesApply e => fact source "Anderweitige Vorschriften lassen die hier geprüfte allgemeine Betriebskostenumlage zu" e
  | .assessedDifferentRule reference e =>
    if reference.isEmpty then gap source "Bezeichnung der für diesen Kostenbereich vorrangigen Vorschrift"
    else .deny (fact source s!"Die bezeichnete Spezialregel bestimmt die Umlage dieser Kosten ({reference})"
      (if e == .no then .unknown else e))
  | .unknown => gap source "Mögliche abweichende Vorschriften zur Abrechnung gerade dieser Betriebskostenposition"
  | .disputed => fact source "Vorrang einer anderen Betriebskostenregel ist streitig" .disputed

structure AlternativeArrangement where
  pool : PoolRef
  title : String
  assessedAt : Tick
  agreed : Occurrence
  effectiveAlternativeAllocationInThisContract : Evidence := .unknown
  deriving Repr

def AlternativeArrangement.establishesDifferentKey (a : AlternativeArrangement) (p : ExpensePool) (source : String) : Guard :=
  if a.pool != p.ref || a.assessedAt != p.assessedAt || a.title.isEmpty then
    gap source "Abweichende Vereinbarung für genau diesen Betriebskostenbereich und maßgeblichen Zeitpunkt"
  else .all [LeaseOperatingCosts.observed a.agreed p.assessedAt source "Zeitpunkt der konkret festgestellten früheren Vereinbarung",
    fact source "Vertragsparteien haben für diesen Betriebskostenbereich einen abweichenden Umlagemaßstab vereinbart"
      a.effectiveAlternativeAllocationInThisContract]

inductive ContractAllocation where
  | noAlternative (comprehensiveEvidenceOfNoOtherAgreement : Evidence)
  | different (applicable : AlternativeArrangement)
  | unknown | disputed
  deriving Repr

def ContractAllocation.usesDefaults (a : ContractAllocation) (p : ExpensePool) (source : String) : Guard :=
  match a with
  | .noAlternative e => fact source "Für diese Betriebskosten ist keine abweichende vertragliche Umlage vereinbart" e
  | .different arrangement =>
    let different := arrangement.establishesDifferentKey p source
    .all [.deny different, gap source "Vollständige Prüfung weiterer abweichender Vereinbarungen"]
  | .unknown => gap source "Vertragliche Verteilung der bezeichneten Betriebskosten"
  | .disputed => fact source "Vertraglich maßgeblicher Umlagemaßstab ist streitig" .disputed

inductive RecordedWeightKind where
  | consumption | causation
  deriving Repr, BEq

inductive CostDependence where
  | ordinary (doesNotDependOnRecordedConsumptionOrCausation : Evidence)
  | recorded (kind : RecordedWeightKind) (thisComponentLegallyDependsOnTheRecordedQuantity : Evidence)
  | unknown | disputed
  deriving Repr

def CostDependence.independent (dependence : CostDependence) : Guard :=
  match dependence with
  | .ordinary e => fact areaSource "Die Kostenkomponente hängt weder von erfasstem Verbrauch noch von erfasster Verursachung ab" e
  | .recorded _ e => .deny (fact areaSource "Diese Kostenkomponente hängt rechtlich von differenziert erfasster Nutzung ab"
      (if e == .no then .unknown else e))
  | .unknown => gap areaSource "Abhängigkeit dieser Kosten von erfasstem Verbrauch oder erfasster Verursachung"
  | .disputed => fact areaSource "Abhängigkeit der Kosten von erfasster Nutzung ist streitig" .disputed

def CostDependence.isRecorded (dependence : CostDependence) (which : RecordedWeightKind) : Guard :=
  match dependence with
  | .ordinary e => .deny (fact measuredSource "Erfasster Verbrauch und erfasste Verursachung sind für diese Komponente ohne Bedeutung"
      (if e == .no then .unknown else e))
  | .recorded kind e =>
    if kind == which then fact measuredSource "Diese Komponente hängt rechtlich von genau dieser erfassten Größe ab" e
    else .deny (fact measuredSource "Eine andere erfasste Größe ist für diese Komponente maßgeblich"
      (if e == .no then .unknown else e))
  | .unknown => gap measuredSource "Gemessener Verbrauch oder erfasste Verursachung für diese Kostenkomponente"
  | .disputed => fact measuredSource "Anknüpfung an eine der erfassten Größen ist streitig" .disputed

structure OwnerAllocation where
  pool : PoolRef
  leasedUnit : String
  ownersAssociation : String
  keyId : String
  assessedAt : Tick
  leaseIsCondominium : Evidence := .unknown
  keyAppliesBetweenOwnersForThisPeriodAndExpense : Evidence := .unknown
  keyCompliesWithEquitableDiscretion : Evidence := .unknown
  deriving Repr

def OwnerAllocation.applicable (o : OwnerAllocation) (p : ExpensePool) : Guard :=
  let src := ownershipSource
  if o.pool != p.ref || o.leasedUnit != p.unit || o.assessedAt != p.assessedAt ||
      o.ownersAssociation.isEmpty || o.keyId.isEmpty then
    gap src "WEG-Schlüssel derselben Eigentümergemeinschaft für diese Einheit und Kostenposition"
  else .all [fact src "Dieser Wohnraummietvertrag betrifft rechtlich Wohnungseigentum" o.leaseIsCondominium,
    fact src "Der bezeichnete Schlüssel gilt zwischen den Wohnungseigentümern für diese Kosten und diesen Zeitraum"
      o.keyAppliesBetweenOwnersForThisPeriodAndExpense]

inductive OwnershipSituation where
  | ordinaryRental (noRentedCondominium : Evidence)
  | condominium (owners : OwnerAllocation)
  | unknown | disputed
  deriving Repr

structure DefaultAllocation where
  pool : ExpensePool
  contract : ContractAllocation
  dependence : CostDependence
  ownership : OwnershipSituation
  overridingLaw : SpecialAllocationLaw
  deriving Repr

def DefaultAllocation.defaultScope (r : DefaultAllocation) (source : String) : Guard := .all [
  r.pool.scope source,r.overridingLaw.clearsGeneralRule source,r.contract.usesDefaults r.pool source]

def DefaultAllocation.ordinary (r : DefaultAllocation) : Guard :=
  match r.ownership with
  | .ordinaryRental e => fact areaSource "Die vermietete Sache ist kein Wohnungseigentum" e
  | .condominium o => .all [o.applicable r.pool,
    .deny (fact equitySource "Der interne Verteilungsmaßstab entspricht bei diesen Kosten billigem Ermessen"
      o.keyCompliesWithEquitableDiscretion)]
  | .unknown => gap ownershipSource "Einordnung der konkret vermieteten Wohnung als Wohnungseigentum"
  | .disputed => fact ownershipSource "Vermietung von Wohnungseigentum ist streitig" .disputed

def DefaultAllocation.ownerKey (r : DefaultAllocation) : Guard :=
  let src := ownershipSource
  match r.ownership with
  | .ordinaryRental e => .deny (fact src "Rechtlich qualifizierte Vermietung außerhalb des Wohnungseigentums"
    (if e == .no then .unknown else e))
  | .condominium o => .all [o.applicable r.pool,
    fact equitySource "Der interne Verteilungsmaßstab entspricht bei diesen Kosten billigem Ermessen" o.keyCompliesWithEquitableDiscretion]
  | .unknown => gap src "Ein für die vermietete Eigentumswohnung geltender Verteilungsmaßstab der Eigentümergemeinschaft"
  | .disputed => fact src "Vermietung von Wohnungseigentum und sein Verteilungsmaßstab sind streitig" .disputed

inductive KeyBasis where
  | area | recorded (kind : RecordedWeightKind) | owners (keyId : String)
  deriving Repr, BEq

def KeyBasis.source : KeyBasis → String
  | .area => areaSource
  | .recorded _ => measuredSource
  | .owners _ => ownershipSource

def DefaultAllocation.applicableKey (r : DefaultAllocation) (basis : KeyBasis) : Guard :=
  let src := basis.source
  let qualification := match basis with
    | .area => .all [r.ordinary,r.dependence.independent]
    | .recorded kind => .all [r.ordinary,r.dependence.isRecorded kind]
    | .owners id => .all [r.ownerKey,match r.ownership with
        | .condominium o => if id == o.keyId then .top else gap src "Genau der identifizierte interne WEG-Verteilungsschlüssel"
        | _ => .top]
  .all [r.defaultScope src,qualification]

def DefaultAllocation.findings (r : DefaultAllocation) : List (Branch String) :=
  let subject := r.pool.ref.label
  let time := some r.pool.assessedAt
  let ownerBasis := match r.ownership with | .condominium owner => owner.keyId | _ => ""
  let restores := match r.ownership with
    | .condominium o => .all [r.defaultScope equitySource,o.applicable r.pool,
        .deny (fact equitySource "Der interne WEG-Maßstab entspricht billigem Ermessen" o.keyCompliesWithEquitableDiscretion)]
    | .ordinaryRental e => .deny (fact equitySource "Vermietete Sache fällt außerhalb des Wohnungseigentums"
        (if e == .no then .unknown else e))
    | .unknown => gap equitySource "Maßgebliches Wohnungseigentum und Billigkeit der internen Umlage"
    | .disputed => fact equitySource "Billigkeit der internen Umlage oder ihre Anknüpfung ist streitig" .disputed
  [emit "ordinary-area-standard-applies" [areaSource] subject
      "Die bezeichnete Betriebskostenkomponente ist bei gesetzlicher Grundverteilung nach dem Wohnflächenanteil umzulegen."
      (r.applicableKey .area) time,
   emit "recorded-consumption-standard-applies" [measuredSource] subject
      "Für diese Komponente ist der Umlagemaßstab am erfassten unterschiedlichen Verbrauch der Mieter auszurichten."
      (r.applicableKey (.recorded .consumption)) time,
   emit "recorded-causation-standard-applies" [measuredSource] subject
      "Für diese Komponente ist der Umlagemaßstab an der erfassten unterschiedlichen Verursachung der Mieter auszurichten."
      (r.applicableKey (.recorded .causation)) time,
   emit "owners-actual-allocation-standard-applies" [ownershipSource,equitySource] subject
      "Für die vermietete Eigentumswohnung gilt bei der bezeichneten Kostenkomponente der zwischen den Eigentümern maßgebliche Verteilungsmaßstab."
      (r.applicableKey (.owners ownerBasis)) time,
   emit "unreasonable-owner-standard-restores-paragraph-one" [equitySource,ownershipSource] subject
      "Der interne Verteilungsmaßstab widerspricht billigem Ermessen. Für diese Komponente ist wieder Absatz 1 maßgeblich."
      restores time]

structure UnitWeight where
  unit : String
  weight : Datum Nat
  legallyRelevantWeightForThisUnit : Evidence := .unknown
  deriving Repr

structure WeightRegister where
  pool : PoolRef
  basis : KeyBasis
  asOf : Tick
  weights : List UnitWeight
  commonUnit : String
  allRelevantUnitsAndTheirWeightsCovered : Evidence := .unknown
  deriving Repr

def WeightRegister.measures (w : WeightRegister) (p : ExpensePool) (basis : KeyBasis) : Option (Nat × Nat) := do
  if w.pool != p.ref || w.basis != basis || w.asOf != p.assessedAt || w.commonUnit.isEmpty ||
      w.allRelevantUnitsAndTheirWeightsCovered != .yes then none else do
    let keys := w.weights.map (·.unit)
    if keys.eraseDups.length != keys.length then none else do
      let values ← w.weights.mapM fun row => do
        if row.unit.isEmpty || row.legallyRelevantWeightForThisUnit != .yes then none else do
          let quantity ← row.weight.value?
          return (row.unit,quantity)
      let chosen ← values.find? (fun row => row.1 == p.unit)
      let total := (values.map Prod.snd).sum
      if total == 0 then none else some (chosen.2,total)

structure ApportionedAmount where
  costCents : Nat
  unitWeight : Nat
  allWeight : Nat
  deriving Repr

def ApportionedAmount.exactCents (a : ApportionedAmount) : Rat :=
  mkRat (Int.ofNat (a.costCents * a.unitWeight)) a.allWeight

def WeightRegister.amount (w : WeightRegister) (p : ExpensePool) (basis : KeyBasis) (applies : Guard) : Option ApportionedAmount := do
  if !applies.established then none else do
    let amounts ← w.measures p basis
    let raw ← p.allCostCents.value?
    return ⟨raw,amounts.1,amounts.2⟩

def amountFinding (p : ExpensePool) (basis : KeyBasis) (w : WeightRegister) (applicable : Guard)
    (extra : List String := []) : Branch String :=
  let src := basis.source
  let exact := w.amount p basis applicable
  let duplicate := (w.weights.map (·.unit)).eraseDups.length != w.weights.length
  let values := if w.pool == p.ref && w.basis == basis && w.asOf == p.assessedAt && duplicate then
    fact src "Gewicht derselben Einheit erscheint mehrfach in der zugeordneten vollständigen Aufstellung" .disputed
  else match exact with
    | some a => .check s!"Abrechnung mit dem konkreten Gewicht {a.unitWeight} von {a.allWeight}" true
    | none => gap src "Vollständige rechtlich zugeordnete Gewichte mit positiver Gesamtsumme und bezifferter Kostenpool"
  let consequence := match exact with
    | some a => s!"Der rechnerische Anteil der Einheit an dieser Kostenkomponente beträgt exakt {a.exactCents} Cent."
    | none => "Der exakte rechnerische Anteil der Einheit an dieser Kostenkomponente ist offen."
  emit "exact-share-of-the-identified-cost-component" (src :: extra) p.ref.label consequence
    (.all [applicable,values]) (some p.assessedAt)

inductive ChangeAccess where
  | provedByReceipt (file : Receipt.Case)
  | specificallyConfirmed (received : Occurrence) (legalEffectOfThisReceipt : Evidence)
  | unknown | disputed
  deriving Repr

structure AllocationChange where
  pool : PoolRef
  id : String
  landlord : String
  recipient : String
  verifiedAt : Tick
  form : Form.DeclarationFacts
  access : ChangeAccess
  earlierArrangement : AlternativeArrangement
  measuredBasis : RecordedWeightKind
  exactlyThisComponentNamedInChange : Evidence := .unknown
  newKeyReflectsRecordedDifference : Evidence := .unknown
  earlierAgreementPrecededAccessAtCommonTick : Evidence := .unknown
  deriving Repr

def AllocationChange.accessGuard (d : AllocationChange) (p : ExpensePool) : Guard × Option Tick :=
  let src := advanceSource
  match d.access with
  | .provedByReceipt file =>
    if file.asOf > d.verifiedAt || file.asOf > p.lease.asOf then
      (gap src "Zugangsakte ist für den Beurteilungszeitpunkt verfügbar",none)
    else match file.toStamp? d.id d.recipient with
      | some stamp => (stamp.guard "Rechtlich geprüfter Zugang der genau bezeichneten Erklärung" d.verifiedAt, some stamp.time)
      | none => (gap src "Rechtlich geprüfter Zugang dieser Änderungserklärung gegenüber diesem Mieter",none)
  | .specificallyConfirmed received valid =>
    (.all [LeaseOperatingCosts.observed received d.verifiedAt src "Rechtlich maßgeblicher Zugang der Änderungserklärung",
      fact src "Zugang und Wirksamkeit dieser konkreten Erklärung sind für den bezeichneten Mieter rechtlich geprüft" valid],
      if received.established == .yes && valid == .yes then some received.atTime else none)
  | .unknown => (gap src "Feststellung des Zugangs der Änderungserklärung",none)
  | .disputed => (fact src "Zugang der Änderungserklärung ist streitig" .disputed,none)

private def AllocationChange.compareAccess (d : AllocationChange) (p : ExpensePool)
    (compareToStart : Tick → Tick → Bool) (label : String) : Guard :=
  let (access, time) := d.accessGuard p
  let src := advanceSource
  let interval := match time, startOfDayTick p.firstDay with
    | some received, some first => .check label (compareToStart received first)
    | _, _ => gap src "Feststehende Zeitrelation zwischen Zugang und Periodenbeginn"
  .all [access,interval]

def AllocationChange.timely (d : AllocationChange) (p : ExpensePool) : Guard :=
  d.compareAccess p (· < ·) "Zugang ist strikt vor Beginn der Abrechnungsperiode erfolgt"

def AllocationChange.late (d : AllocationChange) (p : ExpensePool) : Guard :=
  d.compareAccess p (· ≥ ·) "Zugang ist mit Beginn der Abrechnungsperiode oder danach erfolgt"

def AllocationChange.priorAgreement (d : AllocationChange) (p : ExpensePool) : Guard :=
  let src := changeSource
  let (access, received) := d.accessGuard p
  let order := match d.earlierArrangement.agreed.established, received with
    | .yes,some lawfulAccess =>
      AssignmentDebtorProtection.precedes d.earlierArrangement.agreed.atTime lawfulAccess d.earlierAgreementPrecededAccessAtCommonTick
        "Der bisherige abweichende Umlagemaßstab ist bereits beim Zugang der Änderung vereinbart" src
    | _,_ => gap src "Zeitliche Zuordnung der vorherigen Vereinbarung zum Zugang der Änderung"
  .all [d.earlierArrangement.establishesDifferentKey p src,access,order]

def AllocationChange.conditions (d : AllocationChange) (p : ExpensePool) (law : SpecialAllocationLaw)
    (target : CostDependence) : Guard :=
  let src := changeSource
  if d.pool != p.ref || d.landlord != p.lease.key.landlord || d.recipient != p.lease.key.tenant ||
      d.id.isEmpty || d.verifiedAt != p.assessedAt then
    gap src "Einseitige Erklärung des Vermieters gegenüber diesem Mieter für die bezeichnete Kostenkomponente"
  else .all [p.scope src,law.clearsGeneralRule src,d.priorAgreement p,
    Form.textForm {declarations := .single d.form},
    fact src "Erklärung ist bezogen auf Art, Umfang und zukünftige Abrechnungsperiode der Änderung rechtlich bestimmt"
      d.exactlyThisComponentNamedInChange,
    target.isRecorded d.measuredBasis,
    fact src "Der bestimmte neue Schlüssel trägt dem erfassten unterschiedlichen Verbrauch oder der erfassten Verursachung Rechnung"
      d.newKeyReflectsRecordedDifference]

def AllocationChange.permitsFutureAllocation (d : AllocationChange) (p : ExpensePool) (law : SpecialAllocationLaw)
    (target : CostDependence) : Guard :=
  .all [d.conditions p law target,d.timely p]

def AllocationChange.findings (d : AllocationChange) (p : ExpensePool) (law : SpecialAllocationLaw)
    (target : CostDependence) : List (Branch String) :=
  let conditions := d.conditions p law target
  let subject := p.ref.label ++ " · " ++ d.id
  [emit "landlord-may-change-this-future-allocating-standard" [changeSource,advanceSource] subject
      "Die in Textform erklärte Umstellung trägt die Umlage dieser bezeichneten Betriebskostenkomponente für die künftige Abrechnungsperiode."
      (d.permitsFutureAllocation p law target) (startOfDayTick p.firstDay),
   emit "allocation-change-is-too-late-for-this-accounting-period" [advanceSource,changeSource] subject
      "Diese im Übrigen einschlägige Erklärung wahrt die zeitliche Anforderung für die bezeichnete Abrechnungsperiode nicht."
      (.all [conditions,d.late p]) (some p.assessedAt)]

structure IncludedExpense where
  pool : PoolRef
  assessedAt : Tick
  oldRent : AgreedRent
  correspondsToPreviouslyIncludedAmountCents : Datum Nat := .unknown
  legallyIncludedInTheOldRent : Evidence := .unknown
  amountDeterminedForThisSeparatedCost : Evidence := .unknown
  deriving Repr

def IncludedExpense.requiresReduction (i : IncludedExpense) (p : ExpensePool) (change : AllocationChange)
    (law : SpecialAllocationLaw) (target : CostDependence) : Guard :=
  let src := reductionSource
  if i.pool != p.ref || i.assessedAt != p.assessedAt || i.oldRent.periodId != p.ref.period.period then
    gap src "Bisherige Inklusivmiete und bezeichneter herausgelöster Kostenanteil für dieselbe Abrechnungsperiode"
  else .all [change.permitsFutureAllocation p law target,
    fact src "Diese bisherige Miete umfasste den nunmehr eigenständig umgelegten Kostenbestandteil" i.legallyIncludedInTheOldRent]

def IncludedExpense.adjustedRent (i : IncludedExpense) (p : ExpensePool) (change : AllocationChange)
    (law : SpecialAllocationLaw) (target : CostDependence) : Option Nat := do
  if !(i.requiresReduction p change law target).established ||
      !(i.oldRent.known p.lease p.assessedAt).established || i.oldRent.unit != "Cent" ||
      i.amountDeterminedForThisSeparatedCost != .yes then none else do
    let prior ← i.oldRent.amount.value?
    let offset ← i.correspondsToPreviouslyIncludedAmountCents.value?
    if offset ≤ prior then some (prior - offset) else none

def IncludedExpense.findings (i : IncludedExpense) (p : ExpensePool) (change : AllocationChange)
    (law : SpecialAllocationLaw) (target : CostDependence) : List (Branch String) :=
  let src := reductionSource
  let required := i.requiresReduction p change law target
  let adjusted := i.adjustedRent p change law target
  let subject := p.ref.label
  let amountDescription := match adjusted with
    | some cents => s!"Die entsprechend herabgesetzte Miete beträgt für diesen Zeitraum {cents} Cent."
    | none => "Der Betrag der entsprechend herabgesetzten Miete ist offen."
  [emit "base-rent-must-be-reduced-for-previously-included-expenses" [src,changeSource] subject
      "Die bisherige Miete ist bei dieser Änderung um den rechtlich entsprechenden enthaltenen Kostenanteil herabzusetzen."
      required (startOfDayTick p.firstDay),
   emit "rent-reduced-by-the-previously-included-expense" [src,changeSource] subject
      amountDescription
      (.all [required,if adjusted.isSome then .top else
        gap src "Rechtliche Ausgangsmiete und zugehöriger bezifferter Anteil der zuvor enthaltenen Kosten"])
      (startOfDayTick p.firstDay)]

structure AllocationDeviation where
  lease : LeaseRef
  term : String
  evaluatedAt : Tick
  legallyPartOfThisAgreement : Evidence := .unknown
  deviatesFromParagraphTwoToTenantsDisadvantage : Evidence := .unknown
  deriving Repr

def AllocationDeviation.ineffectiveness (e : AllocationDeviation) (l : LeaseContext) (t : Tick) : Branch String :=
  let src := deviationSource
  let relevant := if e.lease != l.key || e.evaluatedAt != t || e.term.isEmpty then
    gap src "Vereinbarung und Mietverhältnis in der bezeichneten Abweichungsprüfung"
  else .all [residentialContract l t src,
    fact src "Die bezeichnete Vereinbarung über die Betriebskosten ist belegt" e.legallyPartOfThisAgreement,
    fact src "Die Vereinbarung weicht von Absatz 2 zum Nachteil des Mieters ab"
      e.deviatesFromParagraphTwoToTenantsDisadvantage]
  emit "adverse-departure-from-paragraph-two-is-ineffective" [src] (l.key.subject ++ " · " ++ e.term)
    "Die nachteilige Abweichung von § 556a Abs. 2 ist nach Absatz 4 unwirksam." relevant (some t)

namespace Examples

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

private def midnight (date : Deadlines.Date) : Tick := (startOfDayTick date).getD 0
private def start := day 2026 1 1
private def endOfPeriod := day 2026 12 31
private def evaluation := midnight (day 2026 1 10)
private def leaseKey : LeaseRef := ⟨"Wohnraummietvertrag M41","Wohnung Nord im Mehrfamilienhaus","Vermieterin Mira","Mieter Kilian"⟩
private def lease : LeaseContext :=
  ⟨leaseKey,⟨"Maßgeblicher Vertragsschluss",midnight (day 2024 1 20),.yes⟩,
    ⟨midnight (day 2024 2 1),none,evaluation,.yes⟩,evaluation,.residential,.yes,.yes,.yes⟩
private def poolKey : PoolRef :=
  ⟨⟨leaseKey,"Umlagefähige Betriebskostenposition R41"⟩,⟨leaseKey,"Bezeichnete Betriebskostenvereinbarung","Abrechnungsperiode 2026"⟩,
    "Sachlich ausgeschiedener Anteil R41B"⟩
private def pool : ExpensePool := ⟨poolKey,lease,evaluation,start,endOfPeriod,"Einheit Nord",.found 120000,.yes,.yes⟩
private def clearance : SpecialAllocationLaw := .generalBGBRulesApply .yes
private def coldWater : CostDependence := .recorded .consumption .yes
private def measuredWaste : CostDependence := .recorded .causation .yes
private def ordinary : DefaultAllocation := ⟨pool,.noAlternative .yes,.ordinary .yes,.ordinaryRental .yes,clearance⟩
private def ownerLedger : OwnerAllocation :=
  ⟨pool.ref,pool.unit,"Gemeinschaft der Wohnungseigentümer A41","Beschluss zur Umlage R41B",evaluation,.yes,.yes,.yes⟩
private def condo : DefaultAllocation := {ordinary with ownership := .condominium ownerLedger}
private def condoInadequate : DefaultAllocation :=
  {condo with ownership := .condominium {ownerLedger with keyCompliesWithEquitableDiscretion := .no}}
private def oldAgreement : AlternativeArrangement :=
  ⟨pool.ref,"Bisherige Vertragsklausel zur Umlage aus der alten Inklusivmiete",evaluation,
    ⟨"Vertragliche Vereinbarung des bisherigen Umlagemaßstabs",lease.formation.atTime,.yes⟩,.yes⟩
private def reservedLaw : DefaultAllocation :=
  {ordinary with overridingLaw := .assessedDifferentRule "HeizkostenV §§ 2, 6 und 7 bei zentraler Wärmeversorgung" .yes}

private def weights (basis : KeyBasis) (north south : Nat) (unit : String) : WeightRegister :=
  ⟨pool.ref,basis,evaluation,[⟨pool.unit,.found north,.yes⟩,⟨"Einheit Süd",.found south,.yes⟩],unit,.yes⟩
private def areaWeights := weights .area 62 98 "Quadratmeter"
private def waterWeights := weights (.recorded .consumption) 5 15 "Kubikmeter"
private def wasteWeights := weights (.recorded .causation) 2 4 "erfasste Leerungen"
private def ownerWeights := weights (.owners ownerLedger.keyId) 18 82 "Gewicht nach WEG-Schlüssel"

private def document : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }

private def noticeId := "Inhaltlich bestimmte Änderung der Kostenposition R41B ab 2026"

private def delivery (atTime : Tick) : Receipt.Case := {
  id := "Zugang der Änderung Z41"
  description := "Vorherige Abgabe und einschlägiger rechtlich belegter Zugang beim Mieter"
  declaration := noticeId
  addressee := leaseKey.tenant
  madeAt := midnight (day 2025 12 20)
  asOf := evaluation
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨atTime,.addressee,.declaration,.yes,.unknown,.unknown,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def announced : AllocationChange :=
  ⟨pool.ref,noticeId,leaseKey.landlord,leaseKey.tenant,evaluation,document,
    .provedByReceipt (delivery (midnight (day 2025 12 30))),oldAgreement,.consumption,.yes,.yes,.unknown⟩
private def announcedTooLate : AllocationChange :=
  {announced with access := .provedByReceipt (delivery (midnight start))}
private def announcedOral : AllocationChange := {announced with form := {document with readable := .no}}
private def announcedRecipientUnknown : AllocationChange :=
  {announced with access := .provedByReceipt { delivery (midnight (day 2025 12 30)) with addressee := "Andere Mieterin" }}
private def rentBefore : AgreedRent := ⟨leaseKey,pool.ref.period.period,evaluation,.found 70000,"Cent",.yes,.yes⟩
private def included : IncludedExpense := ⟨pool.ref,evaluation,rentBefore,.found 3500,.yes,.yes⟩
private def badClause : AllocationDeviation := ⟨leaseKey,"Abweichende Klausel bezüglich Änderung des Umlagemaßstabs",evaluation,.yes,.yes⟩

private def supports (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556a-" ++ id)).map (·.supported)).getD false
private def refutes (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556a-" ++ id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == "556a-" ++ id)).isSome && !supports branches id && !refutes branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem ordinaryAllocationDistinguishesAreaConsumptionAndCausation :
    let byArea := "ordinary-area-standard-applies"
    let water := ({ordinary with dependence := coldWater} : DefaultAllocation)
    let waste := ({ordinary with dependence := measuredWaste} : DefaultAllocation)
    let alternative := ({ordinary with contract := .different oldAgreement} : DefaultAllocation)
    supports ordinary.findings byArea = true ∧
    (areaWeights.amount pool .area (ordinary.applicableKey .area)).map (·.exactCents) = some 46500 ∧
    supports water.findings "recorded-consumption-standard-applies" = true ∧ refutes water.findings byArea = true ∧
    (waterWeights.amount pool (.recorded .consumption) (water.applicableKey (.recorded .consumption))).map (·.exactCents) = some 30000 ∧
    supports waste.findings "recorded-causation-standard-applies" = true ∧ refutes waste.findings byArea = true ∧
    (wasteWeights.amount pool (.recorded .causation) (waste.applicableKey (.recorded .causation))).map (·.exactCents) = some 40000 ∧
    refutes alternative.findings byArea = true ∧ refutes reservedLaw.findings byArea = true ∧
    unresolved ({ordinary with dependence := .unknown} : DefaultAllocation).findings byArea = true := by decide

theorem condominiumKeyAppliesUnlessTheExactKeyFailsEquitableDiscretion :
    let byArea := "ordinary-area-standard-applies"
    let ownership := "owners-actual-allocation-standard-applies"
    let fallback := "unreasonable-owner-standard-restores-paragraph-one"
    let ownerBasis := KeyBasis.owners ownerLedger.keyId
    let unknown := ({condo with ownership := .condominium {ownerLedger with keyCompliesWithEquitableDiscretion := .unknown}} : DefaultAllocation)
    let foreign := ({condo with ownership := .condominium {ownerLedger with leasedUnit := "Andere Wohnung"}} : DefaultAllocation)
    supports condo.findings ownership = true ∧ refutes condo.findings byArea = true ∧
    (ownerWeights.amount pool ownerBasis (condo.applicableKey ownerBasis)).map (·.exactCents) = some 21600 ∧
    supports condoInadequate.findings fallback = true ∧ supports condoInadequate.findings byArea = true ∧
    refutes condoInadequate.findings ownership = true ∧ unresolved unknown.findings fallback = true ∧
    unresolved unknown.findings byArea = true ∧ unresolved foreign.findings ownership = true := by decide

theorem exactApportionmentLeavesFractionalCentsAndRejectsUnreadableWeights :
    let cents := ({pool with allCostCents := .found 100000} : ExpensePool)
    let key := ordinary.applicableKey .area
    let rational := weights .area 1 2 "Wohnflächeneinheit normiert"
    let zeros := weights .area 0 0 "Erfasste Einheiten"
    let incomplete : WeightRegister := {areaWeights with allRelevantUnitsAndTheirWeightsCovered := .unknown}
    let duplicate : WeightRegister := {areaWeights with weights := ⟨pool.unit,.found 17,.yes⟩ :: areaWeights.weights}
    (rational.amount cents .area key).map (·.exactCents) = some (mkRat 100000 3) ∧
    (zeros.amount pool .area key).isNone = true ∧ (incomplete.amount pool .area key).isNone = true ∧
    (duplicate.amount pool .area key).isNone = true ∧
    (amountFinding pool .area duplicate key).guard.gaps.any (·.evidence == .disputed) = true := by decide

theorem changedAllocationRequiresTextAndReceiptBeforeTheExactPeriod :
    let permission := "landlord-may-change-this-future-allocating-standard"
    let late := "allocation-change-is-too-late-for-this-accounting-period"
    let absentPrevious : AllocationChange :=
      {announced with earlierArrangement := {oldAgreement with effectiveAlternativeAllocationInThisContract := .no}}
    let onlyLaterAgreed : AllocationChange := {announced with earlierArrangement := {oldAgreement with
      agreed := ⟨"Abweichender Maßstab erstmals nach Zugang der Änderung vereinbart",midnight (day 2026 1 4),.yes⟩} }
    let differentPool : AllocationChange := {announced with pool := {pool.ref with component := "Anderer sachlicher Kostenbestandteil"}}
    supports (announced.findings pool clearance coldWater) permission = true ∧
    refutes (announcedTooLate.findings pool clearance coldWater) permission = true ∧
    supports (announcedTooLate.findings pool clearance coldWater) late = true ∧
    refutes (announcedOral.findings pool clearance coldWater) permission = true ∧
    refutes (absentPrevious.findings pool clearance coldWater) permission = true ∧
    refutes (onlyLaterAgreed.findings pool clearance coldWater) permission = true ∧
    unresolved (differentPool.findings pool clearance coldWater) permission = true ∧
    unresolved (announcedRecipientUnknown.findings pool clearance coldWater) permission = true := by decide

theorem inclusionAndTenantDepartureAreCheckedSeparatelyFromTheNewKey :
    let adjustment := "rent-reduced-by-the-previously-included-expense"
    let duty := "base-rent-must-be-reduced-for-previously-included-expenses"
    let neverIncluded := ({included with legallyIncludedInTheOldRent := .no} : IncludedExpense)
    let unknownAmount := ({included with correspondsToPreviouslyIncludedAmountCents := .unknown} : IncludedExpense)
    let noDisadvantage := ({badClause with deviatesFromParagraphTwoToTenantsDisadvantage := .no} : AllocationDeviation)
    included.adjustedRent pool announced clearance coldWater = some 66500 ∧
    supports (included.findings pool announced clearance coldWater) adjustment = true ∧
    refutes (neverIncluded.findings pool announced clearance coldWater) duty = true ∧
    unresolved (unknownAmount.findings pool announced clearance coldWater) adjustment = true ∧
    supports (unknownAmount.findings pool announced clearance coldWater) duty = true ∧
    refutes (included.findings pool announcedTooLate clearance coldWater) duty = true ∧
    (badClause.ineffectiveness lease evaluation).supported = true ∧
    (noDisadvantage.ineffectiveness lease evaluation).guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"LA-" ++ id,description,rows,some evaluation,[],[]⟩

private def computedCase (id description : String) (r : DefaultAllocation) (basis : KeyBasis)
    (w : WeightRegister) : PackageCase :=
  demo id description (r.findings ++ [amountFinding r.pool basis w (r.applicableKey basis)])

private def changeCase (id description : String) (change : AllocationChange) : PackageCase :=
  demo id description (change.findings pool clearance coldWater)

def cases : List PackageCase := [
  computedCase "WOHNFLAECHE" "Von 160 Quadratmetern anzusetzender Wohnfläche entfallen 62 auf die Einheit Nord. Für die bezeichnete Kostenkomponente sind 1.200 EUR gebunden. Niemand hat einen anderen Maßstab vereinbart." ordinary .area areaWeights,
  computedCase "ERFASSTER-VERBRAUCH" "Die Kostenkomponente hängt vom erfassten Kaltwasserverbrauch ab. Auf die Einheit Nord entfallen 5 von 20 Kubikmetern. Gesamtkosten der Komponente betragen 1.200 EUR." {ordinary with dependence := coldWater} (.recorded .consumption) waterWeights,
  computedCase "ERFASSTE-VERURSACHUNG" "Die erfassten Leerungen bestimmen die anteiligen Kosten. Der Einheit Nord sind 2 von insgesamt 6 rechtlich berücksichtigten Leerungen zugeordnet." {ordinary with dependence := measuredWaste} (.recorded .causation) wasteWeights,
  demo "ANDERE-VEREINBARUNG" "Ein anderer, rechtlich einschlägiger Verteilungsmaßstab ist konkret vereinbart." ({ordinary with contract := .different oldAgreement} : DefaultAllocation).findings,
  demo "ANDERWEITIGE-VORSCHRIFT" "Für die konkret bezeichnete Kostenposition greift nach der rechtlichen Einordnung die Sonderregel der Heizkostenverordnung über zentrale Wärmeversorgung." reservedLaw.findings,
  demo "VERBRAUCHSABHAENGIGKEIT-OFFEN" "Die Zugehörigkeit zur Wohnraummiete steht fest. Es ist offen, ob die bezeichneten Kosten von erfasstem Verbrauch oder erfasster Verursachung abhängen." ({ordinary with dependence := .unknown} : DefaultAllocation).findings,
  computedCase "WOHNUNGSEIGENTUM-VERTRETBARE-UMLAGE" "Bei vermietetem Wohnungseigentum gilt zwischen den Eigentümern für diese Position ein als billig beurteilter Schlüssel von 18 zu 100. Die Parteien haben keinen anderen Maßstab vereinbart." condo (.owners ownerLedger.keyId) ownerWeights,
  computedCase "WOHNUNGSEIGENTUM-UNBILLIGE-UMLAGE" "Derselbe Schlüssel von 18 zu 100 ist in diesem konkret abgeänderten Fall rechtlich als unbillig beurteilt. Die bekannte Wohnfläche der Einheit Nord führt zur Umlage nach Absatz 1." condoInadequate .area areaWeights,
  demo "WOHNUNGSEIGENTUM-BILLIGKEIT-OFFEN" "Der maßgebliche Schlüssel zwischen den Eigentümern ist bekannt. Seine Billigkeit für die bezeichnete Position ist noch offen." ({condo with ownership := .condominium {ownerLedger with keyCompliesWithEquitableDiscretion := .unknown}} : DefaultAllocation).findings,
  computedCase "GEWICHT-DOPPELT" "Für die Einheit Nord wurden 17 und 62 Quadratmeter im selben maßgeblichen Gewichtsregister angegeben. Der Verteilungsmaßstab steht fest. Die Höhe bleibt wegen des widersprüchlichen Registers offen." ordinary .area {areaWeights with weights := ⟨pool.unit,.found 17,.yes⟩ :: areaWeights.weights},
  computedCase "EXAKTE-CENTBRUECHE" "Ein Drittel der festgestellten Flächeneinheiten entfällt auf Nord. Die umlagefähige Position beträgt 1.000 EUR. Für diesen Fall ist allein die exakte Quote zu berechnen." {ordinary with pool := {pool with allCostCents := .found 100000}} .area (weights .area 1 2 "Flächeneinheit"),
  changeCase "UMSTELLUNG-VOR-BEGINN" "Die Vermieterin gibt die lesbare und dauerhaft speicherbare Änderungserklärung am 20. Dezember 2025 ab. Sie erreicht den Mieter am 30. Dezember. Die Erklärung betrifft die tatsächlich erfasste Verbrauchsgröße und genau die bezeichnete Kostenkomponente." announced,
  changeCase "UMSTELLUNG-BEI-BEGINN" "Die Änderungserklärung wird rechtlich erst mit Beginn der Abrechnungsperiode am 1. Januar 2026 wirksam. Die Abgabe erfolgte im Dezember." announcedTooLate,
  changeCase "UMSTELLUNG-NUR-MUENDLICH" "Die Erklärung genügt der gesetzlichen Textform ausdrücklich nicht. Die Frist allein trägt die Umstellung deshalb nicht." announcedOral,
  changeCase "UMSTELLUNG-FREMDER-ADRESSAT" "Die Zugangsakte nennt eine andere Mieterin. Zugang an Kilian für die konkret bezeichnete Kostenkomponente bleibt offen." announcedRecipientUnknown,
  demo "INKLUSIVMIETE-HERABGESETZT" "Von der ursprünglich vereinbarten Miete über 700 EUR entfallen 35 EUR auf die rechtlich bezeichnete Kostenkomponente. Deren Umstellung ist wirksam." (included.findings pool announced clearance coldWater),
  demo "KOSTEN-WAREN-NICHT-ENTHALTEN" "Die wirksam umgestellte Kostenkomponente war ausdrücklich kein Teil der zuvor vereinbarten Miete." (({included with legallyIncludedInTheOldRent := .no} : IncludedExpense).findings pool announced clearance coldWater),
  demo "INKLUSIVANTEIL-OFFEN" "Die Kostenkomponente war in der Miete enthalten und wurde wirksam umgestellt. Der ihr zuzurechnende bisherige Kostenanteil ist noch offen." (({included with correspondsToPreviouslyIncludedAmountCents := .unknown} : IncludedExpense).findings pool announced clearance coldWater),
  demo "NACHTEILIGE-KLAUSEL" "Die in diesem Vertrag vereinbarte Klausel weicht zum Nachteil des Mieters von § 556a Abs. 2 ab." [badClause.ineffectiveness lease evaluation],
  demo "KLAUSEL-OHNE-NACHTEIL" "Die rechtlich geprüfte Klausel weicht ausdrücklich nicht zum Nachteil des Mieters von § 556a Abs. 2 ab." [({badClause with deviatesFromParagraphTwoToTenantsDisadvantage := .no} : AllocationDeviation).ineffectiveness lease evaluation]
]

end Examples

def package : Package := ⟨"lease-operating-cost-allocation", "Umlagemaßstäbe, Änderung und Wohnungseigentum § 556a BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseOperatingCostAllocation
