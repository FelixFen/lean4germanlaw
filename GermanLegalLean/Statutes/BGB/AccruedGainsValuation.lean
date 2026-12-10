import GermanLegalLean.Statutes.BGB.MaritalPropertyAdministration

namespace GermanLegalLean.BGB.AccruedGainsValuation

open FamilySupport MaritalPropertyAdministration
open MarriageImpediments (Key)

abbrev entryValueSource := "bgb.1376.1.1.value-at-entry-into-regime"
abbrev acquisitionValueSource := "bgb.1376.1.1.value-at-privileged-acquisition"
abbrev endingValueSource := "bgb.1376.2.1.value-at-ending-cutoff"
abbrev lossValueSource := "bgb.1376.2.1.value-at-moment-of-loss"
abbrev debtValueSource := "bgb.1376.3.1.corresponding-valuation-of-debts"
abbrev farmYieldSource := "bgb.1376.4.1.farm-valued-on-sustainable-yield-when-conditions-met"
abbrev farmValuationReference := "bgb.1376.4.1.apply-2049-2-to-farm-yield"

structure Scope where
  marriage : Key
  person : String
  comparisonUnit : String
  deriving BEq, Repr

inductive ClosingCutoff where
  | termination (isDefinitiveForThisCalculation : Evidence)
  | divorceProceeding (pendingAt : Tick) (controlsThisCalculationUnder1384 : Evidence)
  | earlyApplication (filedAt : Tick) (controlsThisCalculationUnder1387 : Evidence)
  | unknown | disputed
  deriving Repr

structure Schedule where
  scope : Scope
  regime : Regime
  termination : EndOfRegime
  entryAt : Tick
  establishedEntryIntoThisRegime : Evidence := .unknown
  cutoff : ClosingCutoff := .unknown
  deriving Repr

def Schedule.start (s : Schedule) (source : String) : Guard := .all [
  s.regime.operative source,
  .check "Geprüft werden dieser Ehegatte in derselben Ehe und eine einheitlich bezeichnete Vergleichseinheit"
    (s.scope.marriage == s.regime.marriage.marriage && s.scope.marriage.contains s.scope.person &&
      !s.scope.comparisonUnit.isEmpty),
  .check "Eintritt in diesen Güterstand liegt zwischen Eheschließung und Befund zu seinem Bestand"
    (s.regime.marriedAt ≤ s.entryAt && s.entryAt ≤ s.regime.regimeReviewAt),
  fact source "Der konkrete Beginn dieses Güterstands an der angegebenen Zeitmarke ist rechtlich ermittelt"
    s.establishedEntryIntoThisRegime]

def Schedule.closingAt (s : Schedule) : Option Tick :=
  match s.cutoff with
  | .termination _ => s.termination.ended.time
  | .divorceProceeding pendingAt _ => some pendingAt
  | .earlyApplication filedAt _ => some filedAt
  | .unknown | .disputed => none

def Schedule.finish (s : Schedule) (source : String) : Guard := .all [
  s.start source,s.termination.equalizationApplies s.regime,
  match s.cutoff,s.termination.ended.time with
  | .termination e,some endedAt => .all [
    .check "Beendigung des Güterstands liegt innerhalb der abgegrenzten Folgezeit" (s.entryAt < endedAt),
    fact source "Der rechtliche Stichtag zur Berechnung entspricht der tatsächlichen Beendigung" e]
  | .divorceProceeding pendingAt e,some endedAt => .all [
    .check "Rechtshängigkeit liegt im Zeitraum seit Eintritt in den Güterstand bis zu dessen Beendigung"
      (s.entryAt ≤ pendingAt && pendingAt ≤ endedAt),
    fact source "Im konkreten Scheidungsfall tritt nach § 1384 die belegte Rechtshängigkeit an die Stelle der Beendigung" e]
  | .earlyApplication filedAt e,some endedAt => .all [
    .check "Der Antrag ist seit Eintritt in den Güterstand bis zu dessen vorzeitiger Beendigung gestellt"
      (s.entryAt ≤ filedAt && filedAt ≤ endedAt),
    fact source "Bei der vorzeitigen Aufhebung tritt nach § 1387 der belegte Zeitpunkt der maßgeblichen Antragstellung an die Stelle der Beendigung" e]
  | .disputed,_ => fact source "Der rechtliche Berechnungsstichtag ist streitig" .disputed
  | _,_ => gap source "Der rechtliche Berechnungsstichtag und das tatsächliche Güterstandsende sind bestimmt"]

inductive ReferencePoint where
  | entry | privilegedAcquisition (receivedAt : Tick) | closing | depletion (occurredAt : Tick)
  deriving Repr

def ReferencePoint.source : ReferencePoint → String
  | .entry => entryValueSource
  | .privilegedAcquisition _ => acquisitionValueSource
  | .closing => endingValueSource
  | .depletion _ => lossValueSource

def ReferencePoint.mark (r : ReferencePoint) (s : Schedule) : Option Tick :=
  match r with
  | .entry => some s.entryAt
  | .privilegedAcquisition receivedAt => some receivedAt
  | .closing => s.closingAt
  | .depletion occurredAt => some occurredAt

def ReferencePoint.guard (r : ReferencePoint) (s : Schedule) (recordedAt : Tick) : Guard := .all [
  (match r with
    | .entry | .privilegedAcquisition _ => s.start r.source
    | .closing | .depletion _ => s.finish r.source),
  match r.mark s with
  | some atTime =>
    .check "Bewertung bezieht sich auf die gesetzlich zugeordnete Zeitmarke" (recordedAt == atTime)
  | none => gap r.source "Die gesetzlich maßgebliche Bewertungszeit ist bestimmt"]

structure Amount where
  assessedAt : Tick
  comparisonUnit : String
  amount : Option Nat := none
  amountAndComparisonBasisEstablished : Evidence := .unknown
  deriving Repr

def Amount.bound (a : Amount) (s : Schedule) (r : ReferencePoint) : Guard := .all [
  r.guard s a.assessedAt,
  .check "Der Bewertungsbeleg verwendet die Vergleichseinheit des zugehörigen Berechnungsfalls"
    (a.comparisonUnit == s.scope.comparisonUnit),
  (match a.amount with
  | some value => fact r.source s!"Für den Stichtagswert sind {value} {a.comparisonUnit} auf dieser Vergleichsgrundlage ermittelt"
      a.amountAndComparisonBasisEstablished
  | none => gap r.source "Ein Betrag auf der bezeichneten Vergleichsgrundlage liegt vor")]

inductive ExpectedOperation where
  | byOwner (willContinue willResume : Evidence)
  | byDescendant (person : String) (descent willContinue willResume : Evidence)
  | notExpected (confirmed : Evidence)
  | unknown | disputed
  deriving Repr

def ExpectedOperation.supports (e : ExpectedOperation) (owner : String) : Guard :=
  let source := farmYieldSource
  match e with
  | .byOwner continuing resuming => .any [
    fact source "Die Weiterführung durch den Eigentümer kann erwartet werden" continuing,
    fact source "Die Wiederaufnahme durch den Eigentümer kann erwartet werden" resuming,
    gap source "Eine sonstige gesetzlich erfasste Betriebsführung ist geprüft"]
  | .byDescendant person descendant continuing resuming => .any [
    .all [.check "Die benannte Person für die erwartete Betriebsführung ist vom Eigentümer verschieden"
        (!person.isEmpty && person != owner),
      fact source "Die benannte Person ist ein Abkömmling des Eigentümers" descendant,
      .any [fact source "Die Weiterführung durch diesen Abkömmling kann erwartet werden" continuing,
        fact source "Die Wiederaufnahme durch diesen Abkömmling kann erwartet werden" resuming]],
    gap source "Eine sonstige gesetzlich erfasste Betriebsführung ist geprüft"]
  | .notExpected .yes => fact source "Die gesetzlich bezeichnete künftige Betriebsführung kann erwartet werden" .no
  | .notExpected .disputed => fact source "Die künftige Betriebsführung ist streitig" .disputed
  | .notExpected _ => gap source "Die gesetzlich bezeichnete künftige Betriebsführung ist geprüft"
  | .unknown => gap source "Die gesetzlich bezeichnete künftige Betriebsführung ist geprüft"
  | .disputed => fact source "Die künftige Betriebsführung ist streitig" .disputed

structure FarmReview where
  scope : Scope
  enterprise : String
  claim : String
  isAgriculturalOrForestryEnterprise : Evidence := .unknown
  enterpriseTracedToOpeningAssets : Evidence := .unknown
  enterpriseTracedToClosingAssets : Evidence := .unknown
  ownerIsSubjectToClaimUnder1378_1 : Evidence := .unknown
  operation : ExpectedOperation := .unknown
  deriving Repr

def FarmReview.qualifies (f : FarmReview) (s : Schedule) (asset : String) : Guard :=
  if f.scope != s.scope || f.enterprise != asset || f.enterprise.isEmpty || f.claim.isEmpty then
    gap farmYieldSource "Betrieb, Eigentümer und konkret erhobene Ausgleichsforderung sind demselben Fall zugeordnet"
  else .all [
    s.finish farmYieldSource,
    fact farmYieldSource "Gegenstand ist ein land- oder forstwirtschaftlicher Betrieb" f.isAgriculturalOrForestryEnterprise,
    fact farmYieldSource "Derselbe Betrieb ist Bestandteil des maßgeblichen Anfangsvermögens" f.enterpriseTracedToOpeningAssets,
    fact farmYieldSource "Derselbe Betrieb ist Bestandteil des maßgeblichen Endvermögens" f.enterpriseTracedToClosingAssets,
    fact farmYieldSource s!"Der Eigentümer wird aus der zugeordneten Ausgleichsforderung {f.claim} nach § 1378 Absatz 1 in Anspruch genommen"
      f.ownerIsSubjectToClaimUnder1378_1,
    f.operation.supports s.scope.person]

structure YieldReview where
  value : Amount
  previousEconomicPurpose : String
  sustainableNetUnderProperManagement : Evidence := .unknown
  deriving Repr

def YieldReview.established (y : YieldReview) (s : Schedule) (r : ReferencePoint) : Guard := .all [
  y.value.bound s r,
  .check "Bisherige wirtschaftliche Bestimmung des Betriebs ist bezeichnet" !y.previousEconomicPurpose.isEmpty,
  fact farmValuationReference "Der Ertragswert wurde aus dem nachhaltig erzielbaren Reinertrag bei ordnungsmäßiger Bewirtschaftung nach der bisherigen Zweckbestimmung abgeleitet"
    y.sustainableNetUnderProperManagement]

inductive AssetValue where
  | ordinary (amount : Amount)
  | enterprise (review : FarmReview) (ordinary : Amount) (yieldReview : YieldReview)
  | enterpriseWithoutYield (review : FarmReview) (ordinary : Amount)
  deriving Repr

def AssetValue.farmReview : AssetValue → Option FarmReview
  | .ordinary _ => none
  | .enterprise review .. | .enterpriseWithoutYield review _ => some review

private def pendingYield (r : ReferencePoint) : Guard :=
  gap farmValuationReference s!"Der für {r.source} erforderliche Ertragswert dieses Betriebs ist belegt"

def AssetValue.guard (value : AssetValue) (s : Schedule) (asset : String) (r : ReferencePoint) : Guard :=
  match value with
  | .ordinary a => a.bound s r
  | .enterprise f a y =>
    let qualifies := f.qualifies s asset
    .any [.all [qualifies,y.established s r],.all [.deny qualifies,a.bound s r]]
  | .enterpriseWithoutYield f a =>
    let qualifies := f.qualifies s asset
    .any [.all [qualifies,pendingYield r],.all [.deny qualifies,a.bound s r]]

def AssetValue.value (v : AssetValue) (s : Schedule) (asset : String) (r : ReferencePoint) : Option Nat :=
  match v with
  | .ordinary a => if (a.bound s r).established then a.amount else none
  | .enterprise f a y =>
    let qualifies := f.qualifies s asset
    if (Guard.all [qualifies,y.established s r]).established then y.value.amount
    else if (Guard.all [.deny qualifies,a.bound s r]).established then a.amount
    else none
  | .enterpriseWithoutYield f a =>
    if (Guard.all [.deny (f.qualifies s asset),a.bound s r]).established then a.amount else none

private def farmRows (f : FarmReview) (requirement : Guard) (s : Schedule) (asset : String) (r : ReferencePoint) :
    List (Branch String) :=
  let qualified := f.qualifies s asset
  let subject := s.scope.marriage.marriage ++ " / " ++ s.scope.person ++ " / " ++ asset
  [emit "farm-uses-yield-in-accrued-gains-accounting" subject
    "Der land- oder forstwirtschaftliche Betrieb ist bei der Zugewinnberechnung mit dem Ertragswert anzusetzen."
    [farmYieldSource] qualified (r.mark s),
   emit "farm-yield-based-on-sustainable-net-under-proper-management" subject
    "Der Ertragswert ist aus dem bei ordnungsmäßiger Bewirtschaftung nachhaltig erreichbaren Reinertrag bestimmt."
    [farmValuationReference] (.all [qualified,requirement]) (r.mark s)]

def AssetValue.farmRules (value : AssetValue) (s : Schedule) (asset : String) (r : ReferencePoint) :
    List (Branch String) :=
  match value with
  | .ordinary _ => []
  | .enterprise f _ yieldReview => farmRows f (yieldReview.established s r) s asset r
  | .enterpriseWithoutYield f _ => farmRows f (pendingYield r) s asset r

end GermanLegalLean.BGB.AccruedGainsValuation
