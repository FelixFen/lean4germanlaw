import GermanLegalLean.Statutes.BGB.AccruedGainsClaim

namespace GermanLegalLean.BGB.AccruedGainsCredit

open FamilySupport AccruedGainsValuation AccruedGainsClaim
open MarriageImpediments (Key)
open KinshipAndParentage (Event)
open Std.Internal (Rat mkRat)

abbrev creditedSource := "bgb.1380.1.1.credit-of-inter-vivos-transfer-with-that-designation"
abbrev presumedDesignationSource := "bgb.1380.1.2.presumption-in-doubt-when-value-exceeds-occasional-gifts"
abbrev increaseSource := "bgb.1380.2.1.add-value-to-gains-of-the-giving-spouse"
abbrev timeValueSource := "bgb.1380.2.2.value-of-transfer-at-time-of-transfer"

structure CustomaryComparison where
  amount : Option Nat := none
  unit : String
  usualOccasionalGiftsInCircumstances : Evidence := .unknown
  deriving Repr

inductive CreditDesignation where
  | express (allocationToThisClaim : Evidence)
  | doubtful (genuineDoubt : Evidence) (comparison : CustomaryComparison)
  | unknown | disputed
  deriving Repr

structure AdvanceTransfer where
  marriage : Key
  claim : String
  id : String
  donor : String
  recipient : String
  transfer : Event
  object : String
  atTransferValue : Amount
  transferredByInterVivosTransaction : Evidence := .unknown
  designation : CreditDesignation := .unknown
  deriving Repr

def AdvanceTransfer.bound (a : AdvanceTransfer) (c : ClaimReview) (source : String) : Guard := .all [
  c.bound source,
  .check "Zuwendung und bestimmter Anspruch betreffen dieselben Ehegatten und genau diese Ausgleichsforderung"
    (a.marriage == c.debtor.schedule.scope.marriage && a.claim == c.id &&
      a.donor == c.debtor.schedule.scope.person && a.recipient == c.creditor.schedule.scope.person &&
      !a.id.isEmpty && !a.object.isEmpty),
  a.transfer.byCutoff source "Die konkret bezeichnete Zuwendung ist bis zum Prüfzeitpunkt bewirkt"
    c.debtor.schedule.regime.marriage.asOf,
  (match a.transfer.time,c.debtor.schedule.termination.ended.time with
  | some givenAt,some endedAt =>
    if givenAt == endedAt then gap source "Bei gleicher Zeitmarke ist die Reihenfolge von Zuwendung und Entstehung der Ausgleichsforderung geklärt"
    else .check "Die Zuwendung wurde vor Entstehung der Ausgleichsforderung bewirkt" (givenAt < endedAt)
  | _,_ => gap source "Zuwendungszeitpunkt und Entstehung der Ausgleichsforderung sind zeitlich zugeordnet"),
  fact source "Die bezeichnete Zuwendung stammt aus einem Rechtsgeschäft unter Lebenden"
    a.transferredByInterVivosTransaction]

def AdvanceTransfer.valued (a : AdvanceTransfer) (c : ClaimReview) : Guard :=
  let value := a.atTransferValue
  let source := timeValueSource
  .all [
    a.bound c source,
    (match a.transfer.time with
    | some t => .check "Wert ist genau zum Zeitpunkt der Zuwendung ermittelt" (t == value.assessedAt)
    | none => gap source "Der rechtlich maßgebliche Zeitpunkt der Zuwendung ist bestimmt"),
    .check "Bewertung der Zuwendung steht auf der Grundlage der beteiligten Zugewinnrechnungen"
      (value.comparisonUnit == c.debtor.schedule.scope.comparisonUnit),
    match value.amount with
    | some amount => fact source s!"Wert dieser Zuwendung zur Bewirkung: {amount} {value.comparisonUnit}"
        value.amountAndComparisonBasisEstablished
    | none => gap source "Ein Wert zur Zeit der Zuwendung liegt vor"]

def AdvanceTransfer.presumed (a : AdvanceTransfer) (c : ClaimReview) : Guard :=
  match a.designation with
  | .doubtful evidence standard => .all [
    a.valued c,
    fact presumedDesignationSource "Die Bestimmung über die Anrechnung ist nach Prüfung zweifelhaft" evidence,
    .check "Das Gelegenheitsgeschenk und diese Zuwendung werden auf derselben Wertgrundlage verglichen"
      (standard.unit == a.atTransferValue.comparisonUnit),
    fact presumedDesignationSource "Der Vergleichsbetrag entspricht den nach den Lebensverhältnissen dieser Ehegatten üblichen Gelegenheitsgeschenken"
      standard.usualOccasionalGiftsInCircumstances,
    match a.atTransferValue.amount,standard.amount with
    | some actual,some customary => .check s!"Die Zuwendung ({actual}) übersteigt ein übliches Gelegenheitsgeschenk ({customary})"
        (customary < actual)
    | _,_ => gap presumedDesignationSource "Der Wertvergleich der Zuwendung und des üblichen Gelegenheitsgeschenks ist ermittelt"]
  | .unknown => gap presumedDesignationSource "Die Bestimmung über die Anrechnung wurde auf Zweifel geprüft"
  | .disputed => fact presumedDesignationSource "Die Bestimmung über die Anrechnung ist streitig" .disputed
  | .express _ => .bottom

def AdvanceTransfer.allocated (a : AdvanceTransfer) (c : ClaimReview) : Guard := .all [
  a.bound c creditedSource,
  match a.designation with
  | .express evidence => fact creditedSource "Bei der Zuwendung hat der zuwendende Ehegatte Anrechnung auf diese Forderung bestimmt" evidence
  | _ => a.presumed c]

def AdvanceTransfer.creditAmount (a : AdvanceTransfer) (c : ClaimReview) : Option Nat :=
  if (a.allocated c).established false then some 0
  else if (Guard.all [a.allocated c,a.valued c]).established then a.atTransferValue.amount
  else none

def AdvanceTransfer.rules (a : AdvanceTransfer) (c : ClaimReview) : List (Branch String) :=
  let target := c.subject ++ " / " ++ a.id ++ " / " ++ a.object
  [emit "zuwendung-auf-die-ausgleichsforderung-anzurechnen" target
    "Die bezeichnete Zuwendung ist auf die konkret geprüfte Ausgleichsforderung anzurechnen."
    [creditedSource] (a.allocated c) a.transfer.time,
   emit "anrechnungsbestimmung-wegen-ueblicher-gelegenheitsgeschenke-vermutet" target
    "Bei zweifelhafter Bestimmung wird die Anrechnung wegen des übersteigenden Werts vermutet."
    [presumedDesignationSource] (a.presumed c) a.transfer.time,
   emit "zuwendung-zum-zeitpunkt-ihrer-bewirkung-bewertet" target
    "Der Wert der Zuwendung wird zum Zeitpunkt ihrer Bewirkung bestimmt."
    [timeValueSource] (a.valued c) a.transfer.time]

structure CreditCalculation where
  underlying : ClaimReview
  transfers : List AdvanceTransfer
  relevantTransfersCompletelyReviewed : Evidence := .unknown
  deriving Repr

def CreditCalculation.scopedTransfers (r : CreditCalculation) : List AdvanceTransfer :=
  let c := r.underlying
  r.transfers.filter (fun a => a.marriage == c.debtor.schedule.scope.marriage && a.claim == c.id &&
    a.donor == c.debtor.schedule.scope.person && a.recipient == c.creditor.schedule.scope.person)

def CreditCalculation.bound (r : CreditCalculation) : Guard := .all [
  r.underlying.bound creditedSource,
  fact creditedSource "Die für diese Forderung relevanten Zuwendungen sind vollständig festgestellt"
    r.relevantTransfersCompletelyReviewed,
  if (r.scopedTransfers.map (·.id)).Nodup then .top
  else fact creditedSource "Der Ausgleichsakte ist dieselbe Zuwendung mehrfach zugeordnet" .disputed,
  .all (r.scopedTransfers.map (fun a => .any [.deny (a.allocated r.underlying),.all [a.allocated r.underlying,a.valued r.underlying]]))]

def CreditCalculation.credits (r : CreditCalculation) : Option Nat := do
  if r.bound.established then return (← r.scopedTransfers.mapM (·.creditAmount r.underlying)).sum
  else none

def CreditCalculation.distinctAdjustments (r : CreditCalculation) : Guard :=
  let c := r.underlying
  let schedule := c.debtor.schedule
  .all (r.scopedTransfers.map fun a =>
    if (a.allocated c).established then .all [
      (match a.transfer.time,schedule.closingAt with
      | some transferred,some closing =>
        if transferred ≤ closing then .top else
          gap increaseSource "Auswirkung der nach dem Berechnungsstichtag bewirkten Zuwendung auf diese Zugewinnrechnung ist rechtlich geklärt"
      | _,_ => gap increaseSource "Zuwendung und maßgeblicher Berechnungsstichtag sind zeitlich eingeordnet"),
      .all (c.debtor.loss.filterMap fun loss =>
        if loss.id != a.id || loss.contribution schedule == some 0 then none
        else some (gap increaseSource s!"Die Zuwendung {a.id} ist auch als Vermögensminderung nach § 1375 erfasst. Ihre einmalige betragsmäßige Behandlung ist geklärt"))]
    else .top)

def CreditCalculation.donorsGain (r : CreditCalculation) : Option Nat := do
  if r.distinctAdjustments.established then
    let gift ← r.credits
    let original ← r.underlying.debtor.gain
    return original + gift
  else none

def CreditCalculation.nominalAfterDonorAdjustment (r : CreditCalculation) : Option Rat := do
  let gain ← r.donorsGain
  let less ← r.underlying.creditor.gain
  return mkRat (Int.ofNat (gain - less)) 2

def CreditCalculation.remaining (r : CreditCalculation) : Option Rat := do
  let nominal ← r.nominalAfterDonorAdjustment
  let alreadyGiven ← r.credits
  let applied := nominal - mkRat (Int.ofNat alreadyGiven) 1
  if applied ≤ 0 then some 0 else
    let cap ← r.underlying.ceiling
    let maximum := mkRat (Int.ofNat cap) 1
    if nominal ≤ maximum then some applied
    else if alreadyGiven == 0 || cap == 0 then some maximum
    else none

def CreditCalculation.rules (r : CreditCalculation) : List (Branch String) :=
  let label := fun subject (amount : Option Nat) =>
    match amount with
    | some value => s!"{subject} beträgt {value} {r.underlying.debtor.schedule.scope.comparisonUnit}."
    | none => s!"Der Betrag für {subject} ist offen."
  let result := match r.remaining with
    | some value => s!"Nach Anrechnung und Prüfung der Betragsgrenze verbleiben {value} {r.underlying.debtor.schedule.scope.comparisonUnit}."
    | none => "Die Restforderung hängt unter anderem von der vollständigen Zuordnung der Zuwendungen und der Betragsgrenze ab."
  [emit "angerechnete-betraege-erhoehen-den-zugewinn-des-zuwendenden" r.underlying.subject
    (label "Der für die Ausgleichsrechnung angepasste Zugewinn des zuwendenden Ehegatten" r.donorsGain)
    [increaseSource] (.all [r.bound,r.distinctAdjustments,
      if r.donorsGain.isSome then .top else gap increaseSource "Der bereinigte Zugewinn ist vollständig berechnet"])
    r.underlying.debtor.schedule.closingAt,
   emit "restanspruch-nach-anrechnung-der-zuwendung" r.underlying.subject result
    [creditedSource,increaseSource] (.all [r.bound,r.distinctAdjustments,
      if r.remaining.isSome then .top else .all [r.underlying.ceilingBasis,
        gap creditedSource "Rechenfolge und Beträge von Anrechnung und Höchstgrenze sind für diese Kombination rechtlich geklärt"]])
    r.underlying.debtor.schedule.termination.ended.time] ++
  r.transfers.flatMap (·.rules r.underlying)

end GermanLegalLean.BGB.AccruedGainsCredit
