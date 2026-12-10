import GermanLegalLean.Statutes.BGB.HeatPumpRentCosts

namespace GermanLegalLean.BGB.FundedHeatingRentIncrease

open AvoidanceGrounds (Observation)
open ModernisationRentIncrease (Review fact gap finding cents)
open Obligations (Datum)
open ResidentialRentAgreements (Scope ProtectedRentClause)
open Std.Internal (Rat mkRat)

abbrev fundedSource := "bgb.559e.1.1.eligible-heating-with-third-party-funds"
abbrev rateSource := "bgb.559e.1.1.ten-percent-after-third-party-funds"
abbrev fallbackSource := "bgb.559e.1.2.ordinary-route-when-eligible-but-not-funded"
abbrev maintenanceSource := "bgb.559e.2.1.fifteen-percent-maintenance-deduction"
abbrev section43Source := "bgb.559e.2.2.no-flat-deduction-for-section-43-costs"
abbrev heatingCapSource := "bgb.559e.3.1.fifty-cents-per-square-metre-over-six-years"
abbrev combinedCapSource := "bgb.559e.3.2.ordinary-caps-for-combined-increases"
abbrev correspondingSource := "bgb.559e.4.1.corresponding-application-of-listed-rules"
abbrev protectedSource := "bgb.559e.5.1.adverse-agreement-ineffective"

inductive FundingEvidence where
  | taken (positionId : String) (legallyQualifies : Evidence)
  | notFunded (fileComplete : Evidence)
  | unknown | disputed
  deriving Repr

structure MaintenanceSplit where
  section43GrossCents : Datum Nat := .unknown
  section43LegallyRecoverableCents : Datum Nat := .unknown
  allocatedToThisDwellingAndMeasure : Evidence := .unknown
  deriving Repr

def MaintenanceSplit.costsAfterMaintenance (m : MaintenanceSplit) (gross : Nat) : Option Rat := do
  let section43 ← m.section43GrossCents.value?
  if m.allocatedToThisDwellingAndMeasure != .yes || section43 > gross then none
  else
    let remaining := cents (gross - section43) * mkRat 85 100
    if section43 == 0 then some remaining
    else do
      let eligible ← m.section43LegallyRecoverableCents.value?
      if eligible ≤ section43 then some (remaining + cents eligible) else none

inductive HeatPumpEvidence where
  | outsideSection559f (established : Evidence)
  | assessed (review : HeatPumpRentCosts.Review) (building : HeatPumpRentCosts.BuildingFile)
      (proofs : HeatPumpRentCosts.ProofFile) (costs : HeatPumpRentCosts.AllocatedCosts)
  | unknown
  deriving Repr

structure Assessment where
  rent : Review
  dateGoverningApplicableLaw : Datum Deadlines.Date := .unknown
  selectedVersionAppliesToThisIncrease : Evidence := .unknown
  eligibleInPrincipleForPublicGrant : Evidence := .unknown
  funding : FundingEvidence := .unknown
  maintenance : MaintenanceSplit
  heatPump : HeatPumpEvidence := .unknown
  alsoEntitledUnder559 : Evidence := .unknown
  deriving Repr

def Assessment.scope (a : Assessment) (s : Scope) : Guard := .all [
  a.rent.works.completed s, a.rent.increase.bound a.rent.works,
  a.rent.works.measure.category s.lease .heating,
  a.dateGoverningApplicableLaw.checked "Rechtlich maßgeblicher Stichtag für die Erhöhung" [fundedSource] fun day =>
    .all [
      .check "Die Neufassung des § 559e Abs. 2 gilt ab dem 29. Juli 2026" ((compare date("2026-07-29") day).isLE),
      .check "Der maßgebliche Stichtag ist bis zur Bewertung erreicht" ((compare day s.atTime.day).isLE)],
  fact fundedSource "Die ausgewiesene Fassung gilt zeitlich für dieses Vorhaben und diese Erhöhung"
    a.selectedVersionAppliesToThisIncrease,
  fact fundedSource "Diese Maßnahme ist dem Grunde nach für Zuschüsse aus öffentlichen Haushalten förderfähig"
    a.eligibleInPrincipleForPublicGrant]

def Assessment.fundsTaken (a : Assessment) : Guard :=
  match a.funding with
  | .taken id qualifies => .all [
    fact fundedSource "Die bezogene Drittmittelposition zählt rechtlich zu den in Anspruch genommenen Mitteln nach § 559a" qualifies,
    match (a.rent.funding.components.filter (·.id == id)) with
    | [position] => match position.adjustment a.rent.works a.rent.costs with
      | some (cost, annual) => .check "Für diese Wohnung ist ein bezifferter positiver Finanzierungsvorteil belegt"
          (decide (0 < cost) || decide (0 < annual))
      | none => gap fundedSource "Der belegte Vorteil gehört zur konkreten Wohnung und Modernisierung"
    | _ => gap fundedSource "Die bezogene Drittmittelposition ist der Finanzierungsakte eindeutig zugeordnet"]
  | .notFunded .yes => fact fundedSource "Für die Maßnahme erfolgt nach vollständiger Akte eine Förderung" .no
  | .notFunded .disputed | .disputed => fact fundedSource "Die Förderlage ist streitig" .disputed
  | _ => gap fundedSource "Ob eine Förderung erfolgt oder einschlägige Drittmittel in Anspruch genommen sind"

def Assessment.funded (a : Assessment) (s : Scope) : Guard :=
  .all [a.scope s, a.fundsTaken]

def Assessment.fallback (a : Assessment) (s : Scope) : Guard :=
  .all [a.scope s,
    match a.funding with
    | .notFunded .yes => .top
    | .notFunded .disputed | .disputed => fact fallbackSource "Ausbleiben einer Förderung ist streitig" .disputed
    | .taken _ .yes => .bottom
    | _ => gap fallbackSource "Nachgewiesenes Ausbleiben einer Förderung",
    a.rent.works.permits s]

def Assessment.allocatedCosts (a : Assessment) : Option Nat := do
  let share ← a.rent.costs.share?
  if (a.rent.costs.assigned a.rent.works).established then some share.spentShareCents else none

def Assessment.fullCostBasis (a : Assessment) (s : Scope) : Guard :=
  match a.heatPump with
  | .unknown => gap rateSource "Ob § 559f den Kostenansatz für diese Heizungsmodernisierung beschränkt"
  | .outsideSection559f supported =>
      fact rateSource "Die Kosten der Maßnahme fallen nicht unter die Wärmepumpenprüfung nach § 559f" supported
  | .assessed review building proofs costs =>
      if review.route != .special559e || review.works.measure.ref != a.rent.works.measure.ref ||
          !ModernisationRentIncrease.sameMoment review.context.atTime s.atTime then
        gap rateSource "Die Wärmepumpenprüfung muss denselben Erhöhungsweg, dieselbe Maßnahme und denselben Bewertungszeitpunkt betreffen"
      else
        let linked := { review with context := s, works := a.rent.works }
        let (supported, amount) := linked.fullCostBasis building proofs costs
        .all [supported, match amount, a.allocatedCosts with
          | some eligible, some gross => .check "Belegter voller Wärmepumpenbetrag und zugeordnete Wohnungskosten stimmen überein"
              (decide (eligible = cents gross))
          | _, _ => gap rateSource "Übereinstimmende volle Wärmepumpen- und Wohnungskosten"]

def Assessment.annualAmount (a : Assessment) (s : Scope) : Option Rat := do
  if !(a.funded s).established || !(a.fullCostBasis s).established then none
  else
    let gross ← a.allocatedCosts
    let adjusted ← a.maintenance.costsAfterMaintenance gross
    let (costCovered, annualDeduction) ← a.rent.funding.adjustments a.rent.works a.rent.costs
    let net := (adjusted - costCovered) * mkRat 10 100 - annualDeduction
    return if net < 0 then 0 else net

private def smaller (left right : Rat) : Rat :=
  if left ≤ right then left else right

def Assessment.monthlyCap (a : Assessment) : Option Rat := do
  let heating ← a.rent.caps.heatingRemainder a.rent.increase
  match a.alsoEntitledUnder559 with
  | .no => some heating
  | .yes => return smaller heating (← a.rent.caps.generalRemainder a.rent.increase)
  | _ => none

def Assessment.amountFits (a : Assessment) (s : Scope) : Guard :=
  .all [a.funded s,
    a.rent.increase.monthlyCents.checked "Bezifferter Monatsmehrbetrag dieser Erhöhung" [rateSource] fun amount =>
      match a.annualAmount s, a.monthlyCap with
      | some annual, some cap => .check "Der positive Mehrbetrag bleibt innerhalb des Umlagebetrags und der einschlägigen Kappung"
          (0 < amount && decide (cents amount ≤ smaller (annual / 12) cap))
      | _, _ => gap rateSource "Belegte Kosten einschließlich § 559f, Drittmittel und einschlägige Kappungsgrenzen"]

def Assessment.correspondingRules (a : Assessment) (s : Scope) : Guard :=
  .all [a.funded s, a.rent.costs.assigned a.rent.works,
    a.rent.hardship.permits a.rent.increase a.rent.works s]

private def amountFinding (source label : String) (amount : Option Rat) : String × Guard :=
  match amount with
  | some value => (s!"{label}: {value} Cent", .top)
  | none => (label, gap source "Rechtlich und betragsmäßig zugeordnete Eingaben der Berechnung")

def Assessment.findings (a : Assessment) (s : Scope) : List (Branch String) :=
  let subject := a.rent.works.project.lease.subject ++ " · " ++ a.rent.increase.id
  let funded := a.funded s
  let (annual, annualKnown) := amountFinding rateSource "Jahresbetrag nach Abzug der Drittmittel" (a.annualAmount s)
  let (heat, heatKnown) := amountFinding heatingCapSource "Rest der besonderen Heizungsgrenze im Monat"
    (a.rent.caps.heatingRemainder a.rent.increase)
  let (combined, combinedKnown) := amountFinding combinedCapSource "Rest bei gleichzeitig einschlägigen allgemeinen und besonderen Grenzen"
    (a.monthlyCap)
  let split := a.maintenance
  let relevantSection43 := match a.allocatedCosts, split.section43GrossCents.value? with
    | some gross, some section43 => .check "§ 43 GModG ist einem positiven Teil des Wohnungsbetrags zugeordnet"
        (0 < section43 && section43 ≤ gross)
    | _, _ => gap section43Source "Der dem § 43 GModG zugeordnete Teil der Kosten"
  let flatApplies := match a.allocatedCosts, split.section43GrossCents.value? with
    | some gross, some section43 => .check "Ein Teil des Wohnungsbetrags fällt unter den Pauschalabzug" (section43 < gross)
    | _, _ => gap maintenanceSource "Kosten außerhalb des § 43 GModG"
  let splitVerified := fact section43Source "Beide Kostenanteile betreffen die konkrete Wohnung und Modernisierung"
    split.allocatedToThisDwellingAndMeasure
  [finding "funded-heating-route" [fundedSource] subject "Geförderter Erhöhungsweg nach § 559e Abs. 1 Satz 1" funded,
   finding "funded-heating-fallback" [fallbackSource] subject "Bei ausbleibender Förderung kommt der Weg nach § 559 in Betracht"
     (a.fallback s),
   finding "funded-heating-annual-amount" [rateSource] subject annual (.all [funded, annualKnown]),
   finding "funded-heating-amount-fits" [rateSource] subject "Der geltend gemachte Monatsbetrag wahrt die berechneten Höchstgrenzen"
     (a.amountFits s),
   finding "funded-heating-flat-maintenance" [maintenanceSource] subject "15 Prozent pauschaler Erhaltungsabzug für den betroffenen Kostenanteil"
     (.all [funded, splitVerified, flatApplies]),
   finding "funded-heating-section-43" [section43Source] subject "Für diesen Kostenanteil entfällt die 15-Prozent-Pauschale"
     (.all [funded, splitVerified, relevantSection43]),
   finding "funded-heating-six-year-limit" [heatingCapSource] subject heat (.all [funded, heatKnown]),
   finding "funded-heating-combined-limit" [combinedCapSource] subject combined
     (.all [funded, fact combinedCapSource "Daneben besteht ein Erhöhungsrecht nach § 559 Abs. 1" a.alsoEntitledUnder559, combinedKnown]),
   finding "funded-heating-corresponding-rules" [correspondingSource] subject
     "Kostenverteilung und wirtschaftliche Härte sind geprüft. §§ 559b bis 559d sind entsprechend heranzuziehen."
     (a.correspondingRules s)]

def protectedClause (p : ProtectedRentClause) (s : Scope) : Branch String :=
  finding "funded-heating-adverse-agreement" [protectedSource]
    (p.agreement.lease.subject ++ " · " ++ p.agreement.id)
    "Die zum Nachteil des Mieters von § 559e abweichende Vereinbarung ist unwirksam"
    (p.ineffectiveUnder s protectedSource)

end GermanLegalLean.BGB.FundedHeatingRentIncrease
