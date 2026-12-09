import GermanLegalLean.Statutes.BGB.ConsumerLoanPrepayment

namespace GermanLegalLean.BGB.ConsumerLoanCostReduction

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanPrepayment (LoanCase PrepaymentReview ActualPrepayment)
open LoanObligations (LoanRef Money)

abbrev actualPrepaymentSource := "bgb.501.1.1.cost-reduction-after-actual-prepayment"
abbrev lenderCostsSource := "bgb.501.1.2.interest-and-only-costs-imposed-by-lender"
abbrev earlyMaturitySource := "bgb.501.2.reduce-interest-and-time-dependent-cost-after-accelerated-maturity"

private def fact (sr label : String) (e : Evidence) : Guard := .fact label e [sr]
private def mark (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def afterOrAt (later earlier : Observation) (sr label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l)
  | _, _ => fact sr label .unknown

private def strictlyAfter (later earlier : Observation) (sr label : String) : Guard :=
  match later.when?, earlier.when? with
  | some l, some e => .check label (e.noLaterThan l && !l.noLaterThan e)
  | _, _ => fact sr label .unknown

structure PlannedHorizon where
  loan : LoanRef
  forPayment : String
  endOfRelevantContractTime : Observation
  legallyRelevantRemainingTerm : Evidence := .unknown
  deriving Repr

def PlannedHorizon.scope (h : PlannedHorizon) (p : ActualPrepayment) (l : LoanCase) : Guard :=
  let sr := actualPrepaymentSource
  l.credit.context.sameLoan h.loan sr "Verbleibende Laufzeit" (
    if h.forPayment != p.paymentId then fact sr "Rechtlich bestimmte Restlaufzeit für genau diese Zahlung" .unknown
    else .all [
      fact sr "Das bezeichnete Ende bestimmt rechtlich die verbleibende Laufzeit dieses Darlehensteils"
        h.legallyRelevantRemainingTerm,
      strictlyAfter h.endOfRelevantContractTime p.fulfilledAt sr "Verbleibende Laufzeit endet nach der tatsächlichen vorzeitigen Erfüllung"])

structure EarlyMaturity where
  loan : LoanRef
  termination : String
  remainingDebt : String
  effectiveTermination : Observation
  dueAfterTermination : Observation
  wouldBeDue : Observation
  earlierMaturityLegallyCausedByTermination : Evidence := .unknown
  effectiveForTheIdentifiedRemainingDebt : Evidence := .unknown
  deriving Repr

def EarlyMaturity.scope (b : EarlyMaturity) (l : LoanCase) : Guard :=
  let sr := earlyMaturitySource
  l.credit.context.sameLoan b.loan sr "Kündigung und vorgezogene Restschuldfälligkeit" (.all [
    l.scope b.dueAfterTermination sr,
    .check "Kündigung und davon erfasste Restschuld sind konkret bezeichnet"
      (!b.termination.isEmpty && !b.remainingDebt.isEmpty),
    b.effectiveTermination.seen l.credit.context.asOf "Belegte wirksame Kündigung des bezeichneten Darlehens" [sr],
    afterOrAt b.dueAfterTermination b.effectiveTermination sr "Fälligkeit tritt frühestens mit der konkret wirksamen Kündigung ein",
    strictlyAfter b.wouldBeDue b.dueAfterTermination sr "Bezeichnete Restschuld wird vor der vereinbarten Zeit fällig",
    fact sr "Fälligkeit ist im konkret bezeichneten Umfang durch diese Kündigung rechtlich vorgezogen"
      b.earlierMaturityLegallyCausedByTermination,
    fact sr "Vorgezogene Fälligkeit betrifft genau diese Restschuld und die zugeordnete Vereinbarung"
      b.effectiveForTheIdentifiedRemainingDebt])

inductive ReductionBasis where
  | payment (review : PrepaymentReview) (actual : ActualPrepayment) (term : PlannedHorizon)
  | maturity (early : EarlyMaturity)
  deriving Repr

def ReductionBasis.source : ReductionBasis → String
  | .payment _ _ _ => actualPrepaymentSource | .maturity _ => earlyMaturitySource

def ReductionBasis.identity : ReductionBasis → String
  | .payment _ a _ => a.paymentId | .maturity m => m.termination

def ReductionBasis.boundaries : ReductionBasis → Observation × Observation
  | .payment _ a term => (a.fulfilledAt, term.endOfRelevantContractTime)
  | .maturity m => (m.dueAfterTermination, m.wouldBeDue)

def ReductionBasis.applicable (b : ReductionBasis) (l : LoanCase) : Guard :=
  match b with
  | .payment p a h => .all [a.underSection500 l p, h.scope a l]
  | .maturity m => m.scope l

inductive CostType where
  | interest | otherCost | unknown | disputed
  deriving Repr

structure CostSlice where
  loan : LoanRef
  eventId : String
  id : String
  chargeType : CostType
  begins : Moment
  ends : Moment
  cent : Nat
  legallyAttributedToExactDebtPartAndPeriod : Evidence := .unknown
  lenderImposedThisCostOnBorrower : Evidence := .unknown
  costsDependOnTimeWithinMaturityPeriod : Evidence := .unknown
  deriving Repr

def CostSlice.category (s : CostSlice) (b : ReductionBasis) : Guard :=
  let sr := b.source
  match s.chargeType with
  | .interest => fact sr "Zu berücksichtigende Zinsen im genau bezeichneten Zeitraum" .yes
  | .otherCost => match b with
    | .payment _ _ _ => fact lenderCostsSource "Der Darlehensgeber hat genau diese Kosten dem Darlehensnehmer auferlegt"
        s.lenderImposedThisCostOnBorrower
    | .maturity _ => fact earlyMaturitySource "Die weitere konkrete Kostenposition ist gemäß gestaffelter Berechnung laufzeitabhängig"
        s.costsDependOnTimeWithinMaturityPeriod
  | .unknown => fact sr "Kostenart in einem der gesetzlichen Berechnungswege ist offen" .unknown
  | .disputed => fact sr "Kostenart in einem der gesetzlichen Berechnungswege ist streitig" .disputed

def CostSlice.withinRemainingTime (s : CostSlice) (b : ReductionBasis) : Guard :=
  let sr := b.source
  if s.ends.noLaterThan s.begins then
    fact sr "Zeitbezug der zu prüfenden Teilposition ist widersprüchlich" .disputed
  else match b.boundaries.1.when?, b.boundaries.2.when? with
  | some starts, some ends =>
    if s.ends.noLaterThan starts || ends.noLaterThan s.begins then
      .check "Dieser Kostenabschnitt entfällt auf einen anderen Zeitraum" false
    else if starts.noLaterThan s.begins && s.ends.noLaterThan ends then
      .check "Teilposition entfällt innerhalb der rechtlich relevanten verbleibenden Laufzeit" true
    else fact sr "Die konkrete Position überlappt die Zeitgrenze. Ihre rechtlich zugeordneten Zeitanteile müssen getrennt belegt werden" .unknown
  | _, _ => fact sr "Grenzen der verbleibenden relevanten Laufzeit" .unknown

def CostSlice.eligible (s : CostSlice) (b : ReductionBasis) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan s.loan b.source "Aufgeteilter Kostenausschnitt" (
    if s.eventId != b.identity then
      fact b.source "Kostenposition ist für genau diesen Zahlungsvorgang oder diese Kündigung offen" .unknown
    else .all [
      .check "Eigenständige Kostenposition mit ihrer Aufteilung ist bezeichnet" !s.id.isEmpty,
      s.category b, s.withinRemainingTime b,
      fact b.source "Dieser Betrag in Eurocent betrifft ausschließlich den geprüften Darlehensteil und genau diesen Zeitraum"
        s.legallyAttributedToExactDebtPartAndPeriod])

structure CostLedger where
  loan : LoanRef
  eventId : String
  shares : List CostSlice
  allRelevantChargesInScopeReviewed : Evidence := .unknown
  sharesAreDisjointEuroCentPortions : Evidence := .unknown
  deriving Repr

def CostLedger.totalCent (a : CostLedger) (b : ReductionBasis) (l : LoanCase) : Nat :=
  (a.shares.filter fun part => (part.eligible b l).established).foldl (fun total s => total + s.cent) 0

def CostLedger.complete (a : CostLedger) (b : ReductionBasis) (l : LoanCase) : Guard :=
  l.credit.context.sameLoan a.loan b.source "Kostenermittlung im beurteilten Umfang" (
    if a.eventId != b.identity then fact b.source "Kostenermittlung für genau diesen Zahlungsvorgang oder diese Kündigung" .unknown
    else .all [
      fact b.source "Die Liste enthält alle für den konkret erfassten Darlehensteil maßgeblichen Kostenpositionen"
        a.allRelevantChargesInScopeReviewed,
      fact b.source "Es sind disjunkte und rechtlich bestimmte Teilbeträge in Eurocent belegt"
        a.sharesAreDisjointEuroCentPortions,
      if (a.shares.map (·.id)).eraseDups.length == a.shares.length then .top
      else fact b.source "Mehrere überlappende Belege tragen dieselbe Einzelpositions-ID" .disputed,
      .all (a.shares.map fun part => let g := part.eligible b l; .any [g, .deny g])])

private def branch (id text : String) (l : LoanCase) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨"consumer-loan-cost-reduction-" ++ id, refs, l.credit.context.subject, text, g, if g.established then atTime else none⟩

def costReductionBasisRule (l : LoanCase) (b : ReductionBasis) : Branch String :=
  let source := b.source
  let outcome := match b with
    | .payment _ _ _ => "Die tatsächliche vorzeitige Erfüllung nach § 500 Abs. 2 löst die Ermäßigung der Gesamtkosten entsprechend der verbleibenden Laufzeit aus."
    | .maturity _ => "Die durch Kündigung vorgezogene Fälligkeit löst eine Ermäßigung von Zinsen und sonstigen laufzeitabhängigen Kosten für die anschließende Zeit aus."
  branch "reduction-basis" outcome l [source] (b.applicable l) (mark b.boundaries.1)

def costShareRule (l : LoanCase) (b : ReductionBasis) (s : CostSlice) : Branch String :=
  let refs := match b with
    | .payment _ _ _ => [b.source, lenderCostsSource]
    | .maturity _ => [b.source]
  branch ("counted-share-" ++ s.id)
    s!"Die konkret zugeordnete Kostenposition {s.id} trägt {s.cent} Eurocent zur Ermäßigung bei."
    l refs (.all [b.applicable l, s.eligible b l]) (mark b.boundaries.1)

def costTotalRule (l : LoanCase) (b : ReductionBasis) (a : CostLedger) : Branch String :=
  let g := Guard.all [b.applicable l, a.complete b l]
  let outcome :=
    if g.established then s!"Die aus den rechtlich zugeordneten Zeitabschnitten berechnete Kostenermäßigung beträgt {a.totalCent b l} Eurocent."
    else "Der Gesamtbetrag der Kostenermäßigung hängt von den ausgewiesenen zeitlichen oder inhaltlichen Belegen ab."
  branch "complete-calculated-reduction" outcome l [b.source] g (mark b.boundaries.1)

namespace Examples

private def day (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
private def time (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
private def ref : LoanRef := ⟨"Darlehen C-75", "Bank R", "Lina R"⟩
private def context : ConsumerLoanScope.Context :=
  ⟨ref, day 2, day 25, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def standard : ConsumerLoanScope.Facts :=
  ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩
private def consumer : LoanCase := ⟨standard, .yes⟩
private def request : ConsumerLoanPrepayment.AdvanceRequest :=
  ⟨ref, "Vorzeitige Tilgung nur für Teilbereich C-75/II", ref.borrower, time 10,
    ⟨⟨200000, "EUR-Cent"⟩, .part "Genau abgegrenzter Darlehensteil C-75/II" .yes⟩,
    .beforeDeterminedRepayment (time 21) .yes, .yes⟩
private def reviewed : PrepaymentReview := ⟨request, .unknown, .unknown⟩
private def actual : ActualPrepayment :=
  ⟨ref, request.action, "Rückzahlung Z75-4", ref.borrower, ref.lender, time 10, request.extent.amount, .yes⟩
private def term : PlannedHorizon := ⟨ref, actual.paymentId, time 21, .yes⟩
private def payment : ReductionBasis := .payment reviewed actual term
private def acceleration : EarlyMaturity :=
  ⟨ref, "Kündigung K75/II", "Restschuld Teilbereich C-75/II", time 11, time 12, time 21, .yes, .yes⟩
private def maturity : ReductionBasis := .maturity acceleration
private def interest : CostSlice := ⟨ref, actual.paymentId, "Zinsen-1", .interest, day 11, day 21, 360, .yes, .unknown, .unknown⟩
private def indicatedFee : CostSlice :=
  { interest with id := "Aufgelegte Gebühr", chargeType := .otherCost, cent := 140, lenderImposedThisCostOnBorrower := .yes }
private def externalFee : CostSlice := { indicatedFee with id := "Frei gewählter Drittdienst", lenderImposedThisCostOnBorrower := .no }
private def accrued := { interest with id := "Zinsen vor Rückzahlung", begins := day 6, ends := day 10, cent := 80 }
private def proofUnknown := { indicatedFee with id := "Gebührenherkunft offen", lenderImposedThisCostOnBorrower := .unknown }
private def unsettledAllocation := { indicatedFee with id := "Aufteilungsgrenze offen", begins := day 9 }
private def ledger : CostLedger := ⟨ref, actual.paymentId, [interest, indicatedFee, externalFee, accrued], .yes, .yes⟩
private def interestAfterMaturity : CostSlice :=
  { interest with eventId := acceleration.termination, begins := day 12, cent := 280 }
private def ongoingCost : CostSlice :=
  { indicatedFee with
    eventId := acceleration.termination
    begins := day 14
    cent := 50
    lenderImposedThisCostOnBorrower := .unknown
    costsDependOnTimeWithinMaturityPeriod := .yes }
private def fixedFeeAfter := { ongoingCost with id := "Einmalige Gebühr", costsDependOnTimeWithinMaturityPeriod := .no }
private def terminationLedger : CostLedger :=
  ⟨ref, acceleration.termination, [interestAfterMaturity, ongoingCost, fixedFeeAfter], .yes, .yes⟩
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 9000000

theorem actualPrepaymentAndAttributedLenderCostsDetermineTheVerifiedTotal :
    (costReductionBasisRule consumer payment).eventAt = (day 10).tick? ∧
    (costShareRule consumer payment interest).supported = true ∧
    (costShareRule consumer payment indicatedFee).supported = true ∧
    (costShareRule consumer payment externalFee).guard.established false = true ∧
    (costShareRule consumer payment accrued).guard.established false = true ∧
    (costTotalRule consumer payment ledger).supported = true ∧
    ledger.totalCent payment consumer = 500 ∧
    (costReductionBasisRule consumer (.payment reviewed { actual with fulfilledAt := .absent } term)).guard.established false = true ∧
    isOpen (costTotalRule consumer payment { ledger with shares := [interest, proofUnknown] }) = true ∧
    isOpen (costTotalRule consumer payment { ledger with shares := [interest, unsettledAllocation] }) = true ∧
    isOpen (costTotalRule consumer payment { ledger with shares := [interest, interest] }) = true := by decide

theorem earlierMaturityNeedsTheTerminationLinkButNoPaymentAndUsesTimeDependentCosts :
    (costReductionBasisRule consumer maturity).eventAt = (day 12).tick? ∧
    (costShareRule consumer maturity interestAfterMaturity).supported = true ∧
    (costShareRule consumer maturity ongoingCost).supported = true ∧
    (costShareRule consumer maturity fixedFeeAfter).guard.established false = true ∧
    (costTotalRule consumer maturity terminationLedger).supported = true ∧
    terminationLedger.totalCent maturity consumer = 330 ∧
    (costReductionBasisRule consumer (.maturity { acceleration with earlierMaturityLegallyCausedByTermination := .no })).guard.established false = true ∧
    (costReductionBasisRule consumer (.maturity { acceleration with wouldBeDue := time 12 })).guard.established false = true ∧
    isOpen (costTotalRule consumer maturity ledger) = true := by decide

private def demo (id text : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"KE-" ++ id, text, findings, context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-cost-reduction"
  title := "Ermäßigung der Gesamtkosten des Verbraucherdarlehens (§ 501 BGB)"
  cases := [
    demo "ERFUELLTER-TEIL-RESTLAUFZEIT" "Ein identifizierter Teil der Verbindlichkeiten wurde nach § 500 Abs. 2 tatsächlich vorzeitig erfüllt. Der erfasste Betrag der künftigen Zinsen ist dem Teil zugeordnet."
      [costReductionBasisRule consumer payment, costShareRule consumer payment interest],
    demo "ZAHLUNG-NUR-ERWOGEN" "Die Vorzeitigkeit ist rechtlich festgestellt. Eine tatsächliche vorzeitige Erfüllung dieses Vorgangs ist ausdrücklich verneint."
      [costReductionBasisRule consumer (.payment reviewed { actual with fulfilledAt := .absent } term)],
    demo "AUFERLEGTE-UND-FREI-GEWAEHLTE-KOSTEN" "Für denselben vorzeitig erfüllten Darlehensteil sind vom Darlehensgeber auferlegte Kosten und Kosten einer freiwillig gewählten fremden Dienstleistung erfasst."
      [costShareRule consumer payment indicatedFee, costShareRule consumer payment externalFee, costTotalRule consumer payment ledger],
    demo "ZEITABSCHNITT-BEREITS-ABGELAUFEN" "Die ausgewiesene Zinsposition betrifft den vor der Rückzahlung bereits abgelaufenen Zeitraum."
      [costShareRule consumer payment accrued],
    demo "ZUORDNUNG-DER-KOSTENHERKUNFT-OFFEN" "Die vollständige Liste enthält eine Gebühr. Ihr Auferlegen durch den Darlehensgeber bleibt offen."
      [costShareRule consumer payment proofUnknown, costTotalRule consumer payment { ledger with shares := [interest, proofUnknown] }],
    demo "ZEITGRENZE-NOCH-ZU-TEILEN" "Die bezeichnete Kostenposition überlappt die maßgebliche Erfüllungsmarke und ist noch nicht in rechtlich zugeordnete Zeitanteile zerlegt."
      [costShareRule consumer payment unsettledAllocation, costTotalRule consumer payment { ledger with shares := [interest, unsettledAllocation] }],
    demo "DOPPELTE-EINZELPOSITION-STREITIG" "Zwei Einträge derselben Einzelposition können den Gesamtbetrag nicht ohne Auflösung der Doppelung tragen."
      [costTotalRule consumer payment { ledger with shares := [interest, interest] }],
    demo "KUENDIGUNG-RUECKT-RESTSCHULDFRUEHER" "Die Fälligkeit des bezeichneten Restschuldbetrags tritt infolge wirksamer Kündigung vor der vereinbarten Zeit ein. Die anschließenden Zeitabschnitte sind getrennt belegt."
      [costReductionBasisRule consumer maturity, costShareRule consumer maturity interestAfterMaturity,
        costShareRule consumer maturity ongoingCost, costShareRule consumer maturity fixedFeeAfter,
        costTotalRule consumer maturity terminationLedger],
    demo "FAELLIGKEIT-NICHT-DURCH-DIESE-KUENDIGUNG" "Der Preis der künftigen Finanzierung ist erfasst. Die frühere Fälligkeit wurde nachweislich nicht durch diese Kündigung herbeigeführt."
      [costReductionBasisRule consumer (.maturity { acceleration with earlierMaturityLegallyCausedByTermination := .no })],
    demo "GLEICHE-FAELLIGKEIT-WIE-VEREINBART" "Das behauptete Fälligkeitsereignis hat genau die Zeitmarke der vereinbarten Rückzahlung."
      [costReductionBasisRule consumer (.maturity { acceleration with wouldBeDue := time 12 })],
    demo "KOSTENAKTE-ZUM-ANDEREN-EREIGNIS" "Der gewählte Ergebnisweg setzt das Fälligkeitsereignis aus Kündigung um. Die vorgelegte Kostenaufteilung bezieht sich auf die eigenständige frühere Zahlung."
      [costTotalRule consumer maturity ledger]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerLoanCostReduction
