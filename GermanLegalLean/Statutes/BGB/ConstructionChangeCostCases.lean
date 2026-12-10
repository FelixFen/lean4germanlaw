import GermanLegalLean.Statutes.BGB.ConstructionChangeCosts
import GermanLegalLean.Statutes.BGB.ConstructionChangeCases

namespace GermanLegalLean.BGB.ConstructionChangeCostCases

open Std.Time
open ConstructionChangeCosts
open ConstructionChangeCases (date tick project request necessary planning contractorPlanning window noAgreement order)
open WorkAcceptance (Scope ActualAcceptance)

private def review : Review := ⟨project,request,planning,window,noAgreement,order⟩
private def work := project.contract.ref
private def ref : CostLink := ⟨work,request.contact.id,order.notice.id,"Überlauf H9"⟩
private def oldCost : CostTerms := ⟨100000,12000,5000,7000,.yes,.yes,.yes⟩
private def newCost : CostTerms := ⟨146000,15000,6100,9400,.yes,.yes,.yes⟩
private def increase : CostComparison := ⟨ref,oldCost,newCost,.yes⟩
private def decrease : CostComparison := {increase with before := newCost,after := oldCost}
private def planningReview : Review := {review with request := necessary,planning := contractorPlanning}
private def original : OriginalCalculation :=
  ⟨ref,"Vereinbarte Urkalkulation H9-N24",⟨"Hinterlegung der Urkalkulation",tick 1 11,.yes⟩,.yes,.yes⟩
private def calculation : RevisedCalculation :=
  ⟨original,.found 57500,.yes,.noContraryAmountAfterReview⟩
private def quoteId := "Zeitlich zugeordnetes Angebot H9-N45"
private def offer : Offer :=
  ⟨ref,⟨work,quoteId,work.contractor,work.customer,.occurred (date 2 10),some (.assessed
      ⟨quoteId,work.customer,⟨tick 2 10,tick 2 11,.yes,.yes⟩,.yes⟩)⟩,
    .found 120000,.yes⟩
private def earlyOffer : Offer := {offer with contact := {offer.contact with
  made := .occurred (date 1 25)
  access := some (.assessed ⟨quoteId,work.customer,⟨tick 1 25,tick 1 26,.yes,.yes⟩,.yes⟩)}}
private def lateOffer : Offer := {offer with contact := {offer.contact with
  made := .occurred (date 3 13)
  access := some (.assessed ⟨quoteId,work.customer,⟨tick 3 13,tick 3 14,.yes,.yes⟩,.yes⟩)}}
private def chosenAt := tick 3 5 + 3600
private def election : SelectionRecord :=
  ⟨ref,⟨"Gewählter Abschlagsweg H9-F60",chosenAt,.yes⟩,.statutory .yes,⟨ref,chosenAt,.no,.no,.no⟩⟩
private def interim : InterimClaim :=
  ⟨offer,.statutory .yes,⟨ref,tick 3 25,.no,.no,.no⟩,.yes,.unresolved,some election⟩
private def judicial : InterimDetermination :=
  {interim.assessment with contraryCourtOrder := .yes,contraryCourtOrderForMaturity := .yes}
private def scope : Scope := ⟨project.contract,.whole,.unknown⟩
private def acceptance : ActualAcceptance :=
  ⟨scope.key,"Abnahme H9-T52",work.customer,.occurred (date 3 18),.yes⟩
private def payment (label : String) (onDay : Day.Ordinal) (cents : Nat) : Payment :=
  ⟨ref,⟨label,tick 3 onDay,.yes⟩,work.customer,work.contractor,cents,.yes⟩
private def first : Payment := payment "Zahlung H9-1" 6 40000
private def second : Payment := payment "Zahlung H9-2" 9 30000
private def third : Payment := payment "Zahlung H9-3" 12 26000
private def ledger : Ledger := ⟨ref,[third,first,second],.yes⟩

private def opened (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem actual_change_costs_determine_signed_adjustment_and_the_planning_exception :
    increase.rawDelta review = some 52500 ∧
    increase.payAdjustment review = some 52500 ∧
    decrease.payAdjustment review = some (-52500) ∧
    increase.payAdjustment planningReview = some 0 ∧
    decrease.payAdjustment planningReview = some (-52500) ∧
    increase.payAdjustment {review with project.developerContract := .yes} = none ∧
    ({increase with after.allMarkupsReasonable := .unknown}.payAdjustment review) = none ∧
    ({increase with link.orderId := "fremde Anordnung"}.payAdjustment review) = none :=
  by decide

theorem updated_original_calculation_is_rebuttable_for_this_position :
    calculation.projected review = some 57500 ∧
    calculation.presumedAmount review = some 57500 ∧
    ({calculation with original.depositedAsAgreed := .no}.presumedAmount review) = none ∧
    ({calculation with counterProof := .measured increase}.counterSupports review).established ∧
    ({calculation with counterProof := .measured increase}.presumedAmount review) = none ∧
    opened ({calculation with counterProof := .measured {increase with link.position := "fremder Aufwand"}}.counterSupports review) :=
  by decide

theorem prior_agreement_or_court_order_changes_the_competing_readings :
    let one := {interim with assessment := judicial}
    interim.fractionCents review = some (480000,5) ∧
    ({interim with quote := earlyOffer}.available review).established false ∧
    ({interim with assessment.atAssessment := tick 3 20}.fractionCents review) = none ∧
    opened (one.available review) ∧
    ({one with reading := .settlementAndCourtPriority}.available review).established false ∧
    ({one with reading := .textualAlternatives}.available review).established ∧
    ({one with reading := .textualAlternatives}.fullFeeAfterAcceptance review).established false ∧
    ({one with reading := .textualAlternatives,assessment.contraryCourtOrderForMaturity := .no}.fullFeeAfterAcceptance review).established ∧
    ({one with reading := .settlementAndCourtPriority,assessment.contraryCourtOrderForMaturity := .no}.fullFeeAfterAcceptance review).established ∧
    opened ({interim with historicalChoice := none}.fullFeeAfterAcceptance review) ∧
    (interim.acceptanceDue review scope (.actual acceptance)).established ∧
    (interim.acceptanceDue review scope (.actual {acceptance with received := .occurred (date 3 4)})).established false :=
  by decide

theorem successive_payments_link_each_excess_to_its_actual_receipt_even_after_a_court_order :
    ledger.excess interim review (.actual increase) = some [⟨tick 3 9,17500⟩,⟨tick 3 12,26000⟩] ∧
    ledger.excess {interim with assessment.contraryCourtOrder := .yes} review (.actual increase) =
      some [⟨tick 3 9,17500⟩,⟨tick 3 12,26000⟩] ∧
    ledger.excess {interim with historicalChoice := none} review (.actual increase) = none ∧
    ledger.excess {interim with quote := lateOffer} review (.actual increase) = none ∧
    ({ledger with payments := [first, {second with received.name := first.received.name}, third]}.excess
      interim review (.actual increase)) = none ∧
    (InterestConditions.marginBasisPoints ⟨ref,.no,.no⟩ ref) = some 500 ∧
    (InterestConditions.marginBasisPoints ⟨ref,.yes,.no⟩ ref) = some 900 ∧
    ((⟨ref,.yes,.yes⟩ : InterestConditions).compoundingBarred ref).established :=
  by decide


private def stem := "construction-change-costs-"
private def finding (id source text : String) (guard : Guard) (time : Option Tick := none) : Branch String :=
  ⟨stem ++ id,[source],work.subject ++ " · " ++ ref.position,text,guard,time⟩
private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨stem ++ id,description,findings,review.asOf?,[],[]⟩

private def comparisonCase (id description : String) (c : CostComparison) (x : Review) : PackageCase :=
  let amount := c.payAdjustment x
  demo id description [
    finding "actual-adjustment" actualCostSource
      (amount.elim "Die tatsächliche Vergütungsdifferenz bleibt offen."
        (fun value => s!"Die Vergütungsdifferenz für die bezeichnete Anordnung beträgt {value} Cent."))
      (Guard.all [c.measured x,match c.rawDelta x with
        | some value => if value ≤ 0 then .top else
            .any [x.increaseDisallowed,.deny x.increaseDisallowed]
        | none => WorkContracts.gap actualCostSource "Tatsächliche Kosten der bezeichneten Änderung sind bestimmt"]),
    finding "no-planning-increase" planningExceptionSource
      "Der Unternehmer kann für die notwendige Änderung in seinem Planungsumfang keine Mehrvergütung für erhöhten Aufwand verlangen."
      x.increaseDisallowed]

private def priorCase (id description : String) (u : RevisedCalculation) : PackageCase :=
  let outcome := u.presumedAmount review
  demo id description [
    finding "initial-calculation" estimateSource "Die vereinbarungsgemäß hinterlegten Ansätze können für die Nachtragsrechnung herangezogen werden."
      (u.original.available review),
    finding "presumed-equivalence" presumptionSource
      (outcome.elim "Die Fortschreibung wird auf ihre Eignung für die gesetzliche Vermutung geprüft."
        (fun amount => s!"Für den konkreten Nachtrag werden nach der fortgeschriebenen Urkalkulation {amount} Cent vermutet."))
      (Guard.all [u.projectionReady review,.deny (u.counterSupports review)])]

private def interimCase (id description : String) (a : InterimClaim) (s : ActualAcceptance) : PackageCase :=
  let time := s.received.when?.bind AvoidanceGrounds.Moment.tick?
  let amount := a.fractionCents review
  demo id description [
    finding "interim-right" advanceSource
      (amount.elim "Der gesetzliche Achtzigprozentweg ist für diese Position geprüft."
        (fun (n,d) => s!"Der gewählte Abschlagsweg ergibt {n}/{d} Cent aus dem Angebot."))
      (a.available review),
    finding "maturity-after-acceptance" maturitySource
      "Der nach endgültiger Berechnung geschuldete Mehrbetrag wird mit der nachgewiesenen Abnahme fällig."
      (a.acceptanceDue review scope (.actual s)) time]

private def paymentCase (id description : String) (l : Ledger) (a : InterimClaim)
    (fee : FinalCalculation) (i : InterestConditions) : PackageCase :=
  let excess := l.excess a review fee
  let establishedTotal := match excess with
    | some entries => if entries.isEmpty then Guard.bottom else .top
    | none => WorkContracts.gap restitutionSource "Tatsächliche Eingänge und endgültige Vergütung sind vollständig und widerspruchsfrei zugeordnet"
  let margin := i.marginBasisPoints ref
  let findings := match excess with
    | some entries => entries.map fun entry =>
      finding "repay-and-interest-from-receipt" restitutionSource
        s!"{entry.cents} Cent sind zurückzugewähren und ab diesem Zahlungseingang zu verzinsen."
        (l.checked a review) (some entry.receivedAt)
    | none => []
  demo id description ([
    finding "restitution" restitutionSource "In der zugeordneten Abschlagsakte ist ein übersteigender Betrag festgestellt."
      (.all [l.checked a review,establishedTotal]),
    finding "interest-rate" interestSource
      (margin.elim "Die Zinshöhe hängt von der Anwendung des § 288 Abs. 2 und dem Zinseszinsverbot ab."
        (fun points => s!"Der Zinssatz für den Überzahlungsbetrag beträgt den Basiszinssatz zuzüglich {points} Basispunkten."))
      (.all [establishedTotal,i.applicableMargin ref]),
    finding "no-compounding" interestSource "Auf die geprüfte, selbst in Zinsen bestehende Forderung fallen keine Zinseszinsen an."
      (i.compoundingBarred ref)] ++ findings)

def package : Package :=
  ⟨"construction-change-costs","Vergütungsanpassung, Abschläge und Rückgewähr nach § 650c BGB",[
    comparisonCase "positive-adjustment" "Die nachgewiesenen tatsächlichen Kosten und angemessenen Zuschläge steigen für die bezeichnete Änderung."
      increase review,
    comparisonCase "negative-adjustment" "Der zugeordnete geänderte Aufwand samt berücksichtigten Zuschlägen fällt niedriger aus."
      decrease review,
    comparisonCase "no-planning-increase" "Die Änderung ist notwendig. Die Leistungspflicht des Unternehmers umfasst die Planung."
      increase planningReview,
    comparisonCase "planning-does-not-remove-reduction" "Die notwendige vom Unternehmer mitgeplante Änderung senkt den tatsächlich erforderlichen Aufwand."
      decrease planningReview,
    comparisonCase "markups-open" "Die Erforderlichkeit der Kosten ist beurteilt. Die Angemessenheit eines Zuschlags ist noch ungeklärt."
      {increase with after.allMarkupsReasonable := .unknown} review,
    comparisonCase "developer-excluded" "Die Kosten der Änderung sind gemessen. Für den beteiligten Vertrag ist der Bauträgertatbestand nach § 650u festgestellt."
      increase {review with project.developerContract := .yes},
    priorCase "deposited-calculation" "Die Position ist anhand der vereinbarungsgemäß hinterlegten Urkalkulation fortgeschrieben."
      calculation,
    priorCase "no-agreed-deposit" "Für diese Position liegt nachweislich keine vereinbarungsgemäße Hinterlegung der angeführten Urkalkulation vor."
      {calculation with original.depositedAsAgreed := .no},
    priorCase "contrary-calculation" "Die für genau denselben Nachtrag ermittelten tatsächlichen Kosten ergeben einen abweichenden Betrag."
      {calculation with counterProof := .measured increase},
    priorCase "wrong-counterproof" "Die beigefügte Gegenkalkulation betrifft eine andere Position desselben Bauvorhabens."
      {calculation with counterProof := .measured {increase with link.position := "anderer Nachtrag"}},
    interimCase "eighty-percent-of-offer" "Die angebotene Mehrvergütung ist 1.200 Euro. Die maßgebliche Einigung und eine abweichende gerichtliche Entscheidung sind nach Aktenlage ausgeschlossen."
      interim acceptance,
    interimCase "early-acceptance-record" "Die beigefügte Abnahme wird mit einem Zeitpunkt vor der Änderungsanordnung angegeben."
      interim {acceptance with received := .occurred (date 3 4)},
    interimCase "offer-before-request" "Das angeführte Angebot wurde vor dem erstmaligen Zugang des Änderungsverlangens abgegeben."
      {interim with quote := earlyOffer} acceptance,
    interimCase "court-amount-textual-profile" "Ein Gericht hat eine abweichende Höhe festgelegt. Das Vergleichsprofil liest das gesetzliche Oder als logische Alternative."
      {interim with assessment := judicial,reading := .textualAlternatives} acceptance,
    interimCase "court-amount-priority-profile" "Ein Gericht hat eine abweichende Höhe festgelegt. Das Vergleichsprofil gibt dieser Entscheidung Vorrang."
      {interim with assessment.contraryCourtOrder := .yes,reading := .settlementAndCourtPriority} acceptance,
    interimCase "court-amount-interpretation-open" "Eine abweichende gerichtliche Festlegung steht fest. Das anzuwendende Verständnis des Oder ist offen."
      {interim with assessment.contraryCourtOrder := .yes} acceptance,
    interimCase "election-record-open" "Der aktuelle Abschlagsweg ist zulässig. Aus der Akte ergibt sich nicht, wann er mit welchen Voraussetzungen gewählt wurde."
      {interim with historicalChoice := none} acceptance,
    paymentCase "serial-excess-payments" "Drei historische, in anderer Reihenfolge verzeichnete Zahlungen ergeben einen Überbetrag von 435 Euro aus zwei verschiedenen Eingängen."
      ledger interim (.actual increase) ⟨ref,.yes,.no⟩,
    paymentCase "later-court-order" "Die bezeichneten Zahlungen auf den gewählten Abschlagsweg sind bereits erfolgt. Die aktuelle Akte enthält danach eine gerichtliche Festlegung."
      ledger {interim with assessment.contraryCourtOrder := .yes} (.actual increase) ⟨ref,.no,.no⟩,
    paymentCase "offer-after-claimed-payments" "Die angeführten Zahlungen liegen vor dem Eingang des einzigen zugeordneten Angebots."
      ledger {interim with quote := lateOffer} (.actual increase) ⟨ref,.no,.no⟩,
    paymentCase "first-payment-within-debt" "Die Akte enthält bis zum Stichtag nur den ersten Zahlungseingang von 400 Euro."
      {ledger with payments := [first]} interim (.actual increase) ⟨ref,.no,.no⟩,
    paymentCase "no-interest-on-interest" "Im Rückgewährfall wird neben dem Überzahlungsbetrag die Forderung betrachtet, die selbst aus Zinsen besteht."
      ledger interim (.actual increase) ⟨ref,.no,.yes⟩
  ]⟩

end GermanLegalLean.BGB.ConstructionChangeCostCases
