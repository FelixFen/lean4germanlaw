import GermanLegalLean.Statutes.BGB.ConstructionChanges
import GermanLegalLean.Statutes.BGB.ConstructionChangeCosts

namespace GermanLegalLean.BGB.ConstructionIndependentDeveloper
open Std.Time
open AvoidanceGrounds (Moment)
open WorkContracts (WorkRef)
open ConstructionChanges
open ConstructionChangeCosts (CostLink CostTerms CostComparison OriginalCalculation
  RevisedCalculation Offer InterimClaim SelectionRecord Payment Ledger InterestConditions)
open LeaseNoticeEvidence (Access)

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def contested (guard : Guard) : Bool := guard.gaps.any (·.evidence == .disputed)

def atDate (m : Month.Ordinal) (d : Day.Ordinal) (s : Fin 86400 := 0) : Moment :=
  {WorkContracts.Examples.day 2034 m d with second := s}
def when (m : Month.Ordinal) (d : Day.Ordinal) (s : Fin 86400 := 0) : Tick :=
  (atDate m d s).tick?.getD 0
def contract : WorkRef := ⟨"Gründachvertrag 26", "Dachbau West", "Markthalle Haff",
  "Bepflanzung und Abdichtung der Markthalle Haff"⟩
def context : WorkContracts.Review := ⟨contract, atDate 6 28,.occurred (atDate 4 7),.yes,.yes,.yes⟩
def project : Project :=
  ⟨context,⟨contract,⟨"Markthalle Haff",.main .buildingOrStructure,.yes⟩,.conversion,.yes⟩,
    ⟨contract,"Markthalle Haff","Markthalle Haff",.no,.no,.no⟩,.no⟩

def communication (id origin target : String) (signed received : Moment) : ConstructionChanges.Communication :=
  ⟨contract,id,origin,target,.occurred signed,
    some (.assessed ⟨id,target,⟨signed.tick?.getD 0,received.tick?.getD 0,.yes,.yes⟩,.yes⟩)⟩
def ask : Request :=
  ⟨communication "Anfrage M-17" contract.customer contract.contractor (atDate 5 5) (atDate 5 8 43200),
   "Zusätzlicher Dachzugang an der Ostseite",.alterAgreedResult .yes,.yes,.yes⟩
def necessary : Request := {ask with kind := .necessaryForAgreedResult .yes}
def ordinary : Planning := ⟨contract,ask.contact.id,.no,.no⟩
def ownerPlans : Planning := {ordinary with customerResponsible := .yes}
def companyPlans : Planning := {ordinary with contractorOwesPlanning := .yes}
def feasible : Feasibility := ⟨contract,ask.contact.id,.yes⟩
def infeasible : Feasibility := {feasible with reasonablyExecutableByContractor := .no}
def inOnePacket : Drawing := ⟨ask.contact,ask.contact.id,"Dachaufgang Ost M-17/Plan-A",.yes⟩
def laterPacket : Drawing :=
  let delivered := communication "Planzustellung M-17b" contract.customer contract.contractor
    (atDate 5 12) (atDate 5 13)
  {inOnePacket with notice := delivered}
def foreignDrawing : Drawing := {laterPacket with requestId := "Anfrage M-18"}
def conflictingDrawing : Drawing :=
  let delivered := communication ask.contact.id contract.customer contract.contractor
    (atDate 5 5) (atDate 5 13)
  {inOnePacket with notice := delivered}
def window : NegotiationWindow := ⟨ask.contact.id,atDate 5 8 43200,.statutoryDays .yes⟩
def noSettlement : NegotiationFile := ⟨contract,ask.contact.id,[],some (when 6 25),.yes⟩
def settlement (name : String) (m : Month.Ordinal) (d : Day.Ordinal) (s : Fin 86400 := 0)
    (price : Evidence := .yes) : NegotiationFile :=
  {noSettlement with recorded := [⟨contract,ask.contact.id,⟨name,when m d s,.yes⟩,.yes,price⟩]}

def written (m : Month.Ordinal) (d : Day.Ordinal) (s : Fin 86400 := 0) : Order :=
  ⟨communication "Anordnung M-19" contract.customer contract.contractor (atDate m d s) (atDate m d s),
   ask.contact.id,ask.modifiedWork,.yes,
   {readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
    sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes},.yes,.yes⟩
def ordered : Order := written 6 10 3600
def incomplete (g : Guard) : Bool := !g.established && !g.established false
def objection (relevantOrder : Option String) (m : Month.Ordinal) (d : Day.Ordinal) : InternalObjection :=
  ⟨contract,ask.contact.id,relevantOrder,contract.contractor,"Ausfall der Montagebühne",
    .occurred (atDate m d),.yes⟩

theorem receipt_based_count_keeps_dispatch_plans_and_orders_separate :
    window.ordinaryLastDay = some (atDate 6 7).day ∧
    (window.ends ask project).2 = some (when 6 8) ∧
    (window.ends ask project).2 ≠ some (when 6 8 43200) ∧
    ((written 6 7 86399).effective ask project ordinary window noSettlement).established false ∧
    ((written 6 8).effective ask project ordinary window noSettlement).established ∧
    incomplete (ordered.effective {ask with contact.access := none} project ordinary window noSettlement) ∧
    incomplete (ordered.effective ask project ordinary {window with received := atDate 5 5} noSettlement) :=
  by decide

def provenReceipt : Receipt.Case := {
  id := "Förmliches Zugangsdossier M-17"
  description := "Der Zugang zum Postfach ist am 8. Mai um 12 Uhr festgestellt."
  declaration := ask.contact.id
  addressee := contract.contractor
  madeAt := when 5 5
  asOf := when 6 28
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨when 5 8 43200,.addressee,.declaration,.yes,.yes,.yes,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

def withReceived (file : Receipt.Case) : Request :=
  {ask with contact.access := some (.fromReceipt file)}

theorem directly_proven_access_consumed_with_identity_and_actual_timestamp :
    (window.ends (withReceived provenReceipt) project).2 = some (when 6 8) ∧
    (ordered.effective (withReceived provenReceipt) project ordinary window noSettlement).established ∧
    incomplete (ordered.effective (withReceived {provenReceipt with addressee := "Unbeteiligte Firma"})
      project ordinary window noSettlement) ∧
    (window.ends (withReceived {provenReceipt with countermands := [⟨when 5 6,.yes⟩]})
      project).2 = none ∧
    incomplete (ordered.effective (withReceived {provenReceipt with countermandHistoryClosed := .unknown})
      project ordinary window noSettlement) :=
  by decide

theorem actual_agreement_and_text_form_are_independent_of_thirty_day_count :
    (ordered.effective ask project ordinary window (settlement "Einigung-1" 6 7 86399)).established false ∧
    (ordered.effective ask project ordinary window (settlement "Einigung-2" 6 10 2000)).established false ∧
    incomplete (ordered.effective ask project ordinary window (settlement "Einigung-3" 6 10 3600)) ∧
    (ordered.effective ask project ordinary window (settlement "Einigung-4" 6 10 7000)).established ∧
    (ordered.effective ask project ordinary window (settlement "Einigung-5" 6 3 0 .no)).established ∧
    (ordered.effective necessary project companyPlans window (settlement "Einigung-6" 6 3 0 .no)).established false ∧
    ({ordered with declaration.unchangedReproduction := .no}.effective ask project ordinary window noSettlement).established false ∧
    (ordered.mustPerform necessary project companyPlans window noSettlement infeasible).established :=
  by decide

theorem requirement_for_owner_documents_and_scope_of_companies_planning :
    (ask.mustMakeOffer project ownerPlans feasible .noneAfterReview).established false ∧
    incomplete (ask.mustMakeOffer project ownerPlans feasible .unknown) ∧
    (ask.mustMakeOffer project ownerPlans feasible (.filed laterPacket)).established ∧
    (ask.mustMakeOffer project ownerPlans feasible (.filed foreignDrawing)).established false ∧
    (ask.mustMakeOffer project ordinary infeasible .noneAfterReview).established false ∧
    (necessary.mustMakeOffer project ordinary infeasible .noneAfterReview).established ∧
    (necessary.mustMakeOffer project companyPlans feasible .noneAfterReview).established false ∧
    (necessary.aimAtAgreement project).established :=
  by decide

theorem plan_in_same_document_is_available_but_inconsistent_receipt_is_disputed :
    (ask.contact.receipt project true planningSource).1.established ∧
    (inOnePacket.notice.receipt project true planningSource).1.established ∧
    (ask.mustMakeOffer project ownerPlans feasible (.filed inOnePacket)).established ∧
    contested (ask.mustMakeOffer project ownerPlans feasible (.filed conflictingDrawing)) ∧
    incomplete (ask.mustMakeOffer project ownerPlans feasible (.filed conflictingDrawing)) :=
  by decide

theorem objection_for_request_and_for_order_has_respective_time :
    !((objection none 4 2).burden ask project none internalBurdenSource).established ∧
    !((objection none 5 3).burden ask project none internalBurdenSource).established ∧
    ((objection none 5 9).burden ask project none internalBurdenSource).established ∧
    !(ordered.internalBurden ask project ordinary window noSettlement
      (objection (some ordered.notice.id) 4 2)).established ∧
    !(ordered.internalBurden ask project ordinary window noSettlement
      (objection (some ordered.notice.id) 6 9)).established ∧
    (ordered.internalBurden ask project ordinary window noSettlement
      (objection (some ordered.notice.id) 6 11)).established ∧
    !(ordered.internalBurden ask project ordinary window noSettlement
      (objection (some "andere Anordnung") 6 11)).established :=
  by decide

theorem reused_communication_id_is_disputed_while_distinct_prior_settlement_counts :
    (ordered.effective ask project ordinary window noSettlement).established ∧
    contested (ordered.effective ask project ordinary window (settlement ask.contact.id 6 7)) ∧
    incomplete (ordered.effective ask project ordinary window (settlement ask.contact.id 6 7)) ∧
    (ordered.effective ask project ordinary window (settlement "Einigung M-72" 6 7)).established false :=
  by decide

def review : ConstructionChangeCosts.Review := ⟨project,ask,ordinary,window,noSettlement,ordered⟩
def plannedReview : ConstructionChangeCosts.Review :=
  {review with request := necessary,planning := companyPlans}
def key : CostLink := ⟨contract,ask.contact.id,ordered.notice.id,"Dachzugang Ost · Zusatzaufgang"⟩
def otherKey : CostLink := {key with position := "Windschutz Nord"}
def price (n : Nat) : CostTerms := ⟨n,900,400,1200,.yes,.yes,.yes⟩
def genuineCost : CostComparison := ⟨key,price 23000,price 33000,.yes⟩
def underCost : CostComparison := {genuineCost with before := genuineCost.after,after := genuineCost.before}
def original : OriginalCalculation :=
  ⟨key,"Vertragskalkulation M-4",⟨"Hinterlegung M-4",when 4 6,.yes⟩,.yes,.yes⟩
def projected : RevisedCalculation := ⟨original,.found 11000,.yes,.noContraryAmountAfterReview⟩

def quote (date : Moment) : Offer :=
  ⟨key,communication "Nachtragsangebot M-18" contract.contractor contract.customer date date,.found 18750,.yes⟩
def normalQuote : Offer := quote (atDate 5 14)
def lateQuote : Offer := quote (atDate 6 24)
def beforeRequest : Offer := quote (atDate 4 20)
def historicChoice : SelectionRecord :=
  ⟨key,⟨"Auswahl des Abschlags M-20",when 6 11,.yes⟩,.statutory .yes,
    ⟨key,when 6 11,.no,.no,.no⟩⟩
def claim : InterimClaim :=
  ⟨normalQuote,.statutory .yes,⟨key,when 6 28,.no,.no,.no⟩,.yes,.unresolved,some historicChoice⟩
def pmt (name : String) (d : Day.Ordinal) (cents : Nat) : Payment :=
  ⟨key,⟨name,when 6 d,.yes⟩,contract.customer,contract.contractor,cents,.yes⟩
def a : Payment := pmt "Kontoeingang A" 12 5000
def b : Payment := pmt "Kontoeingang B" 16 7000
def c : Payment := pmt "Kontoeingang C" 20 3000
def batch : Ledger := ⟨key,[c,a,b],.yes⟩
def bareAmount : WorkAcceptance.Scope := ⟨context,.whole,.unknown⟩
def deedOfAccept (d : Day.Ordinal) : WorkAcceptance.ActualAcceptance :=
  ⟨bareAmount.key,"Abnahmevermerk M24",contract.customer,.occurred (atDate 6 d),.yes⟩

theorem amounts_give_signed_deltas_apply_planning_exception_and_separate_methods :
    genuineCost.payAdjustment review = some 10000 ∧
    underCost.payAdjustment review = some (-10000) ∧
    genuineCost.payAdjustment plannedReview = some 0 ∧
    underCost.payAdjustment plannedReview = some (-10000) ∧
    projected.presumedAmount review = some 11000 ∧
    ({projected with counterProof := .measured genuineCost}.presumedAmount review) = none ∧
    ({projected with original.depositedAsAgreed := .no}.projected review) = none ∧
    ({genuineCost with after.noOverlappingItems := .unknown}.payAdjustment review) = none :=
  by decide

theorem disjunction_explicitly_differs_in_both_mixed_cases :
    let settled := {claim with assessment.partiesHaveDeterminedAmount := .yes}
    let judicial := {claim with assessment.contraryCourtOrder := .yes}
    let both := {settled with assessment.contraryCourtOrder := .yes}
    claim.fractionCents review = some (75000,5) ∧
    ({settled with reading := .textualAlternatives}.available review).established ∧
    ({judicial with reading := .textualAlternatives}.available review).established ∧
    ({settled with reading := .settlementAndCourtPriority}.available review).established false ∧
    ({judicial with reading := .settlementAndCourtPriority}.available review).established false ∧
    ({both with reading := .textualAlternatives}.available review).established false ∧
    incomplete (settled.available review) ∧ incomplete (judicial.available review) :=
  by decide

theorem maturity_tracks_actual_acceptance_of_the_applicable_work :
    (claim.acceptanceDue review bareAmount (.actual (deedOfAccept 23))).established ∧
    (claim.acceptanceDue review bareAmount (.actual (deedOfAccept 9))).established false ∧
    (claim.acceptanceDue review {bareAmount with part := .identified otherKey.position}
      (.actual (deedOfAccept 23))).established false ∧
    ({claim with assessment.contraryCourtOrderForMaturity := .yes}.acceptanceDue
      review bareAmount (.actual (deedOfAccept 23))).established false :=
  by decide

theorem different_subjects_of_tribunal_decisions_have_independent_effects :
    let onlyAmount := {claim with assessment.contraryCourtOrder := .yes,reading := .textualAlternatives}
    (onlyAmount.acceptanceDue review bareAmount (.actual (deedOfAccept 23))).established ∧
    ({claim with assessment.contraryCourtOrderForMaturity := .yes}.available review).established ∧
    incomplete ({claim with assessment.contraryCourtOrderForMaturity := .unknown}.acceptanceDue
      review bareAmount (.actual (deedOfAccept 23))) :=
  by decide

theorem excess_only_after_crossing_exact_threshold_and_does_not_depend_on_record_order :
    batch.excess claim review (.actual genuineCost) = some [⟨when 6 16,2000⟩,⟨when 6 20,3000⟩] ∧
    ({batch with payments := [b,c,a]}.excess claim review (.actual genuineCost)) =
      some [⟨when 6 16,2000⟩,⟨when 6 20,3000⟩] ∧
    ({batch with payments := [a,b,{c with received.atTime := when 6 16}]}.excess claim review
      (.actual genuineCost)) = some [⟨when 6 16,5000⟩] ∧
    ({batch with payments := [a, {b with amountCents := 5000}, c]}.excess claim review
      (.actual genuineCost)) = some [⟨when 6 20,3000⟩] ∧
    ({batch with payments := [{a with link := otherKey},b,c]}.excess claim review (.actual genuineCost)) = none ∧
    ({batch with payments := [a,{b with received.name := a.received.name},c]}.excess claim review
      (.actual genuineCost)) = none ∧
    ({batch with payments := [a,{b with received.established := .unknown},c]}.excess claim review
      (.actual genuineCost)) = none :=
  by decide

theorem interest_rules_check_the_link_and_exclude_compounding :
    (⟨key,.yes,.no⟩ : InterestConditions).marginBasisPoints key = some 900 ∧
    (⟨key,.no,.no⟩ : InterestConditions).marginBasisPoints key = some 500 ∧
    (⟨key,.unknown,.no⟩ : InterestConditions).marginBasisPoints key = none ∧
    (⟨otherKey,.no,.no⟩ : InterestConditions).marginBasisPoints key = none ∧
    (⟨key,.yes,.yes⟩ : InterestConditions).marginBasisPoints key = none ∧
    ((⟨key,.yes,.yes⟩ : InterestConditions).compoundingBarred key).established :=
  by decide

theorem pre_request_amount_no_adjusted_progress_payment :
    !(beforeRequest.qualified review).established ∧
    {claim with quote := beforeRequest}.fractionCents review = none ∧
    (normalQuote.qualified review).established ∧
    claim.fractionCents review = some (75000,5) :=
  by decide

theorem early_payments_are_blocked_but_later_judgment_does_not_erase_valid_payments :
    !(batch.checked {claim with quote := lateQuote} review).established ∧
    batch.excess {claim with quote := lateQuote} review (.actual genuineCost) = none ∧
    batch.excess {claim with assessment.contraryCourtOrder := .yes} review (.actual genuineCost) =
      some [⟨when 6 16,2000⟩,⟨when 6 20,3000⟩] := 
  by decide

#print axioms receipt_based_count_keeps_dispatch_plans_and_orders_separate
#print axioms directly_proven_access_consumed_with_identity_and_actual_timestamp
#print axioms actual_agreement_and_text_form_are_independent_of_thirty_day_count
#print axioms requirement_for_owner_documents_and_scope_of_companies_planning
#print axioms plan_in_same_document_is_available_but_inconsistent_receipt_is_disputed
#print axioms objection_for_request_and_for_order_has_respective_time
#print axioms reused_communication_id_is_disputed_while_distinct_prior_settlement_counts
#print axioms amounts_give_signed_deltas_apply_planning_exception_and_separate_methods
#print axioms disjunction_explicitly_differs_in_both_mixed_cases
#print axioms maturity_tracks_actual_acceptance_of_the_applicable_work
#print axioms different_subjects_of_tribunal_decisions_have_independent_effects
#print axioms excess_only_after_crossing_exact_threshold_and_does_not_depend_on_record_order
#print axioms interest_rules_check_the_link_and_exclude_compounding
#print axioms pre_request_amount_no_adjusted_progress_payment
#print axioms early_payments_are_blocked_but_later_judgment_does_not_erase_valid_payments

theorem order_id_reused_in_earlier_agreement_is_disputed :
    (ordered.effective ask project ordinary window noSettlement).established ∧
    incomplete (ordered.effective ask project ordinary window (settlement ordered.notice.id 6 7)) ∧
    contested (ordered.effective ask project ordinary window (settlement ordered.notice.id 6 7)) :=
  by decide

def conflictingSettlement : NegotiationFile :=
  let base := settlement "Einigungsprotokoll M-12" 6 7
  {base with recorded := base.recorded ++ (base.recorded.map fun e => {e with agreementOnCompensation := .no})}

theorem opposite_evidence_for_one_agreement_is_disputed :
    (ordered.effective ask project ordinary window (settlement "Einigungsprotokoll M-12" 6 7 0 .no)).established ∧
    incomplete (ordered.effective ask project ordinary window conflictingSettlement) ∧
    contested (ordered.effective ask project ordinary window conflictingSettlement) ∧
    (ordered.effective necessary project companyPlans window conflictingSettlement).established false :=
  by decide

def earlierReview : ConstructionChangeCosts.Review := {
  review with project.contract.asOf := atDate 6 21
              negotiation.confirmedThrough := some (when 6 20) }
def originallySelected : InterimClaim := {
  claim with reading := .settlementAndCourtPriority
             assessment.atAssessment := when 6 21 }
def laterPriceDecision : InterimClaim :=
  {originallySelected with assessment := ⟨key,when 6 28,.no,.yes,.no⟩}

theorem new_interim_price_decision_preserves_maturity_based_on_historical_choice :
    (originallySelected.selected earlierReview).established ∧
    batch.excess originallySelected earlierReview (.actual genuineCost) = some [⟨when 6 16,2000⟩,⟨when 6 20,3000⟩] ∧
    (laterPriceDecision.available review).established false ∧
    (laterPriceDecision.acceptanceDue review bareAmount (.actual (deedOfAccept 23))).established ∧
    ({laterPriceDecision with assessment.contraryCourtOrderForMaturity := .yes}.acceptanceDue
      review bareAmount (.actual (deedOfAccept 23))).established false :=
  by decide

theorem future_only_negotiation_conflicts_cannot_retroactively_invalidate_order :
    let moved := conflictingSettlement.recorded.map (fun e => {e with reached.atTime := when 6 15})
    let future := {conflictingSettlement with recorded := moved}
    (ordered.effective ask project ordinary window future).established :=
  by decide

theorem historic_choice_has_own_chronology_scope_and_open_state :
    let prematureChoice := {historicChoice with chosen.atTime := when 6 9,thenAssessment.atAssessment := when 6 9}
    let laterChoice := {historicChoice with chosen.atTime := when 6 14,thenAssessment.atAssessment := when 6 14}
    let neverDocumented := {claim with historicalChoice := none}
    (claim.historicallySelected review).established ∧
    incomplete (neverDocumented.historicallySelected review) ∧
    (neverDocumented.available review).established ∧
    incomplete (neverDocumented.acceptanceDue review bareAmount (.actual (deedOfAccept 23))) ∧
    ({claim with historicalChoice := some prematureChoice}.historicallySelected review).established false ∧
    incomplete ({claim with historicalChoice := some {historicChoice with thenAssessment.atAssessment := when 6 12}}.historicallySelected review) ∧
    ({claim with historicalChoice := some laterChoice}.historicallySelected review).established ∧
    batch.excess {claim with historicalChoice := some laterChoice} review (.actual genuineCost) = none :=
  by decide

#print axioms future_only_negotiation_conflicts_cannot_retroactively_invalidate_order
#print axioms historic_choice_has_own_chronology_scope_and_open_state

#print axioms order_id_reused_in_earlier_agreement_is_disputed
#print axioms opposite_evidence_for_one_agreement_is_disputed
#print axioms new_interim_price_decision_preserves_maturity_based_on_historical_choice

theorem historical_choice_cannot_reuse_the_earlier_request_id :
    let collision := {historicChoice with chosen.name := ask.contact.id}
    !({claim with historicalChoice := some collision}.historicallySelected review).established :=
  by decide

theorem payment_cannot_reuse_the_earlier_choice_id :
    let sameId := {a with received.name := historicChoice.chosen.name}
    !(sameId.checked claim review).established ∧
    ({batch with payments := [sameId,b,c]}.excess claim review (.actual genuineCost)) = none :=
  by decide

theorem explicitly_disputed_assessment_survives_accompanying_positive_for_same_event :
    let mixed := conflictingSettlement.recorded.map (fun e =>
      if e.agreementOnCompensation == .no then {e with agreementOnCompensation := .disputed} else e)
    let partlyContested := {conflictingSettlement with recorded := mixed}
    incomplete (ordered.effective ask project ordinary window partlyContested) ∧
    contested (ordered.effective ask project ordinary window partlyContested) :=
  by decide

#print axioms historical_choice_cannot_reuse_the_earlier_request_id
#print axioms payment_cannot_reuse_the_earlier_choice_id
#print axioms explicitly_disputed_assessment_survives_accompanying_positive_for_same_event

theorem property_development_contract_excludes_change_order_and_automatic_price :
    let outside := {project with developerContract := .yes}
    let unidentified := {project with developerContract := .unknown}
    (ordered.effective ask project ordinary window noSettlement).established ∧
    genuineCost.payAdjustment review = some 10000 ∧
    (ordered.effective ask outside ordinary window noSettlement).established false ∧
    genuineCost.payAdjustment {review with project := outside} = none ∧
    (claim.available {review with project := outside}).established false ∧
    incomplete (ordered.effective ask unidentified ordinary window noSettlement) ∧
    genuineCost.payAdjustment {review with project := unidentified} = none ∧
    incomplete (claim.available {review with project := unidentified}) :=
  by decide

#print axioms property_development_contract_excludes_change_order_and_automatic_price

end GermanLegalLean.BGB.ConstructionIndependentDeveloper
