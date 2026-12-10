import GermanLegalLean.Statutes.BGB.CompulsoryShareProtection

namespace GermanLegalLean.Verification.IndependentCompulsoryShareProtection

open GermanLegalLean.BGB

open CompulsoryShareBasics (EligibleClaimant)
open CompulsoryShareBasics.Examples (living)
open PerformanceBreach (Occurrence)
open CompulsoryShareDeprivation

set_option maxRecDepth 23000
set_option maxHeartbeats 72000000

def context : IntestateSuccession.Context :=
  ⟨"Estate K51", "Independently dated specific testamentary grounds", "Nora", "Nora estate",
   600, 900, .yes, .yes, .no⟩

def eligible : EligibleClaimant :=
  ⟨context, living "Eli", .descendant 1 .yes, .no, .no, .no⟩

def matter : Matter := ⟨eligible, ⟨"Death event T51", 600, .yes⟩⟩

def conduct : Conduct :=
  ⟨matter.scope, ⟨"Exact legally classified event A73", 210, .yes⟩, eligible.beneficiary.id, .yes⟩

def spouse : Victim := ⟨matter.scope, conduct.event.name, "Ida", .spouse "Marriage G25" .yes⟩
def child : Victim := ⟨matter.scope, conduct.event.name, "Lev", .anotherDescendant 1 .yes⟩

def maintenance : Maintenance :=
  ⟨matter.scope, conduct.event.name, "Precisely determined statutory maintenance duty F22",
   context.decedent, .yes, .yes, .yes⟩

def unreasonable : Unreasonableness :=
  ⟨matter.scope, conduct.event.name, "Legally assessed concrete reason UU41",
   ⟨"Actual onset of the mental burden R65", 235, .yes⟩, .yes, .yes⟩

def tJudgment : Judgment :=
  ⟨matter.scope, conduct.event.name, conduct.actor, "Criminal proceeding Y74",
   ⟨"Entry of judgment V38", 450, .yes⟩, ⟨"Finality of judgment W81", 500, .yes⟩,
   .yes, .yes⟩

def selected : Ground := .conviction conduct unreasonable tJudgment (.months 12) .yes .yes

def documentId := "Notarial will T96"
def clauseId := "Express deprivation for this reason W14"
def execution : Occurrence := ⟨"Execution of that instrument Q31", 300, .yes⟩

def disposition : CompulsoryShareDeprivation.Disposition :=
  ⟨matter.scope, context.decedent, documentId, clauseId, "Precisely indicated right as a whole",
   execution, .anotherTestamentaryForm "Separately reviewed testamentary instrument"
     documentId context.decedent execution.name execution.atTime .yes, .yes⟩

def statement : GroundsStatement :=
  ⟨matter.scope, documentId, clauseId, disposition.extent, execution.name, conduct.event.name,
   .yes, .yes, .yes⟩

def assertion : ProofAssertion :=
  ⟨matter.scope, documentId, clauseId, disposition.extent, conduct.event.name, "Greta",
    ⟨"Specific assertion of this testamentary ground B81", 730, .yes⟩, .yes, .yes⟩

open Std.Internal (mkRat)
open CompulsoryShareProtection (Risk OpeningReview ProtectedProperty TransferPlan Management SuccessorMatter
  AnnualAccount CauseCoverage clauseKey)

def exactRisk : Risk :=
  ⟨clauseKey disposition, "Specifically observed over-indebtedness U91", .overIndebtedness, .yes, .yes, .yes⟩

def continued : OpeningReview :=
  ⟨clauseKey disposition, exactRisk.cause, matter.opening, .specificOverIndebtednessCeased .no⟩

def protectedPortion : ProtectedProperty :=
  .compulsoryShare matter.scope "Exactly identified protected part P15" .yes

def nextHeirs : TransferPlan :=
  ⟨clauseKey disposition, protectedPortion, .subsequentHeirs, .yes, .yes⟩

def currentManagement : Management :=
  ⟨clauseKey disposition, protectedPortion, "Personally assigned executor L14",
    "Specific administration assignment A91", .yes, .yes⟩

def reviewed : CompulsoryShareProtection.Review :=
  ⟨matter, disposition, exactRisk, continued, some nextHeirs, some currentManagement,
    some {assertion with ground := exactRisk.cause}⟩

def laterDeath : Occurrence := ⟨"Death of originally protected person T7", 760, .yes⟩

def laterContext : IntestateSuccession.Context :=
  ⟨"Estate C82", "Independent second estate", conduct.actor, "Second affected estate F15",
   laterDeath.atTime, context.asOf, .yes, .yes, .yes⟩

def relative (id : String) : IntestateSuccession.Tree := .line id .yes .yes []

def family : IntestateSuccession.Facts :=
  ⟨laterContext, {
    people := [living "Orr", living "Nia"]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[relative "Orr", relative "Nia"], .yes⟩
    parents := {noEligibleSecondOrder := .yes}
  }, none, .yes, [], []⟩

def succession : SuccessorMatter :=
  ⟨clauseKey disposition, protectedPortion.subject, laterDeath, family, .yes⟩

def revenue : AnnualAccount :=
  ⟨clauseKey disposition, protectedPortion.subject, currentManagement.executor, currentManagement.assignment, "Exact legal accounting year",
   625, 718, "EUR", 120, 20, .yes, .yes⟩

def unsettled (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def supported (r : CompulsoryShareProtection.Review) (id : String)
    (coverage : Option CauseCoverage := none) : Bool :=
  (r.findings (coverage := coverage)).any (fun b => b.id == id && b.supported)

theorem both_modes_are_specific_and_actual_successors_receive_the_statutory_proportions_only_on_the_later_death :
    let asLegatees := {reviewed with transfer := some {nextHeirs with mode := .subsequentLegatees}}
    let wrong := {reviewed with transfer := some {nextHeirs with distributesToTheirStatutoryHeirsUsingThoseShares := .no}}
    let parent := {reviewed with matter.claimant.relation := .parent .yes}
    let names := (reviewed.successors succession).map (·.map (fun s => (s.person, s.quota)))
    reviewed.atOpening.established &&
    supported reviewed "2338-subsequent-heirs-derive-from-the-descendants-statutory-heirs" &&
    supported asLegatees "2338-subsequent-legatees-derive-from-the-descendants-statutory-heirs" &&
    !(wrong.transferRule {nextHeirs with distributesToTheirStatutoryHeirsUsingThoseShares := .no}).established &&
    parent.initial.established false &&
    names.any (fun slots => slots.length == 2 &&
      slots.contains ("Orr", mkRat 1 2) && slots.contains ("Nia", mkRat 1 2)) &&
    (reviewed.successors {succession with laterDeath.established := .unknown}).isNone :=
  by decide +kernel

theorem a_separate_known_annual_return_is_paid_only_for_the_lifetime_account :
    let later := {revenue with fromTime := 785, throughTime := 870}
    let untouched := {revenue with deductibleExpenses := 150}
    reviewed.amountFor revenue (some succession) == some 100 &&
    reviewed.amountFor untouched (some succession) == some 0 &&
    (reviewed.amountFor later (some succession)).isNone &&
    disputed (reviewed.annualMeasure later currentManagement (some succession)) &&
    !(reviewed.findings (some succession) (some later)).any
      (fun b => b.id == "2338-exact-annual-net-return-payable-for-the-stated-period" && b.supported) :=
  by decide +kernel

theorem recovery_from_the_relevant_condition_at_the_first_opening_is_distinct_from_a_later_change :
    let changed := {reviewed with opening.circumstances := .specificOverIndebtednessCeased .yes}
    let afterOpening := {changed with opening.event := ⟨"Later recovery after death", 690, .yes⟩}
    let uncertain := {reviewed with opening.circumstances := .unknown}
    let solely : CauseCoverage := ⟨clauseKey disposition, exactRisk.cause, .yes⟩
    supported changed "2338-overindebtedness-has-ended-and-invalidates-this-order" (some solely) &&
    !supported afterOpening "2338-overindebtedness-has-ended-and-invalidates-this-order" (some solely) &&
    unsettled uncertain.atOpening && (changed.successors succession).isNone &&
    (changed.amountFor revenue).isNone :=
  by decide +kernel

theorem the_revenue_account_requires_that_exact_assignment_even_when_the_executor_is_the_same :
    let foreignManagement := {currentManagement with assignment := "Different appointment basis A17"}
    let foreignReview := {reviewed with management := some foreignManagement}
    currentManagement.assignment != foreignManagement.assignment &&
    !(revenue.bound foreignManagement matter).established &&
    (foreignReview.amountFor revenue).isNone &&
    reviewed.amountFor revenue == some 100 :=
  by decide +kernel

theorem an_independent_surviving_cause_does_not_lead_to_total_invalidation_from_the_ended_one :
    let debtHasEnded := {reviewed with opening.circumstances := .specificOverIndebtednessCeased .yes}
    let stillWasteful := {reviewed with
      risk.kind := .wastefulness,
      risk.cause := "Separate concurrently established serious waste E26",
      opening.cause := "Separate concurrently established serious waste E26",
      opening.circumstances := .lastingChangeFromWastefulness .no}
    clauseKey debtHasEnded.disposition == clauseKey stillWasteful.disposition &&
    debtHasEnded.initial.established && stillWasteful.initial.established &&
    supported debtHasEnded "2338-the-specified-overindebtedness-ended-at-the-opening" &&
    !supported debtHasEnded "2338-overindebtedness-has-ended-and-invalidates-this-order" &&
    !supported debtHasEnded "2338-overindebtedness-has-ended-and-invalidates-this-order"
      (some ⟨clauseKey disposition, exactRisk.cause, .no⟩) &&
    !supported debtHasEnded "2338-overindebtedness-has-ended-and-invalidates-this-order"
      (some ⟨clauseKey disposition, stillWasteful.risk.cause, .yes⟩) &&
    supported stillWasteful "2338-subsequent-heirs-derive-from-the-descendants-statutory-heirs" :=
  by decide +kernel

theorem the_actual_distinct_testament_does_not_replace_the_hypothetical_statutory_successors :
    let testamentary := {succession with statutorySuccession.context.intestacyApplies := .no}
    let original := (reviewed.successors succession).map (·.map (fun s => (s.person, s.quota)))
    let afterSeparateWill := (reviewed.successors testamentary).map (·.map (fun s => (s.person, s.quota)))
    original.isSome &&
    testamentary.statutorySuccession.context.death.established &&
    testamentary.statutorySuccession.context.legal.established false &&
    (reviewed.successorScope testamentary nextHeirs).established &&
    afterSeparateWill == original :=
  by decide +kernel


theorem lasting_reform_supports_an_invalidation_for_the_single_exact_risk_in_that_clause :
    let settled := {reviewed with
      risk.kind := .wastefulness,
      risk.cause := "Precisely assigned former waste H14",
      opening.cause := "Precisely assigned former waste H14",
      opening.circumstances := .lastingChangeFromWastefulness .yes}
    let solely : CauseCoverage := ⟨clauseKey disposition, settled.risk.cause, .yes⟩
    let unresolved := {settled with opening.circumstances := .lastingChangeFromWastefulness .unknown}
    supported settled "2338-the-specified-wastefulness-ended-at-the-opening" &&
    supported settled "2338-lastingly-reformed-wastefulness-invalidates-this-order" (some solely) &&
    !supported settled "2338-overindebtedness-has-ended-and-invalidates-this-order" (some solely) &&
    !supported unresolved "2338-lastingly-reformed-wastefulness-invalidates-this-order" (some solely) :=
  by decide +kernel

#print axioms both_modes_are_specific_and_actual_successors_receive_the_statutory_proportions_only_on_the_later_death
#print axioms a_separate_known_annual_return_is_paid_only_for_the_lifetime_account
#print axioms recovery_from_the_relevant_condition_at_the_first_opening_is_distinct_from_a_later_change
#print axioms the_revenue_account_requires_that_exact_assignment_even_when_the_executor_is_the_same
#print axioms an_independent_surviving_cause_does_not_lead_to_total_invalidation_from_the_ended_one
#print axioms the_actual_distinct_testament_does_not_replace_the_hypothetical_statutory_successors


#print axioms lasting_reform_supports_an_invalidation_for_the_single_exact_risk_in_that_clause

end GermanLegalLean.Verification.IndependentCompulsoryShareProtection
