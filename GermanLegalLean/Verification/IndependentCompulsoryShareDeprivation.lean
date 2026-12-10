import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation

namespace GermanLegalLean.Verification.IndependentCompulsoryShareDeprivation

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

def reviewed (g : Ground := selected) : Review :=
  ⟨matter, disposition, g, statement, some assertion⟩

def unsettled (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def decisive (r : Review) (id : String) : Bool :=
  r.findings.any (fun branch => branch.id == id && branch.supported)

theorem protected_relationships_are_reviewed_at_the_concrete_conduct_and_parent_correspondence_is_separate :
    let protectedLife := Ground.life conduct spouse .yes
    let foreign := Ground.life conduct {spouse with relation := .outsideAfterReview} .yes
    let closeButUnresolved := Ground.life conduct {spouse with relation := .similarlyClose "Friendship" .unknown} .yes
    let unrelatedProof := Ground.life conduct {spouse with act := "A different event"} .yes
    let parent := {matter with claimant.relation := .parent .yes}
    (protectedLife.materiallyAvailable matter).established &&
    (foreign.materiallyAvailable matter).established false &&
    unsettled (closeButUnresolved.materiallyAvailable matter) &&
    (unrelatedProof.materiallyAvailable matter).established false &&
    parent.related.established && (protectedLife.materiallyAvailable parent).established &&
    matter.related.established false :=
  by decide +kernel

theorem felony_and_a_proved_heavy_intentional_misdemeanour_do_not_need_the_conviction_predicate :
    let felony := Ground.offence conduct child (.felony .yes)
    let grave := Ground.offence conduct child (.seriousMisdemeanour .yes .yes .yes)
    let withoutIntent := Ground.offence conduct child (.seriousMisdemeanour .yes .no .yes)
    let uncertain := Ground.offence conduct child (.seriousMisdemeanour .yes .yes .unknown)
    (felony.materiallyAvailable matter).established && (grave.materiallyAvailable matter).established &&
    (withoutIntent.materiallyAvailable matter).established false && unsettled (uncertain.materiallyAvailable matter) &&
    ((Ground.offence conduct {child with relation := .outsideAfterReview} (.felony .yes)).materiallyAvailable matter).established false :=
  by decide +kernel

theorem legal_maintenance_duty_must_be_maliciously_breached_against_the_actual_testator :
    let wrong := Ground.support conduct {maintenance with obligee := "Another legally owed person"}
    let good := Ground.support conduct maintenance
    let unknown := Ground.support conduct {maintenance with maliciousInThisCase := .unknown}
    (good.materiallyAvailable matter).established && (wrong.materiallyAvailable matter).established false &&
    unsettled (unknown.materiallyAvailable matter) := by decide +kernel

theorem exact_one_year_final_intentional_conviction_after_execution_is_distinct_from_a_shorter_or_suspended_sentence :
    let eleven := Ground.conviction conduct unreasonable tJudgment (.months 11) .yes .yes
    let probation := Ground.conviction conduct unreasonable tJudgment (.months 12) .yes .no
    let otherCrime := Ground.conviction conduct unreasonable {tJudgment with act := "Someone else's event"} (.months 12) .yes .yes
    let notFinal := Ground.conviction conduct unreasonable {tJudgment with finalStatusOfExactlyThisDecision := .unknown}
      (.months 12) .yes .yes
    tJudgment.final.atTime > execution.atTime &&
    (selected.materiallyAvailable matter).established &&
    (statement.sufficient disposition matter selected).established &&
    (eleven.materiallyAvailable matter).established false &&
    (probation.materiallyAvailable matter).established false &&
    (otherCrime.materiallyAvailable matter).established false &&
    unsettled (notFinal.materiallyAvailable matter) := by decide +kernel

theorem both_named_institutions_require_the_bound_final_decision_and_a_distinct_severity_assessment :
    let psychiatric := Ground.placement conduct unreasonable tJudgment .psychiatricHospital .yes .yes
    let addiction := Ground.placement conduct unreasonable tJudgment .addictionTreatmentCentre .yes .yes
    let different := Ground.placement conduct unreasonable tJudgment .other .yes .yes
    let unknownGravity := Ground.placement conduct unreasonable tJudgment .psychiatricHospital .yes .unknown
    (psychiatric.materiallyAvailable matter).established && (addiction.materiallyAvailable matter).established &&
    (different.materiallyAvailable matter).established false &&
    unsettled (unknownGravity.materiallyAvailable matter) := by decide +kernel

theorem actual_form_and_preexisting_stated_reason_are_necessary_while_burden_is_independent_from_proof :
    let late := {conduct with event.atTime := 320}
    let lateLife := Ground.life late spouse .yes
    let openProof := {assertion with hasEstablishedThisGround := .unknown}
    let wrongDocument := {statement with document := "Another testament"}
    (reviewed.candidateAtOpening).established &&
    (reviewed.reliesOnEstablishedGround).established &&
    ({reviewed with ground := lateLife}.candidateAtOpening).established false &&
    ({reviewed with statement := wrongDocument}.candidateAtOpening).established false &&
    ({reviewed with disposition.form := .notTestamentary}.candidateAtOpening).established false &&
    ({reviewed with statement.statesThisUnreasonableness := .no}.candidateAtOpening).established false &&
    (openProof.applies disposition matter conduct.event.name).established &&
    unsettled ({reviewed with proof := some openProof}.reliesOnEstablishedGround) &&
    decisive {reviewed with proof := some openProof} "2336-burden-of-proof-on-the-party-asserting-this-clause" :=
  by decide +kernel

theorem unreasonableness_arising_after_the_opening_cannot_supply_that_material_ground :
    let onlyLater := {unreasonable with arose.atTime := 685}
    let future := Ground.conviction conduct onlyLater tJudgment (.months 12) .yes .yes
    matter.opening.atTime < onlyLater.arose.atTime &&
    (future.materiallyAvailable matter).established false &&
    ((reviewed future).candidateAtOpening).established false &&
    !decisive (reviewed future) "2333-identified-conduct-furnishes-one-material-deprivation-ground" :=
  by decide +kernel

theorem different_dates_for_the_same_assertion_and_execution_id_are_disputed :
    let alias := {assertion with asserted.name := execution.name}
    let contradictory := {reviewed with proof := some alias}
    alias.asserted.atTime != execution.atTime &&
    !(alias.applies disposition matter conduct.event.name).established &&
    disputed (alias.applies disposition matter conduct.event.name) &&
    !decisive contradictory "2336-asserted-deprivation-ground-is-established-by-the-burdened-party" :=
  by decide +kernel

theorem the_judicial_timestamps_cannot_reuse_identifiers_for_offence_or_death :
    let sameOffence := {tJudgment with final.name := conduct.event.name}
    let sameDeath := {tJudgment with decided.name := matter.opening.name}
    let a := Ground.conviction conduct unreasonable sameOffence (.months 12) .yes .yes
    let b := Ground.conviction conduct unreasonable sameDeath (.months 12) .yes .yes
    sameOffence.final.atTime != conduct.event.atTime &&
    sameDeath.decided.atTime != matter.opening.atTime &&
    disputed (a.materiallyAvailable matter) && disputed (b.materiallyAvailable matter) &&
    !(a.materiallyAvailable matter).established && !(b.materiallyAvailable matter).established := by decide +kernel


def personallyWrittenInstrument : OrdinaryTestamentForms.Review :=
  let will : TestamentaryDesignations.Will :=
    ⟨⟨context.id, "Actually attested instrument in the same estate", context.asOf, .yes⟩,
      documentId, context.decedent, .at execution.atTime⟩
  let made : TestamentaryDesignations.Execution.Facts := ⟨will, .yes, .personal context.decedent .yes⟩
  let capacity : TestamentaryCapacity.Assessment :=
    ⟨documentId, context.decedent, execution.atTime, some 52, ⟨.noCoveredCauseAfterReview, .no, .no, .no, .no⟩⟩
  let handwritten : HandwrittenTestament.Review :=
    ⟨made, capacity, .yes, .givenAndFamilyName .yes, .yes,
      ⟨.complete (Std.Time.PlainDate.ofYearMonthDayClip 1970 1 1), .unknown, .unknown, .unknown⟩,
      ⟨.complete "Assigned locality", .unknown, .unknown, .unknown⟩⟩
  ⟨made, capacity, none, some handwritten⟩

theorem actual_ordinary_testament_form_of_the_same_testator_and_instrument_supplies_the_bridge :
    let signed := {disposition with form := .ordinary personallyWrittenInstrument}
    let wrong := {signed with document := "Independent will not in the evidence file"}
    personallyWrittenInstrument.capacityAndOrdinaryForm.established &&
    (signed.testamentaryForm matter).established &&
    (wrong.testamentaryForm matter).established false &&
    ({reviewed with disposition := signed}.candidateAtOpening).established :=
  by decide +kernel

theorem judicial_finality_at_the_same_marker_as_death_without_chronology_stays_open :
    let atDeath := {tJudgment with final.atTime := matter.opening.atTime}
    let outcome := Ground.conviction conduct unreasonable atDeath (.months 12) .yes .yes
    unsettled (outcome.materiallyAvailable matter) := by decide +kernel

#print axioms protected_relationships_are_reviewed_at_the_concrete_conduct_and_parent_correspondence_is_separate
#print axioms felony_and_a_proved_heavy_intentional_misdemeanour_do_not_need_the_conviction_predicate
#print axioms legal_maintenance_duty_must_be_maliciously_breached_against_the_actual_testator
#print axioms exact_one_year_final_intentional_conviction_after_execution_is_distinct_from_a_shorter_or_suspended_sentence
#print axioms both_named_institutions_require_the_bound_final_decision_and_a_distinct_severity_assessment
#print axioms actual_form_and_preexisting_stated_reason_are_necessary_while_burden_is_independent_from_proof
#print axioms unreasonableness_arising_after_the_opening_cannot_supply_that_material_ground
#print axioms different_dates_for_the_same_assertion_and_execution_id_are_disputed
#print axioms the_judicial_timestamps_cannot_reuse_identifiers_for_offence_or_death


#print axioms actual_ordinary_testament_form_of_the_same_testator_and_instrument_supplies_the_bridge
#print axioms judicial_finality_at_the_same_marker_as_death_without_chronology_stays_open

end GermanLegalLean.Verification.IndependentCompulsoryShareDeprivation
