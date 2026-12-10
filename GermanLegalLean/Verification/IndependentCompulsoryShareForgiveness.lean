import GermanLegalLean.Statutes.BGB.CompulsoryShareForgiveness

namespace GermanLegalLean.Verification.IndependentCompulsoryShareForgiveness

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

open CompulsoryShareForgiveness (Forgiveness NoForgiveness)

def particularForgiveness (t : Tick := 380) : Forgiveness :=
  ⟨matter.scope, conduct.event.name, context.decedent,
   conduct.actor, ⟨"Later response about this exact conduct U2", t, .yes⟩, .yes⟩

def forgivenessReview (t : Tick := 380) : CompulsoryShareForgiveness.Review :=
  ⟨reviewed, .forgiveness (particularForgiveness t), .yes⟩

def privateRecord : NoForgiveness := ⟨matter.scope, conduct.event.name, matter.opening.name, .yes⟩

def supported (r : CompulsoryShareForgiveness.Review) (id : String) : Bool :=
  r.findings.any (fun b => b.id == id && b.supported)

theorem the_actual_forgiveness_precedes_or_disables_the_correctly_sequenced_disposition :
    let before := forgivenessReview 280
    let after := forgivenessReview 380
    let simultaneous := forgivenessReview execution.atTime
    tJudgment.final.atTime > (particularForgiveness 280).event.atTime &&
    before.extinguished.established && before.beforeDisposition.established &&
    before.annulled.established false &&
    after.extinguished.established && after.annulled.established &&
    after.beforeDisposition.established false &&
    simultaneous.extinguished.established &&
    unsettled simultaneous.beforeDisposition && unsettled simultaneous.annulled :=
  by decide +kernel

theorem other_conduct_or_an_unassessed_alternative_does_not_forge_a_complete_result :
    let unrelated := {forgivenessReview with
      file := .forgiveness {particularForgiveness with conduct := "A different past event"}}
    let differentActor := {forgivenessReview with
      file := .forgiveness {particularForgiveness with forgiver := "Someone else"}}
    let openEvents := {forgivenessReview with file := .unknown}
    let multipleGrounds := {forgivenessReview with thisEntitlementExtentDependsOnlyOnTheTestedGround := .unknown}
    let genuinelyComplete := {forgivenessReview with file := .noForgiveness privateRecord}
    unsettled unrelated.annulled && unsettled differentActor.annulled &&
    unsettled openEvents.remainsOnProvenGround &&
    multipleGrounds.extinguished.established && unsettled multipleGrounds.annulled &&
    genuinelyComplete.remainsOnProvenGround.established :=
  by decide +kernel

theorem the_actual_forgiveness_does_not_create_an_operative_power_to_extinguish :
    let subthreshold := Ground.conviction conduct unreasonable tJudgment (.months 6) .yes .yes
    let wrong := {forgivenessReview with claimed := reviewed subthreshold}
    (subthreshold.materiallyAvailable matter).established false &&
    wrong.forgivenessOfThisGround.established &&
    wrong.extinguished.established false &&
    !supported wrong "2337-forgiven-conduct-no-longer-supports-a-deprivation-power" :=
  by decide +kernel

theorem two_distinct_proved_times_for_the_forgiveness_and_assertion_id_are_disputed :
    let aliased := {particularForgiveness with event.name := assertion.asserted.name}
    let sameId := {forgivenessReview with file := .forgiveness aliased}
    aliased.event.atTime != assertion.asserted.atTime &&
    !sameId.extinguished.established && !sameId.annulled.established &&
    disputed sameId.forgivenessOfThisGround && disputed sameId.annulled := by decide +kernel

#print axioms the_actual_forgiveness_precedes_or_disables_the_correctly_sequenced_disposition
#print axioms other_conduct_or_an_unassessed_alternative_does_not_forge_a_complete_result
#print axioms the_actual_forgiveness_does_not_create_an_operative_power_to_extinguish
#print axioms two_distinct_proved_times_for_the_forgiveness_and_assertion_id_are_disputed

end GermanLegalLean.Verification.IndependentCompulsoryShareForgiveness
