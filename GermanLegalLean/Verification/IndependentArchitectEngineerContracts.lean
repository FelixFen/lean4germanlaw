import GermanLegalLean.Statutes.BGB.ArchitectEngineerTermination
import GermanLegalLean.Statutes.BGB.ArchitectEngineerPartialAcceptance
import GermanLegalLean.Statutes.BGB.ArchitectEngineerJointLiability

namespace GermanLegalLean.BGB.ArchitectEngineerFinal

open Std.Time
open AvoidanceGrounds (Moment)
open WorkContracts (Review WorkRef)
open ArchitectEngineerContracts (Project)

set_option maxRecDepth 50000
set_option maxHeartbeats 50000000

def mayDay (d : Day.Ordinal) : Moment := WorkContracts.Examples.day 2034 5 d
def dayTick (d : Day.Ordinal) : Tick := (mayDay d).tick?.getD 0
def lastOn (d : Day.Ordinal) : Tick := (({day := (mayDay d).day,second := 86399} : Moment).tick?).getD 0
def reference : WorkRef := ⟨"Planungsvertrag W11","Planung Weser GmbH","Schule am Deich","Aufstockung Schule am Deich"⟩
def review : Review := ⟨reference,mayDay 30,.occurred (mayDay 2),.yes,.yes,.yes⟩
def project : Project := ⟨review,⟨"Schule am Deich",.main .buildingOrStructure,.yes⟩,.architect,.yes⟩
def openFinding (g : Guard) : Bool := !(g.established || g.established false)
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

open ArchitectEngineerContracts (Goal Requirement Preliminary Presentation)
def supervision : Goal :=
  ⟨reference,project.site.id,"Überwachung tragender Bauteile",.supervision,.occurred (mayDay 2),.yes⟩
def structuralVisit : Requirement :=
  ⟨reference,project.site.id,supervision.id,"Kontrolle der Bewehrung am Dachtragwerk",review.asOf,
    "Ausführungsplanung entspricht aktuellem Revisionsstand","Bewehrung liegt zur Baukontrolle offen",.yes,.yes⟩
def preliminary : Preliminary :=
  ⟨reference,project.site.id,.occurred (mayDay 3),[⟨"Lage des barrierefreien Treppenaufgangs",.planning,.yes,.no⟩,
    ⟨supervision.id,.supervision,.yes,.yes⟩],.yes⟩
def submitted : Presentation :=
  ⟨reference,project.site.id,"Einheitliche Vorlage W11",reference.contractor,reference.customer,
    "Unterlage W11: Vorentwurf", "Unterlage W11: Kosteneinschätzung",
    .occurred (mayDay 5),["Lage des barrierefreien Treppenaufgangs"],.yes,.yes,.yes⟩

theorem stage_and_agreed_goal_anchor_current_duty :
    (structuralVisit.owed supervision project).established ∧
    ({structuralVisit with necessaryForTheSpecifiedGoal := .no}.owed supervision project).established false ∧
    openFinding ({structuralVisit with stagesAccurateAtAssessment := .unknown}.owed supervision project) ∧
    ({structuralVisit with assessedAt := mayDay 28}.owed supervision project).established false ∧
    (structuralVisit.owed supervision {project with role := .other}).established false ∧
    (supervision.applies {project with site.relation := .main .outdoorFacility}).established :=
  by decide

theorem combined_presentation_requires_every_open_essential_goal_and_a_cost_estimate :
    let reviewed := {preliminary with goals := [⟨supervision.id,.supervision,.yes,.yes⟩]}
    (preliminary.required project).established ∧
    (submitted.qualified preliminary project).established ∧
    ({submitted with goalIds := [supervision.id]}.qualified preliminary project).established false ∧
    ({submitted with costEstimate := ""}.qualified preliminary project).established false ∧
    ({submitted with provided := .occurred (mayDay 2)}.qualified preliminary project).established false ∧
    ({submitted with submittedTogetherForOwnersApproval := .no}.qualified preliminary project).established false ∧
    (reviewed.required project).established false ∧
    openFinding ({reviewed with allEssentialGoalsConsidered := .unknown}.required project) :=
  by decide

namespace Fees
open ArchitectEngineerApplicableLaw

def form : Correspondence := ⟨reference,project.site.id,.terminationForm,"Schriftform Prüfung",.fullyReviewed .yes,.yes⟩
def order : OrderFinding := ⟨reference,project.site.id,"Anordnung W11-23",.occurred (mayDay 24),.yes⟩
def plannedSubstitute : AffectedService :=
  ⟨reference,project.site.id,order.id,"Neue Grundrissplanung",.additionallyDue,.yes⟩
def waivedConsultation : AffectedService :=
  ⟨reference,project.site.id,order.id,"Entfallener wirtschaftlicher Sonderbericht",.ceasesToBeDue,.yes⟩
def assessment (service : AffectedService) (coverage : Evidence) : HOAIAssessment :=
  ⟨reference,project.site.id,order.id,service.position,.found pinnedHOAI,.yes,coverage⟩

theorem enumerated_correspondence_is_distinct_from_special_valuation :
    (form.applies project).established ∧
    ({form with provision := .generalWorkRule "640"}.applies project).established ∧
    ({form with provision := .elsewhere "650d"}.applies project).established false ∧
    ({form with provision := .elsewhere "650c"}.applies project).established false ∧
    ({form with specialRule := .overlapping "650r" .yes .yes}.applies project).established false ∧
    openFinding ({form with specialRule := .unknown}.applies project) :=
  by decide

theorem hoai_and_section650c_are_partitioned_by_exact_position_and_archived_norm_version :
    (hoaiGoverns plannedSubstitute (assessment plannedSubstitute .yes) order project).established ∧
    (section650cGoverns plannedSubstitute (assessment plannedSubstitute .yes) order project).established false ∧
    (section650cGoverns waivedConsultation (assessment waivedConsultation .no) order project).established ∧
    (hoaiGoverns waivedConsultation (assessment waivedConsultation .no) order project).established false ∧
    openFinding (section650cGoverns waivedConsultation (assessment waivedConsultation .unknown) order project) ∧
    openFinding (section650cGoverns waivedConsultation {assessment waivedConsultation .no with version := .found "andere Fassung"} order project) ∧
    (hoaiGoverns waivedConsultation (assessment plannedSubstitute .yes) order project).established false ∧
    (hoaiGoverns plannedSubstitute (assessment plannedSubstitute .yes) {order with effectiveAt := .occurred (mayDay 1)}
      project).established false :=
  by decide

#print axioms enumerated_correspondence_is_distinct_from_special_valuation
#print axioms hoai_and_section650c_are_partitioned_by_exact_position_and_archived_norm_version
end Fees

namespace Terminations
open ArchitectEngineerTermination
open WorkTermination (Notice)

def textAdvice : Form.DeclarationFacts := {
  readable := .yes,declarantNamed := .yes,declarationOnMedium := .yes,personallyAddressed := .yes,
  sufficientlyAccessibleRetention := .yes,unchangedReproduction := .yes }
def advice : Advice :=
  ⟨reference,submitted.id,reference.contractor,reference.customer,.occurred (mayDay 5),textAdvice,.yes,.yes,.yes,.yes⟩
def calendar : Calendar := ⟨submitted.id,"Bremen",.no,[]⟩
def consumer : CustomerRight := ⟨reference,preliminary,submitted,.yes,.provided advice .yes,calendar⟩
def missedAdvice : CustomerRight := {consumer with advice := .absentAfterReview .yes}
def opportunity : ConsentOpportunity :=
  ⟨reference,submitted.id,"Zustimmungsaufforderung W11",reference.contractor,reference.customer,
    .occurred (mayDay 9),.found (lastOn 16),.yes,.yes⟩
def silence : ResponseFile := ⟨reference,submitted.id,[],.found (dayTick 28),.yes⟩
def response : Reply := ⟨reference,submitted.id,"Antwort W11",reference.customer,reference.contractor,
    .occurred (mayDay 13),.rejects,.yes,.yes⟩
def contractor : ContractorRight := ⟨preliminary,submitted,silence,opportunity⟩
def refusal : ContractorRight := {contractor with response.replies := [response],opportunity.lastTimely := .unknown}

def cancellationFor (n : Day.Ordinal) : Notice :=
  ⟨⟨reference,.whole⟩,"Sonderkündigung W11",reference.customer,reference.contractor,.occurred (mayDay n),
    some (.assessed ⟨"Sonderkündigung W11",reference.contractor,Stamp.known (dayTick n),.yes⟩),
    .unknown,.onReceipt,.yes,.yes,.yes,.yes⟩
def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
def termination : SpecialTermination :=
  let notice := cancellationFor 20
  ⟨notice,⟨reference,notice.id,notice.sender,notice.recipient,notice.issued,signed,.yes⟩,
    .customer missedAdvice,Fees.form,.yes⟩
def fee : RenderedFee := ⟨reference,termination.notice.id,"Honoraranteil W11",dayTick 20,.found 127500,.yes⟩

theorem calendar_expiry_requires_complete_contemporaneous_consumer_advice :
    calendar.firstAfter submitted = some (dayTick 20) ∧
    (consumer.available project (dayTick 4)).established false ∧
    (consumer.available project (lastOn 19)).established ∧
    (consumer.expired project (dayTick 20)).established ∧
    (consumer.available project (dayTick 20)).established false ∧
    (missedAdvice.available project (dayTick 20)).established ∧
    ({consumer with advice := .provided {advice with received := .occurred (mayDay 6)} .yes}.available project
      (dayTick 20)).established ∧
    ({consumer with advice := .provided {advice with explainsLegalConsequences := .no} .yes}.available project
      (dayTick 20)).established ∧
    openFinding ({consumer with advice := .unknown}.available project (dayTick 20)) :=
  by decide

theorem express_refusal_and_silence_after_deadline_are_independent_routes :
    (refusal.afterRefusal project (dayTick 14)).established ∧
    (contractor.afterSilence project (lastOn 16)).established false ∧
    (contractor.afterSilence project (dayTick 17)).established ∧
    ({contractor with response.replies := [{response with kind := .otherDeclaration}]}.afterSilence
      project (dayTick 17)).established false ∧
    ({contractor with response.replies := [{response with submission := "anderer Satz"}]}.afterSilence
      project (dayTick 17)).established ∧
    openFinding ({contractor with response.closedThrough := .unknown}.afterSilence project (dayTick 17)) :=
  by decide

theorem actual_written_termination_and_rendered_fee_use_effect_time :
    (termination.operative project).established ∧
    fee.amount termination project = some 127500 ∧
    ({fee with cessation := dayTick 19}.amount termination project) = none ∧
    ({fee with amountsCoverOnlyPerformanceUntilCessation := .no}.amount termination project) = none ∧
    ({termination with document.form := ConstructionTerminationForm.Examples.simpleEmail}.operative project).established false ∧
    ({termination with entitlement := .customer consumer}.operative project).established false :=
  by decide

theorem reused_submission_event_does_not_support_a_later_customer_refusal :
    let repeated := {refusal with response.replies := [{response with id := submitted.id}]}
    openFinding (repeated.afterRefusal project (dayTick 14)) ∧
    disputed (repeated.afterRefusal project (dayTick 14)) :=
  by decide

theorem only_the_consistent_combined_submission_and_consent_request_may_share_identity :
    let repeated := {contractor with opportunity.demandId := submitted.id}
    let combined := {repeated with opportunity.delivered := submitted.provided}
    openFinding (repeated.afterSilence project (dayTick 17)) ∧
    disputed (repeated.afterSilence project (dayTick 17)) ∧
    (combined.afterSilence project (dayTick 17)).established :=
  by decide

theorem unknown_section193_adjustment_does_not_block_right_before_ordinary_limit :
    let unknownAdjustment := {consumer with calendar.section193Applicable := .unknown}
    (consumer.available project (dayTick 6)).established ∧
    (unknownAdjustment.available project (dayTick 6)).established ∧
    (unknownAdjustment.available project (lastOn 19)).established ∧
    openFinding (unknownAdjustment.available project (dayTick 20)) :=
  by decide

theorem proved_consent_request_and_later_refusal_cannot_be_the_same_event :
    let repeatedReply := {response with id := opportunity.demandId}
    let duplicate := {contractor with response.replies := [repeatedReply]}
    let notDelivered := {duplicate with opportunity.delivered := .absent}
    (duplicate.opportunity.given preliminary submitted project).established ∧
    openFinding (duplicate.afterRefusal project (dayTick 14)) ∧
    disputed (duplicate.afterRefusal project (dayTick 14)) ∧
    (notDelivered.afterRefusal project (dayTick 14)).established :=
  by decide

#print axioms unknown_section193_adjustment_does_not_block_right_before_ordinary_limit
#print axioms proved_consent_request_and_later_refusal_cannot_be_the_same_event

#print axioms calendar_expiry_requires_complete_contemporaneous_consumer_advice
#print axioms express_refusal_and_silence_after_deadline_are_independent_routes
#print axioms actual_written_termination_and_rendered_fee_use_effect_time
#print axioms reused_submission_event_does_not_support_a_later_customer_refusal
#print axioms only_the_consistent_combined_submission_and_consent_request_may_share_identity
end Terminations

namespace Acceptance
open ArchitectEngineerPartialAcceptance

def construction (id company customer : String) : Review :=
  ⟨⟨id,company,customer,"Ausführung am Bauwerk Schule am Deich"⟩,review.asOf,
    .occurred (mayDay 4),.yes,.yes,.yes⟩

def accepted (r : Review) (day : Day.Ordinal) : ExecutionAcceptance :=
  let scope : WorkAcceptance.Scope := ⟨r,.whole,.unknown⟩
  let act : WorkAcceptance.ActualAcceptance :=
    ⟨scope.key,"Abnahme " ++ r.ref.id,r.ref.customer,.occurred (mayDay day),.yes⟩
  ⟨project.site.id,scope,.found (some (.actual act)),.yes,.unknown⟩

def first : ExecutionAcceptance := accepted (construction "Tragwerk W11" "Nordbau GmbH" reference.customer) 20
def last : ExecutionAcceptance := accepted (construction "Fassade W11" "SF Bau AG" reference.customer) 24
def differentOwner : ExecutionAcceptance := accepted (construction "Nachbarbetrieb W11" "Elbmauer GmbH" "V. Anderer") 27
def works : Roster := ⟨reference,project.site.id,[first,last],.yes⟩
def service : PlanService := ⟨reference,project.site.id,"Ausführungskontrolle letzte Wand",.occurred (mayDay 24),.yes⟩

theorem full_roster_and_maximum_actual_acceptance_fix_service_scope :
    (works.lastAcceptanceTime project).map Moment.day = some (mayDay 24).day ∧
    ({works with executions := [last,first]}.lastAcceptanceTime project).map Moment.day = some (mayDay 24).day ∧
    (service.included works project).established ∧
    ({service with rendered := .occurred (mayDay 25)}.included works project).established false ∧
    (service.included {works with executions := [first,{last with record := .found none}]} project).established false ∧
    openFinding (service.included {works with coversEveryConstructionContractWithRelevantFinalAcceptance := .unknown} project) :=
  by decide

theorem foreign_acceptance_counts_only_with_proven_legal_relation :
    let excluded := {differentOwner with legallyRelevantForThisPlannerCustomerDespiteDifferentConstructionCustomer := .no}
    let included := {differentOwner with legallyRelevantForThisPlannerCustomerDespiteDifferentConstructionCustomer := .yes}
    let unrelated := {works with executions := [first,last,excluded]}
    let unverified := {works with executions := [first,last,differentOwner]}
    let verified := {works with executions := [first,last,included]}
    let later := {service with rendered := .occurred (mayDay 26)}
    (unrelated.lastAcceptanceTime project).map Moment.day = some (mayDay 24).day ∧
    (later.included unrelated project).established false ∧ openFinding (later.included unverified project) ∧
    (verified.lastAcceptanceTime project).map Moment.day = some (mayDay 27).day ∧
    (later.included verified project).established :=
  by decide

#print axioms full_roster_and_maximum_actual_acceptance_fix_service_scope
#print axioms foreign_acceptance_counts_only_with_proven_legal_relation
end Acceptance

namespace Defects
open ArchitectEngineerJointLiability

def defect : Defect := ⟨project.site.id,"Undichte Unterkante W11-D", "Dachabdichtung Süd"⟩
def claim : Claim :=
  ⟨reference,defect,"Ersatzverlangen W11",.occurred (mayDay 25),.supervision,.yes,.yes,.yes⟩
def contractorReview : Review := Acceptance.construction "Abdichtung W11" "Wasserdicht GmbH" reference.customer
def correctExecutor : ExecutingLiability := ⟨contractorReview,defect,review.asOf,.yes,.yes,.unknown⟩
def emptyHistory : CureHistory := ⟨contractorReview.ref,defect,review.asOf,[],.yes⟩
def failed : CureAttempt := ⟨contractorReview.ref,defect,"Nacherfüllungsfrist W11",reference.customer,
  contractorReview.ref.contractor,.occurred (mayDay 13),.found (mayDay 22),.yes,.yes⟩
def exhausted : CureHistory := {emptyHistory with attempts := [failed]}

theorem executing_liability_and_failed_cure_require_the_exact_defect_and_valid_time :
    (mayRefuse claim correctExecutor emptyHistory project).established ∧
    (mayRefuse claim correctExecutor exhausted project).established false ∧
    (mayRefuse {claim with errorCausedThisDefect := .no} correctExecutor emptyHistory project).established false ∧
    (mayRefuse {claim with kind := .planningOnly} correctExecutor emptyHistory project).established false ∧
    (mayRefuse claim {correctExecutor with defect.id := "fremder Mangel"} emptyHistory project).established false ∧
    (mayRefuse claim correctExecutor {exhausted with attempts := [{failed with lastTimely := .found (mayDay 30)}]}
      project).established ∧
    openFinding (mayRefuse claim correctExecutor {emptyHistory with completeForThisDefectThroughReview := .unknown}
      project) :=
  by decide

theorem an_actual_claimant_needs_a_proven_relation_to_foreign_execution_liability :
    let other := Acceptance.construction "fremder Ausführungsvertrag" "Außenarbeiten GmbH" "P. Anderer"
    let otherLiability := {correctExecutor with construction := other}
    let otherHistory := {emptyHistory with contract := other.ref}
    let unrelated := {otherLiability with liabilityCoversThisClaimantDespiteDifferentConstructionCustomer := .no}
    let related := {otherLiability with liabilityCoversThisClaimantDespiteDifferentConstructionCustomer := .yes}
    (mayRefuse claim unrelated otherHistory project).established false ∧
    openFinding (mayRefuse claim otherLiability otherHistory project) ∧
    (mayRefuse claim related otherHistory project).established :=
  by decide

#print axioms executing_liability_and_failed_cure_require_the_exact_defect_and_valid_time
#print axioms an_actual_claimant_needs_a_proven_relation_to_foreign_execution_liability
end Defects

#print axioms stage_and_agreed_goal_anchor_current_duty
#print axioms combined_presentation_requires_every_open_essential_goal_and_a_cost_estimate

end GermanLegalLean.BGB.ArchitectEngineerFinal
