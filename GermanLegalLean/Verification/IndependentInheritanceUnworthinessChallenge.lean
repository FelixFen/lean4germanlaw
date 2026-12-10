import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessChallenge

namespace GermanLegalLean.Verification.IndependentInheritanceUnworthinessChallenge

open GermanLegalLean.BGB

open InheritanceUnworthinessChallenge
open PerformanceBreach (Occurrence)
open Std.Internal (mkRat)

set_option maxRecDepth 22000
set_option maxHeartbeats 80000000

def context : IntestateSuccession.Context :=
  ⟨"A77", "Prozess zur konkret betroffenen Erwerbsposition", "Nora", "Nachlass N11", 600, 1500, .yes, .yes, .no⟩
def occurred (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
def matter : InheritanceUnworthinessGrounds.Matter := ⟨context,"Lea",occurred "Erbfall E65" 600⟩
def initialConduct : InheritanceUnworthinessGrounds.Conduct := ⟨matter.key,matter.affectedPerson,occurred "Vorgang V48" 210,.yes⟩
def originalGround : InheritanceUnworthinessGrounds.Review :=
  ⟨matter,.attemptedKilling initialConduct ⟨context.decedent,⟨.yes,.yes⟩,.no,.yes⟩,none⟩
def scope : Scope := scopeOf originalGround "Hälfte aus Erbeinsetzung T7"
def devolution : Devolution := ⟨scope,matter.affectedPerson,"Erbeinsetzung in T7 und K18",matter.opening,.yes⟩
def standing : Standing := ⟨scope,"Luis",.directly (.accruesRight "Nach Wegfall zu prüfender gesetzlicher Erbteil" .yes)⟩
def forgiveness : ForgivenessFile := .noneThroughOpening scope matter.opening.name .yes

def filed := occurred "Eingang der Klage M7" 760
def served := occurred "Zustellung der Klage M8" 800
def suit : Suit := ⟨scope,standing.person,matter.affectedPerson,"Landgericht Nord","Urteilssache P5","Klageschrift K67",
  filed,served,.declareHeirUnworthy,.yes,.yes⟩
def knowledge : Knowledge := ⟨scope,standing.person,occurred "Erste rechtlich ausreichende Kenntnis K1" 710,.yes,.unknown⟩
def period : Period := ⟨scope,knowledge,⟨some 710,some 1200,.yes⟩,
  ⟨.no,.no,.no,.yes,{}⟩,⟨some 600,some 20000,.yes⟩⟩
def judgment : Judgment := ⟨scope,suit.caseNumber,suit.court,suit.claimDocument,
  occurred "Stattgebendes Urteil J7" 900,occurred "Rechtskraft im selben Ausschnitt RJ92" 970,.yes,.yes,.unknown⟩
def review : Review := ⟨originalGround,.first devolution,scope,standing,forgiveness,suit,period,.service,some judgment⟩
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem direct_and_contingent_standing_do_not_install_a_successor_or_allow_a_fremdposition :
    let conditional := {standing with benefit := .subjectToRemovalOfAnother "Karin" .yes (.largerShare (mkRat 1 8) (mkRat 1 4) .yes)}
    let samePerson := {standing with benefit := .subjectToRemovalOfAnother matter.affectedPerson .yes (.accruesRight "Anderer Anteil" .yes)}
    let foreign := {standing with scope.right := "Anderer Anfall"}
    let idealOnly := {standing with benefit := .directly .noLegalBenefit}
    (standing.applies scope matter).established && (conditional.applies scope matter).established &&
    (samePerson.applies scope matter).established false && (foreign.applies scope matter).established false &&
    (idealOnly.applies scope matter).established false := by
  decide +kernel

theorem subsequent_inheritance_routes_through_the_bound_predecessor_and_predeath_service_does_not_suffice :
    let preceding := {devolution with holder := "Davor eingesetzter Vorerbe"}
    let target := {review with position := .successive preceding "Genau die Nacherbfolge hinter T7" .yes}
    let unrelatedPreceding := {target with position := .successive preceding "Genau die Nacherbfolge hinter T7" .no}
    let preDeathSuit := {suit with filed.atTime := 574, served.atTime := 588}
    review.available.established && target.available.established && unrelatedPreceding.available.established false &&
    ({review with suit := preDeathSuit}.available).established false := by
  decide +kernel

theorem statutory_deadline_retroactivity_does_not_replace_actual_service_in_the_claim :
    let late := {suit with served.atTime := 1210}
    let relation := DateOfProcedureForDeadline.filingUnder167 suit.caseNumber filed.name served.name .yes
    let foreign := DateOfProcedureForDeadline.filingUnder167 suit.caseNumber filed.name "Andere Zustellung" .yes
    let noService := {suit with served.established := .no}
    let tooLate := {review with suit := late}
    let withRelation := {tooLate with deadlineDate := relation}
    review.timely.established && tooLate.timely.established false && withRelation.timely.established &&
    ({tooLate with deadlineDate := foreign}.timely).established false &&
    ({review with suit := noService, deadlineDate := relation}.timely).established false &&
    (withRelation.deadlineDate.time withRelation.suit == some 760) && withRelation.suit.served.atTime == 1210 := by
  decide +kernel

theorem equivalent_statutory_adjustments_extend_only_the_relative_deadline :
    let afterStart := {period with adjustments := ⟨.yes,.no,.no,.yes,⟨some 710,some 1300,.yes⟩⟩}
    let afterAbsolute := {afterStart with absoluteEnd.firstAfter := some 1205}
    let badDeemedStart := {period with knowledge.learned.atTime := 500, ordinaryEnd.start := some 600}
    let goodDeemedStart := {badDeemedStart with knowledge.statutoryClockStartsAtAvailabilityForEarlierKnowledge := .yes}
    (afterStart.timely originalGround standing devolution.event 1210).established &&
    (afterAbsolute.timely originalGround standing devolution.event 1210).established false &&
    (badDeemedStart.annualStart originalGround standing devolution.event).isNone &&
    goodDeemedStart.annualStart originalGround standing devolution.event == some 600 := by
  decide +kernel

theorem final_judicial_effect_and_prior_forgiveness_are_separate_findings :
    let f := ForgivenessFile.recorded ⟨scope,context.decedent,matter.affectedPerson,occurred "Rechtswirksame Verzeihung V91" 400,.yes⟩
    let fOther := ForgivenessFile.recorded ⟨{scope with cause := "Anderer Vorwurf"},context.decedent,matter.affectedPerson,
      occurred "Anderer Vorgang VA9" 400,.yes⟩
    let defectiveFinality := {judgment with final.atTime := 890}
    let alias := {judgment with final.name := suit.served.name}
    let caseForgiven := {review with forgiveness := f}
    caseForgiven.operativeJudgment.established && caseForgiven.available.established false &&
    openGuard ({review with forgiveness := fOther}.available) &&
    ({review with judgment := some defectiveFinality}.operativeJudgment).established false &&
    disputed ({review with judgment := some alias}.operativeJudgment) := by
  decide +kernel

def laterDocumentGround : InheritanceUnworthinessGrounds.Review :=
  let occurredAfterSuit := {initialConduct with occurrence.atTime := 865}
  let instrument : InheritanceUnworthinessGrounds.DispositionRef :=
    ⟨matter.key.estate,context.decedent,"Testament T7","Erbeinsetzung K18","Halber Anteil"⟩
  let retained : InheritanceUnworthinessGrounds.EffectReview :=
    ⟨matter.key,initialConduct.occurrence.name,instrument,.actualLoss,matter.opening.name,.excludedThroughOpening .yes⟩
  ⟨matter,.criminalDocumentAct occurredAfterSuit ⟨instrument,.section274,.yes,.yes⟩,some retained⟩

theorem a_later_first_material_event_cannot_support_the_preceding_actual_challenge :
    let nextPeriod := {period with knowledge.learned.atTime := 890, ordinaryEnd.start := some 890}
    let r := {review with wrong := laterDocumentGround,period := nextPeriod}
    r.wrong.grounding.conduct.occurrence.atTime > r.suit.served.atTime && !r.available.established := by
  decide +kernel

theorem a_definitely_unserved_lawsuit_has_no_dated_positive_reachability_statement :
    let noService := {suit with served.established := .no}
    let r := {review with suit := noService}
    r.available.established false && !r.findings.any (fun row => row.id == "2340-challenge-may-follow-the-relevant-confirmed-devolution" &&
      row.supported && row.eventAt == some 800) := by
  decide +kernel

theorem a_definitely_early_lawsuit_respects_the_earliest_possible_calendar_boundary :
    let openExtension := {period with adjustments.forceMajeure := .unknown}
    openExtension.ordinaryEnd.boundary 710 == some 1200 && review.suit.served.atTime < 1200 &&
    ({review with period := openExtension}.timely).established := by
  decide +kernel

theorem the_alias_of_two_positively_dated_knowledge_and_service_events_is_disputed :
    let incompatible := {period with knowledge.learned.name := served.name}
    let r := {review with period := incompatible}
    r.period.knowledge.learned.atTime != r.suit.served.atTime && !r.timely.established && disputed r.timely := by
  decide +kernel

#print axioms direct_and_contingent_standing_do_not_install_a_successor_or_allow_a_fremdposition
#print axioms subsequent_inheritance_routes_through_the_bound_predecessor_and_predeath_service_does_not_suffice
#print axioms statutory_deadline_retroactivity_does_not_replace_actual_service_in_the_claim
#print axioms equivalent_statutory_adjustments_extend_only_the_relative_deadline
#print axioms final_judicial_effect_and_prior_forgiveness_are_separate_findings
#print axioms a_later_first_material_event_cannot_support_the_preceding_actual_challenge
#print axioms a_definitely_unserved_lawsuit_has_no_dated_positive_reachability_statement
#print axioms a_definitely_early_lawsuit_respects_the_earliest_possible_calendar_boundary
#print axioms the_alias_of_two_positively_dated_knowledge_and_service_events_is_disputed

end GermanLegalLean.Verification.IndependentInheritanceUnworthinessChallenge
