import GermanLegalLean.Statutes.BGB.MarriageAnnulmentGrounds
import GermanLegalLean.Statutes.BGB.MarriageAnnulmentProcedure

namespace GermanLegalLean.BGB.IndependentMarriageAnnulment

open Std.Time
open AvoidanceGrounds (Moment)
open MarriageImpediments (Case Key)
open MarriageAnnulmentGrounds
open MarriageAnnulmentExclusions
open MarriageAnnulmentProcedure
open KinshipAndParentage (Event)

set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

private def date := PlainDate.ofYearMonthDayClip
private def whenAt (day : Deadlines.Date) (second : Fin 86400 := 0) : Moment := ⟨day,second⟩
private def stamp (day : Moment) : Tick := day.tick?.getD 0
private def key : Key := ⟨"Ehe Kaldor/Neves", "Leonie Kaldor", "Miro Neves"⟩
private def court := "Familiengericht Talbruck"
private def wedding := whenAt (date 2027 4 11) 25200
private def asOf := whenAt (date 2034 11 19)
private def c : Case := ⟨key,stamp wedding,stamp asOf,.yes,.yes⟩
private def review (kind : Ground) : GroundReview := ⟨c,"Prüfgegenstand AN9",kind,key.first,.yes,.yes⟩
private def support (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any fun b => b.id == id && b.guard.established polarity
private def reportedTime (rows : List (Branch String)) (id : String) : Option Tick :=
  (rows.find? (·.id == id)).bind (·.eventAt)
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def application : JudicialApplication :=
  ⟨key,"Aktenzeichen A8",court,"Antrag A8-T4",key.first,.known (stamp (whenAt (date 2028 5 28) 41000)),.yes⟩
private def order : AnnulmentOrder :=
  ⟨key,application.docket,court,application.id,"Beschluss B4",.annulsMarriage,
    .known (stamp (whenAt (date 2028 8 12) 14000)),.known (stamp (whenAt (date 2028 9 15) 18000)),.yes,.yes⟩
private def atWedding : SpouseAtWedding := ⟨key,key.first,c.atTime,.yes⟩
private def deceit : InducedByFraud :=
  ⟨atWedding,"Erfundene Berufsausbildung",.otherSpouse,.known (c.atTime - 120),.yes,.yes,.yes,.no⟩
private def merits : MeritsReview :=
  ⟨application,⟨c,(review .fraud).id,.fraud deceit,.yes⟩,.yes,.no⟩

theorem finality_and_right_to_seek_are_different_questions :
    let filedButNotFinal := {order with final := {occurred := .no}, finalityOfThisExactOrder := .no}
    let noSubstantiveEntitlement := {merits with exclusionUnderSection1315OrOtherSpecialRule := .yes}
    merits.maySeekAnnulment.established &&
    (filedButNotFinal.issuedOnApplication c application).established &&
    (filedButNotFinal.dissolves c application).established false &&
    noSubstantiveEntitlement.maySeekAnnulment.established false &&
    (order.dissolves c noSubstantiveEntitlement.application).established := by decide

theorem only_the_specific_application_and_order_can_support_final_dissolution :
    let earlier := {order with final := .known (stamp (whenAt (date 2028 8 11)))}
    let other := {order with petition := "anderer Antrag T5"}
    let pending := {c with asOf := stamp (whenAt (date 2028 9 2))}
    (order.dissolves c application).established &&
    (earlier.dissolves c application).established false &&
    (other.dissolves c application).established false &&
    (order.dissolves pending application).established false &&
    (order.dissolves c {application with received := .known (stamp (whenAt (date 2028 8 14)))}).established false &&
    (openGuard (order.dissolves c {application with received := {occurred := .unknown, time := application.received.time}})) :=
  by decide

theorem deceit_distinguishes_financial_subject_and_knowledge_of_the_other_spouse :
    let outsider := {deceit with deceiver := .third "Amir Reis" .yes}
    (deceit.ground c).established &&
    (outsider.ground c).established &&
    ({outsider with deceiver := .third "Amir Reis" .no}.ground c).established false &&
    openGuard ({outsider with deceiver := .third "Amir Reis" .unknown}.ground c) &&
    ({deceit with deceitConcernsFinancialCircumstancesUnderException := .yes}.ground c).established false &&
    ({deceit with practiced := .known (c.atTime + 600)}.ground c).established false := by decide

private def affirmation : Confirmation :=
  ⟨key,(review .threat).id,key.first,"Erklärung bei Mediationsgespräch C73",.coercionEnded,
    stamp (whenAt (date 2027 5 1)),stamp (whenAt (date 2027 6 4)),.yes,.yes,.yes⟩

theorem confirmation_requires_the_correct_trigger_affected_person_and_capacity_at_that_act :
    let r := review .threat
    let test := fun (a : Confirmation) => a.effective r [.threat] [discoverySource]
    (test affirmation).established &&
    (test {affirmation with spouse := key.second}).established false &&
    (test {affirmation with trigger := .discoveredFraud}).established false &&
    (test {affirmation with declarationAt := affirmation.triggerAt - 1}).established false &&
    (test {affirmation with legallyCapableAtConfirmation := .no}).established false &&
    openGuard (test {affirmation with declarationAt := affirmation.triggerAt}) := by decide

private def priorDecision : PreviousUnionDecision :=
  ⟨key,(review .priorUnion).id,"Ehe vor Kaldor/Neves", "Scheidungsbeschluss S5",.divorce,
    stamp (whenAt (date 2027 2 7) 26000), stamp (whenAt (date 2027 4 11) 31000),.yes,.yes⟩

theorem earlier_union_requires_a_pronouncement_before_and_finality_after_the_exact_wedding :
    let r := review .priorUnion
    (priorDecision.excludes r).established &&
    ({priorDecision with pronouncedAt := c.atTime + 5}.excludes r).established false &&
    ({priorDecision with finalAt := c.atTime - 5}.excludes r).established false &&
    openGuard ({priorDecision with finalAt := c.atTime}.excludes r) &&
    ({priorDecision with concernsExactlyTheConflictingUnion := .no}.excludes r).established false :=
  by decide

private def fiveBoundary := whenAt (date 2032 4 12)
private def earlyDeath := whenAt (date 2030 4 12) 48000
private def livingTogether (through : Moment) : Cohabitation := ⟨key,wedding,through,.yes,.yes,none,.no⟩
private def noPending (boundary : Moment) : PendingAtBoundary := ⟨key,boundary.day,.no⟩
private def formId := "1315-statutory-cohabitation-and-no-pending-application-block-form-annulment"

theorem different_cohabitation_requirements_for_sham_and_defective_personal_form :
    let h := livingTogether (whenAt (date 2027 4 15))
    let r := review .personalForm
    let longer := livingTogether fiveBoundary
    let death := {livingTogether earlyDeath with deceasedAtEnd := some key.second, deathAtEndConfirmed := .yes}
    (h.excludesShamGround (review .noMaritalObligations)).established &&
    (h.excludesPersonalFormGround r (noPending fiveBoundary)).established false &&
    (longer.excludesPersonalFormGround r (noPending fiveBoundary)).established &&
    (longer.excludesPersonalFormGround r {noPending fiveBoundary with
      annulmentApplicationWasPendingAtThisBoundary := .yes}).established false &&
    (death.excludesPersonalFormGround r (noPending earlyDeath)).established &&
    (death.excludesPersonalFormGround r {noPending earlyDeath with
      annulmentApplicationWasPendingAtThisBoundary := .yes}).established false &&
    ({death with deceasedAtEnd := some "Dritte Person"}.excludesPersonalFormGround r (noPending earlyDeath)).established false :=
  by decide

theorem the_exclusion_event_uses_the_earliest_matching_statutory_boundary :
    let endOfEvidence := whenAt (date 2034 9 9) 72100
    let rows := cohabitationRules (review .personalForm) (livingTogether endOfEvidence) (noPending fiveBoundary)
    let death := {livingTogether earlyDeath with deceasedAtEnd := some key.second, deathAtEndConfirmed := .yes}
    let deathRows := cohabitationRules (review .personalForm) death (noPending earlyDeath)
    let wrongDay := cohabitationRules (review .personalForm) (livingTogether endOfEvidence) (noPending endOfEvidence)
    let pending := cohabitationRules (review .personalForm) death {noPending earlyDeath with
      annulmentApplicationWasPendingAtThisBoundary := .yes}
    support rows formId && reportedTime rows formId == fiveBoundary.tick? &&
    reportedTime rows formId != endOfEvidence.tick? &&
    support deathRows formId && reportedTime deathRows formId == earlyDeath.tick? &&
    reportedTime wrongDay formId == none && reportedTime pending formId == none := by decide

private def filed (who : String) (role : Standing) (atTime : Moment) : Petition :=
  ⟨key,(review .fraud).id,"Antrag D42",who,court,atTime,.yes,role⟩
private def personal := filed key.first (.spouse .yes .no)
private def representative := filed "Gesetzliche Vertreterin Roth" (.legalRepresentative key.first .yes .no .yes)
private def authorityName := "Behörde des Landes Z"
private def regulation (route : DesignationRoute) : AuthorityDesignation := ⟨key,authorityName,"Verordnung Z15","Land Z",route,.yes⟩

theorem standing_of_the_affected_spouse_prior_partner_and_acting_authority_stays_distinct :
    let day := whenAt (date 2027 6 9)
    let other := filed key.second (.spouse .yes .no) day
    let prior := filed "Früherer Ehegatte" (.earlierSpouseOrPartner "Aktenvermerk V2" .yes) day
    let office := filed authorityName (.authority (regulation (.highestStateAuthority "Delegation C5" .yes))) day
    ((personal day).standing (review .fraud)).established &&
    (other.standing (review .fraud)).established false &&
    (other.standing (review .personalForm)).established &&
    (prior.standing (review .priorUnion)).established &&
    (prior.standing (review .personalForm)).established false &&
    (office.standing (review .priorUnion)).established &&
    (office.standing (review .fraud)).established false &&
    ({office with role := .authority (regulation (.highestStateAuthority "Delegation C5" .no))}.standing (review .priorUnion)).established false :=
  by decide

theorem minor_acts_personally_and_the_authority_should_and_must_rules_follow_different_grounds :
    let day := whenAt (date 2027 6 9)
    let minor := filed key.first (.spouse .yes .yes) day
    let rep := filed "Vertreterin Roth" (.legalRepresentative key.first .yes .yes .yes) day
    let a : AuthorityInitiative := ⟨regulation .stateGovernment,.no,none,.yes⟩
    let confirmed := {affirmation with trigger := .adulthood}
    (minor.minorActsPersonally (review .minorFromSixteen)).established &&
    (rep.standing (review .minorFromSixteen)).established false &&
    ((representative day).standing (review .threat)).established &&
    (a.shouldPetition (review .prohibitedKinship)).established &&
    (a.shouldPetition (review .personalForm)).established false &&
    ({a with exceptionalHardshipToSpouseOrTheirChildRequiresKeepingMarriage := .yes}.shouldPetition
      (review .prohibitedKinship)).established false &&
    (a.mustPetition (review .minorFromSixteen)).established &&
    ({a with effectiveAdulthoodConfirmation := some confirmed}.mustPetition (review .minorFromSixteen)).established false :=
  by decide

private def calendar : TimeFile :=
  ⟨key,(review .fraud).id,"Antrag D42",[],.noneReviewed .yes,.yes,.yes,.no,court,.yes,
    [⟨date 2029 5 17,court,.no⟩,⟨date 2029 9 4,court,.no⟩,
      ⟨date 2031 5 19,court,.no⟩,⟨date 2031 5 20,court,.no⟩],5200,7⟩
private def trigger : StatutoryTrigger :=
  ⟨key,(review .fraud).id,key.first,.discoveryOfFraud,.occurred (whenAt (date 2028 5 17) 21000),.unknown,.yes,.unknown⟩
private def marriageExtant : DissolutionAtFiling := ⟨key,"Antrag D42",.no⟩
private def restoration : RestoredCapacityWindow :=
  ⟨key,(review .fraud).id,key.first,.occurred (whenAt (date 2029 3 4) 39000),.yes,.yes,.no⟩
private def deadlineRows (r : GroundReview) (p : Petition) (t := trigger) (d := marriageExtant) :=
  deadlineRules r p d calendar t restoration asOf
private def ordinaryId := "1317-ordinary-annulment-application-is-timely"
private def sixMonthId := "1317-own-petition-within-six-months-after-capacity-restored"
private def triggerId := "1317-trigger-and-start-of-ordinary-period"

theorem exclusion_deadlines_distinguish_one_year_three_years_and_legal_representative_knowledge :
    let atYear := personal (whenAt (date 2029 5 17) 70000)
    let afterYear := personal (whenAt (date 2029 5 18))
    let afterThree := personal (whenAt (date 2031 5 20))
    let delayedAwareness := whenAt (date 2028 8 2) 40100
    let t := {trigger with
      representativeAwareness := .occurred delayedAwareness
      awarenessConcernsThisRepresentative := .yes}
    let rep := representative (whenAt (date 2029 7 12))
    let threat := {trigger with kind := .coercionCeased}
    support (deadlineRows (review .fraud) atYear) ordinaryId &&
    support (deadlineRows (review .fraud) afterYear) ordinaryId false &&
    support (deadlineRows (review .threat) afterYear threat) ordinaryId &&
    support (deadlineRows (review .threat) afterThree threat) ordinaryId false &&
    support (deadlineRows (review .fraud) rep t) ordinaryId &&
    reportedTime (deadlineRows (review .fraud) rep t) triggerId == delayedAwareness.tick? := by decide

theorem recovery_period_and_marriage_still_existing_are_examined_at_filing :
    let day := whenAt (date 2029 9 4) 43123
    let permissible := deadlineRows (review .fraud) (personal day)
    let dissolution := {marriageExtant with alreadyDissolvedWhenFiled := .yes}
    support permissible ordinaryId false &&
    support permissible sixMonthId &&
    support (deadlineRows (review .fraud) (personal (whenAt (date 2029 9 5)))) sixMonthId false &&
    support (deadlineRows (review .fraud) (personal day) trigger dissolution) sixMonthId false &&
    support (deadlineRows (review .fraud) (personal day) trigger dissolution)
      "1317-already-dissolved-marriage-bars-annulment-application" := by decide

theorem discovery_of_the_ceremony_can_trigger_the_period_only_at_or_after_the_wedding :
    let oldNote := whenAt (date 2027 3 25) 43200
    let preWedding := {trigger with kind := .discoveryOfError,startEvent := .occurred oldNote}
    let rows := deadlineRows (review .unawareOfWedding) (personal (whenAt (date 2027 7 7))) preWedding
    let sameDayBefore := {preWedding with startEvent := .occurred (whenAt wedding.day 22000)}
    let exactly := {preWedding with startEvent := .occurred wedding}
    let after := {preWedding with startEvent := .occurred (whenAt wedding.day 26000)}
    let p := personal (whenAt (date 2027 7 7))
    let r := review .unawareOfWedding
    stamp oldNote < c.atTime && support rows triggerId false && reportedTime rows triggerId == none &&
    support rows ordinaryId false && support (deadlineRows r p sameDayBefore) triggerId false &&
    support (deadlineRows r p exactly) triggerId && support (deadlineRows r p after) ordinaryId := by decide

#print axioms finality_and_right_to_seek_are_different_questions
#print axioms only_the_specific_application_and_order_can_support_final_dissolution
#print axioms deceit_distinguishes_financial_subject_and_knowledge_of_the_other_spouse
#print axioms confirmation_requires_the_correct_trigger_affected_person_and_capacity_at_that_act
#print axioms earlier_union_requires_a_pronouncement_before_and_finality_after_the_exact_wedding
#print axioms different_cohabitation_requirements_for_sham_and_defective_personal_form
#print axioms the_exclusion_event_uses_the_earliest_matching_statutory_boundary
#print axioms standing_of_the_affected_spouse_prior_partner_and_acting_authority_stays_distinct
#print axioms minor_acts_personally_and_the_authority_should_and_must_rules_follow_different_grounds
#print axioms exclusion_deadlines_distinguish_one_year_three_years_and_legal_representative_knowledge
#print axioms recovery_period_and_marriage_still_existing_are_examined_at_filing
#print axioms discovery_of_the_ceremony_can_trigger_the_period_only_at_or_after_the_wedding

end GermanLegalLean.BGB.IndependentMarriageAnnulment
