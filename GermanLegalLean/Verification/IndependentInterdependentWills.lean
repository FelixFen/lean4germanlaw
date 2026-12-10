import GermanLegalLean.Statutes.BGB.JointTestamentInterdependence

namespace GermanLegalLean.Verification.IndependentInterdependentWills

open GermanLegalLean GermanLegalLean.BGB
open JointTestamentInterdependence
open JointTestamentForms (JointInstrument)
open TestamentaryDesignations (Will)
open TestamentaryDesignations.Execution (Facts)
open TestamentRevocationSequence (SubsequentRevocation)
open InheritanceAcceptance (Observed)

private def will (person : String) (when : Tick) : Will :=
  ⟨⟨"W-19", "Zusammenhängende Zuwendungen", 1300, .yes⟩,
    "Eigenhändige Doppelurkunde W-19", person, Observed.at when⟩
private def kira := will "Kira Winter" 100
private def arun := will "Arun Winter" 600
private def personalForm (w : Will) : Facts := ⟨w, .yes, .personal w.testator .yes⟩
private def joint : JointInstrument :=
  ⟨personalForm kira, personalForm arun, "Ehe von Kira und Arun", .spouses .yes, .yes⟩
private def gift (w : Will) (clause recipient : String) (k : Kind) : Disposition :=
  ⟨w.id, clause, w.testator, k, .yes, some ⟨recipient, .yes⟩⟩
private def reciprocal : DispositionPair := ⟨joint,
  gift kira "Ki-1" arun.testator .heirAppointment,
  gift arun "Ar-2" kira.testator .legacy⟩
private def nullity : NullityWitness :=
  ⟨kira, "Ki-1", ⟨"Prüfvermerk vom Nachlassgericht N2", 900, .yes⟩, .yes⟩
private def revocation (when : Tick) (clause : String) : SubsequentRevocation :=
  .externallyAssessed ⟨kira, .individualDisposition clause .yes, kira.testator,
    ⟨"Individuelle Widerrufsakte R4", when, .yes⟩, .yes⟩
private def specific (when : Tick) : SpecialRevocation :=
  ⟨kira,"Ki-1","Ar-2",arun.testator,joint.relation,⟨"Geprüfter besonderer Widerruf V9",when,.yes⟩,.yes⟩
private def linked : Result := ⟨
  ⟨reciprocal, .assessmentUsesPresumption .mutualBenefits (.doubtAfterReview .yes)⟩,
  .first, .nullity nullity⟩
private def survivingPair : DispositionPair :=
  {reciprocal with second := gift arun "Ar-3" "Familie Fabian" .legacy}
private def relatedToKira : SurvivorBenefit :=
  ⟨.first, "Ar-3", "Familie Fabian", kira.testator, .yes, .related .yes⟩
private def presumesConditional (s : SurvivorBenefit) : Interdependence := ⟨
  survivingPair, .assessmentUsesPresumption (.benefitForSurvivingSpouseAndRelatedPerson s)
    (.doubtAfterReview .yes)⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def counterpartEvent (r : Result) (when : Tick) : Bool :=
  r.findings.any fun found =>
    found.id == "2270-nullity-or-revocation-of-the-linked-disposition-invalidates-the-other" &&
    found.subject == "Eigenhändige Doppelurkunde W-19 · Arun Winter · Ar-2" && found.supported && found.eventAt == some when

set_option maxRecDepth 17000
set_option maxHeartbeats 33000000

theorem only_counterpart_of_a_confirmed_exact_episode_is_treated_as_ineffective :
    linked.otherIneffective.established &&
    ({linked with episode := .nullity {nullity with clause := "Ki-3"}}).otherIneffective.established false &&
    openGuard ({linked with episode := .revocation (revocation 800 "Ki-1")}).otherIneffective &&
    ({linked with episode := .specialRevocation (specific 800)}).otherIneffective.established &&
    ({linked with episode := .revocation (revocation 800 "Ki-3")}).otherIneffective.established false &&
    openGuard ({linked with episode := .unknown}).otherIneffective &&
    openGuard ({linked with dependence.proof := .unknown}).otherIneffective := by decide +kernel

theorem both_named_people_and_scope_of_the_presumption_are_needed :
    (presumesConditional relatedToKira).presumed.established &&
    (presumesConditional {relatedToKira with closeTo := arun.testator}).presumed.established false &&
    (presumesConditional {relatedToKira with forSurvivalOfInitialBeneficiary := .no}).presumed.established false &&
    (presumesConditional {relatedToKira with tie := .otherwiseClose .yes}).presumed.established &&
    openGuard (presumesConditional {relatedToKira with tie := .unknown}).presumed &&
    ({linked with dependence.proof :=
      .assessmentUsesPresumption .mutualBenefits (.settledAfterReview .yes)}).otherIneffective.established false :=
  by decide +kernel

theorem four_types_are_eligible_and_a_different_type_does_not_suffer_the_coupled_effect :
    linked.otherIneffective.established &&
    ({linked with dependence.pair.second.actualKind := .choiceOfSuccessionLaw}).otherIneffective.established &&
    ({linked with dependence.pair.second.actualKind := .charge}).otherIneffective.established &&
    ({linked with dependence.pair.second.actualKind := .other}).otherIneffective.established false &&
    openGuard ({linked with dependence.pair.second.actualKind := .unknown}).otherIneffective := by decide +kernel

theorem revocation_has_no_coupled_effect_before_both_personal_declarations :
    300 < arun.executed.time.getD 0 ∧
    ({linked with episode := .revocation (revocation 300 "Ki-1")}).otherIneffective.established false = true ∧
    counterpartEvent {linked with episode := .revocation (revocation 300 "Ki-1")} 300 = false ∧
    openGuard ({linked with episode := .revocation (revocation 600 "Ki-1")}).otherIneffective = true ∧
    counterpartEvent {linked with episode := .revocation (revocation 800 "Ki-1")} 800 = false ∧
    counterpartEvent {linked with episode := .specialRevocation (specific 800)} 800 = true := by decide +kernel

theorem an_excluded_type_has_no_statutory_presumption_and_an_unclassified_type_remains_open :
    let foreign := {linked with dependence.pair.second.actualKind := .other}
    foreign.dependence.presumed.established false && foreign.otherIneffective.established false &&
    openGuard ({linked with dependence.pair.second.actualKind := .unknown}).dependence.presumed := by decide +kernel

theorem specific_validation_is_confined_to_the_two_named_clauses_and_original_relationship :
    ({linked with episode := .specialRevocation (specific 800)}).otherIneffective.established &&
    ({linked with episode := .specialRevocation {specific 800 with opposingClause := "Andere Klausel"}}).otherIneffective.established false &&
    ({linked with episode := .specialRevocation {specific 800 with opposingPerson := "Andere Person"}}).otherIneffective.established false &&
    ({linked with episode := .specialRevocation {specific 800 with marriageOrPartnership := "Fremde Beziehung"}}).otherIneffective.established false &&
    openGuard ({linked with episode := .specialRevocation {specific 800 with verifiedSpecificProcedure := .unknown}}).otherIneffective :=
  by decide +kernel

#print axioms specific_validation_is_confined_to_the_two_named_clauses_and_original_relationship
#print axioms only_counterpart_of_a_confirmed_exact_episode_is_treated_as_ineffective
#print axioms both_named_people_and_scope_of_the_presumption_are_needed
#print axioms four_types_are_eligible_and_a_different_type_does_not_suffer_the_coupled_effect
#print axioms revocation_has_no_coupled_effect_before_both_personal_declarations
#print axioms an_excluded_type_has_no_statutory_presumption_and_an_unclassified_type_remains_open

end GermanLegalLean.Verification.IndependentInterdependentWills
