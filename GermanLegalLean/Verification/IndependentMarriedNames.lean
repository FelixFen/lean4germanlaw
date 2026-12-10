import GermanLegalLean.Statutes.BGB.MarriageNameVariations

namespace GermanLegalLean.Independent.NameLaw2026

open GermanLegalLean
open GermanLegalLean.BGB
open MarriedNames MarriageNameVariations
open KinshipAndParentage (Event)
open MarriageImpediments (Key)
open AdoptionStatusAndName (RecordedFamilyName)

set_option maxRecDepth 18000
set_option maxHeartbeats 28000000

private def key : Key := ⟨"Ehe F83", "Adam Dorne", "Tara Böhme"⟩
private def context : MarriedNames.Context := ⟨key, 1812240000, 1896912000, .yes, .yes⟩
private def later (delta : Tick) : Tick := context.wedding + delta
private def currentMarriage (atTime : Tick) : CurrentMarriage := ⟨context, atTime, .yes⟩

private def certification (joint : Bool) : Form.Facts :=
  let signed : Form.DeclarationFacts := {actualDocument := .yes, certifiedPaperSignature := .yes}
  {declarations := if joint then .bilateral signed signed else .single signed,
    authenticationChoice := .unrestricted}

private def filing (kind : FilingKind) (id who : String) (made reached : Tick)
    (ceremony : Evidence := .no) (certify : Bool := true) : Filing :=
  let second := if kind == .common then some key.second else none
  ⟨key, id, kind, who, second, made, Event.known reached, "Standesamt Kieswerder",
    .yes, .yes, ceremony, if certify then some (certification (kind == .common)) else none, .yes⟩

private def registered (who : String) (role : NameRole) (t : Tick) (n : RecordedFamilyName) :
    AttestedName :=
  ⟨key, who, role, t, "Registerbeleg R439", n, .yes⟩

private def firstName : RecordedFamilyName :=
  ⟨"Dorne von der Furt-Ebel", ["Dorne", "von der Furt", "Ebel"]⟩

private def secondName : RecordedFamilyName := ⟨"Böhme-Kapp", ["Böhme", "Kapp"]⟩

private def normal (atTime : Tick) (r : SingleRoute := .birth) : Designation :=
  ⟨currentMarriage atTime, filing .common "Gemeinsame Namensbestimmung N9" key.first atTime atTime
    (if atTime == context.wedding then .yes else .no) (atTime != context.wedding),
    .single r (registered key.first r.role atTime ⟨"Dorne", ["Dorne"]⟩) .whole, .noneThroughFiling .yes⟩

private def double (e : Evidence) : Designation :=
  let n := normal context.wedding
  let p : DoublePart := ⟨registered key.first .birthRegister context.wedding firstName, .birth, "von der Furt"⟩
  let q : DoublePart := ⟨registered key.second .currentlyCarried context.wedding secondName, .current, "Kapp"⟩
  {n with choice := .double p q false e}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

private def found (id : String) (rows : List (Branch String)) : Bool :=
  rows.any fun row => row.id == id && row.guard.established

theorem whose_registered_component_counts_matters_more_than_its_number_of_words :
    let hyphen := double .no
    let blank := double .yes
    let t := context.wedding
    let foreign : DoublePart := ⟨registered key.first .birthRegister t firstName, .birth, "von der Furt-Ebel"⟩
    let second : DoublePart := ⟨registered key.second .currentlyCarried t secondName, .current, "Kapp"⟩
    hyphen.effective.established && blank.effective.established &&
    hyphen.choice.name.any (fun n => n.display == "Kapp-von der Furt") &&
    blank.choice.name.any (fun n => n.display == "Kapp von der Furt") &&
    openGuard (double .unknown).effective &&
    {hyphen with choice := .double foreign second false .no}.effective.established false := by decide

theorem subsets_may_keep_two_components_of_one_spouses_legally_recorded_name :
    let t := context.wedding
    let n := normal t
    let a := registered key.first .birthRegister t firstName
    let b := ⟨"Dorne-Ebel", ["Dorne", "Ebel"]⟩
    let invalid := ⟨"Dorne-Menger", ["Dorne", "Menger"]⟩
    {n with choice := .single .birth a (.subset b .yes)}.effective.established &&
    {n with choice := .single .birth a (.subset invalid .yes)}.effective.established false &&
    {n with choice := .single .birth {a with atTime := later 1} (.subset b .yes)}.effective.established false := by decide

theorem certificate_and_receipt_have_separate_exact_times :
    let d := normal (later 500) .current
    let reached := later 700
    let revised := {d with filing.received := .known reached}
    let before := {revised with marriage.context.asOf := later 699}
    let wrongDay := registered key.first .currentlyCarried reached ⟨"Dorne", ["Dorne"]⟩
    revised.effective.established && before.effective.established false &&
    revised.rules.any (fun row => row.id == "both-spouses-carry-chosen-common-surname" &&
      row.eventAt == some reached) &&
    {revised with choice := .single .current wrongDay .whole}.effective.established false &&
    openGuard {revised with filing.form := none}.effective &&
    {revised with filing.second := none}.effective.established false := by decide

theorem keeping_the_original_surname_needs_a_confirmed_absence_of_designation :
    let single : NoDesignation := ⟨currentMarriage (later 700), key.second, .yes,
      registered key.second .atWedding context.wedding secondName⟩
    single.keeps.established &&
    openGuard {single with noCommonNameDesignatedThroughAssessment := .unknown}.keeps &&
    {single with nameAtWedding.atTime := later 2}.keeps.established false := by decide

private def firstCommon : CommonNameAt := ⟨key, "Gemeinsame Namensbestimmung N9", context.wedding,
  context.wedding, ⟨"Dorne", ["Dorne"]⟩, [key.first], .continuesThrough (later 80000), .yes⟩

theorem earlier_designation_now_blocks_repeated_ordinary_choice_and_expires_at_an_exact_time :
    let first := normal context.wedding
    let secondOfSameMarriage := normal (later 30000)
    let newChoice := Choice.single .birth (registered key.second .birthRegister (later 30000) secondName) .whole
    let earlier := {secondOfSameMarriage with filing.id := "Zweite Bestimmung T50", choice := newChoice}
    let repeatAttempt := {earlier with history := .existing firstCommon}
    let ceased := {firstCommon with validity := .ceasedAt (later 30000)}
    first.effective.established && repeatAttempt.effective.established false &&
    openGuard {earlier with history := .unknown}.effective &&
    (CommonNameAt.fromDesignation first).any (fun n =>
      (n.bound context carrySource context.wedding).established &&
      openGuard (n.bound context carrySource (later 60000))) &&
    (ceased.bound context carrySource (later 29999)).established &&
    (ceased.bound context carrySource (later 30000)).established false &&
    (ceased.bound context carrySource (later 30001)).established false := by decide

private def newDouble (old : CommonNameAt) (c : MarriedNames.Context) (claimToBeEarlier : Evidence) :
    Designation :=
  let t := later 30000
  let first : DoublePart := ⟨registered key.first .birthRegister t firstName, .birth, "Ebel"⟩
  let second : DoublePart := ⟨registered key.second .currentlyCarried t secondName, .current, "Kapp"⟩
  ⟨⟨c, t, .yes⟩, filing .common "Doppelname T51" key.first t (t + 5), .double first second true .yes,
    .transitionalDouble old ⟨1746057600, .yes, claimToBeEarlier⟩⟩

theorem lawfully_documented_transition_can_select_only_a_joint_double_name :
    let earlier := 1719792000
    let oldMarriage := {context with wedding := earlier}
    let older := {firstCommon with designationAt := earlier, effectiveAt := earlier}
    let change := newDouble older oldMarriage .yes
    let single := Choice.single .current (registered key.second .currentlyCarried (later 30000) secondName) .whole
    change.effective.established &&
    change.choice.name.any (fun n => n.display == "Ebel Kapp") &&
    (newDouble older oldMarriage .no).effective.established false &&
    {change with choice := single}.effective.established false := by decide

theorem transition_rejects_postreform_marriage_and_flags_a_conflicting_cohort_claim :
    let transition := (1746057600 : Tick)
    let afterCutoff := newDouble firstCommon context .yes
    let earlier := 1719792000
    let oldMarriage := {context with wedding := earlier}
    let oldName := {firstCommon with designationAt := earlier, effectiveAt := earlier}
    let unattested := {newDouble oldName oldMarriage .yes with history := .transitionalDouble oldName ⟨transition, .unknown, .yes⟩}
    let noLongerName := {oldName with validity := .ceasedAt (transition - 1)}
    context.wedding > transition ∧
      afterCutoff.effective.established false ∧
      afterCutoff.effective.premises.any (fun p => p.evidence == .disputed) ∧
      openGuard unattested.effective ∧
      (newDouble noLongerName oldMarriage .yes).effective.established false := by decide

private def currentlyDivorced : FormerMarriage := ⟨context, key.second, firstCommon, .divorced,
  Event.known (later 59000), .yes⟩

theorem certified_reacquisition_changes_the_retained_name_after_the_legally_effective_end :
    let former := currentlyDivorced
    let r : Reacquisition := ⟨former, filing .regain "Wiederannahme W18" key.second (later 60000) (later 60030),
      .previouslyCarried, registered key.second .beforeCommonName context.wedding secondName⟩
    former.keepRule.guard.established && r.effective.established &&
    {r with chosenName.atTime := later 59000}.effective.established false &&
    {r with former.legallyEffectiveEnd := .known (later 60001)}.effective.established false &&
    openGuard {r with filing.form := none}.effective := by decide

private def companionChoice : CompanionChoice :=
  ⟨.carriedWhenCommonNameChosen,
    registered key.second .currentlyCarried context.wedding secondName, "Kapp", .suffix, .no⟩

private def addition (t : Tick) : Companion :=
  ⟨.duringMarriage (currentMarriage t) firstCommon,
    filing .companion "Begleitname B23" key.second t (t + 1),
    companionChoice, .noneThroughDeclaration .yes⟩

theorem companion_uses_original_selection_time_and_a_one_component_marital_name :
    let x := addition (later 400)
    let doubleName : CommonNameAt := {firstCommon with name := ⟨"Dorne Peters", ["Dorne", "Peters"]⟩}
    let contributor := {firstCommon with contributors := [key.second]}
    let twoNames := {x with situation := .duringMarriage (currentMarriage (later 400)) doubleName}
    let fromContributor := {x with situation := .duringMarriage (currentMarriage (later 400)) contributor}
    x.effective.established &&
    (x.choice.name firstCommon).any (fun n => n.display == "Dorne Kapp") &&
    twoNames.effective.established false && fromContributor.effective.established false &&
    {x with choice.original.atTime := later 400}.effective.established false := by decide

private def revocation (kind : AdjustmentKind) (who : String) : Revocation :=
  let t := later 750
  ⟨.duringMarriage (currentMarriage t) firstCommon,
   ⟨key, "Ursprüngliche Form S8", firstCommon.id, kind, who, later 130, .yes⟩,
   filing kind.revocationFiling "Widerruf U58" who t (t + 1)⟩

theorem companion_revocation_must_be_certified_and_bars_only_the_related_renewal :
    let c := addition (later 1200)
    let rev := revocation .companion key.second
    let foreign := revocation .companion key.first
    let tooEarly := addition (later 600)
    rev.effective.established && openGuard {rev with filing.form := none}.effective &&
    {c with revocations := .invoked rev .yes}.effective.established false &&
    openGuard {c with revocations := .invoked foreign .yes}.effective &&
    {tooEarly with revocations := .invoked rev .yes}.effective.established := by decide

private def proposed (grounds : AdaptationGrounds) : Adaptation :=
  let t := later 1200
  ⟨currentMarriage t, firstCommon, filing .adapt "Sprachliche Form A31" key.second t (t + 1),
    ⟨"Dornowa", ["Dornowa"]⟩, .yes, grounds, .noneThroughDeclaration .yes⟩

private def originPermission : ForeignPermission :=
  ⟨"Fallstaat L", "Vorgegebene ausländische Regel des synthetischen Beispiels", .yes⟩

theorem sorbian_and_the_two_foreign_paths_are_independent_requirements :
    let sorbian := proposed ⟨.yes, .yes, none, .unknown, .unknown⟩
    let linguistic := proposed ⟨.no, .no, some originPermission, .no, .yes⟩
    let personal := proposed ⟨.no, .no, some originPermission, .yes, .no⟩
    let neither := proposed ⟨.no, .no, some originPermission, .no, .no⟩
    sorbian.effective.established && linguistic.effective.established && personal.effective.established &&
    neither.effective.established false &&
    found "adaptation-authorized-by-foreign-law-and-names-linguistic-origin" linguistic.rules &&
    !found "adaptation-authorized-by-foreign-law-and-spouses-origin" linguistic.rules &&
    {linguistic with grounds.foreignPermission := some {originPermission with permitsExactAdaptation := .no}}.effective.established false := by decide

theorem adaptation_revocation_and_companion_revocation_remain_independent :
    let a := proposed ⟨.yes, .yes, none, .unknown, .unknown⟩
    let companion := revocation .companion key.second
    let explicitlyAdaptation := revocation .adaptation key.second
    {a with revocations := .invoked explicitlyAdaptation .yes}.effective.established false &&
    {a with revocations := .invoked companion .yes}.effective.established &&
    openGuard {a with revocations := .invoked companion .unknown}.effective &&
    a.effective.established := by decide

theorem inconsistent_card_of_prior_revocation_cannot_prove_that_a_fresh_adaptation_is_allowed :
    let a := proposed ⟨.yes, .yes, none, .unknown, .unknown⟩
    let adaptation := revocation .adaptation key.second
    let inconsistent := {adaptation with original.kind := .companion}
    let candidate := {a with revocations := .invoked inconsistent .yes}
    adaptation.effective.established &&
    inconsistent.effective.established false &&
    openGuard candidate.effective &&
    candidate.effective.premises.any (fun p => p.evidence == Evidence.disputed) := by decide

#print axioms whose_registered_component_counts_matters_more_than_its_number_of_words
#print axioms subsets_may_keep_two_components_of_one_spouses_legally_recorded_name
#print axioms certificate_and_receipt_have_separate_exact_times
#print axioms keeping_the_original_surname_needs_a_confirmed_absence_of_designation
#print axioms earlier_designation_now_blocks_repeated_ordinary_choice_and_expires_at_an_exact_time
#print axioms lawfully_documented_transition_can_select_only_a_joint_double_name
#print axioms transition_rejects_postreform_marriage_and_flags_a_conflicting_cohort_claim
#print axioms certified_reacquisition_changes_the_retained_name_after_the_legally_effective_end
#print axioms companion_uses_original_selection_time_and_a_one_component_marital_name
#print axioms companion_revocation_must_be_certified_and_bars_only_the_related_renewal
#print axioms sorbian_and_the_two_foreign_paths_are_independent_requirements
#print axioms adaptation_revocation_and_companion_revocation_remain_independent
#print axioms inconsistent_card_of_prior_revocation_cannot_prove_that_a_fresh_adaptation_is_allowed

end GermanLegalLean.Independent.NameLaw2026
