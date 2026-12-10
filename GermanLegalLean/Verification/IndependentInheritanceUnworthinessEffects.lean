import GermanLegalLean.Statutes.BGB.InheritanceUnworthinessEffects
import GermanLegalLean.Verification.IndependentInheritanceUnworthinessChallenge

namespace GermanLegalLean.Verification.IndependentInheritanceUnworthinessEffects

open GermanLegalLean.BGB

open InheritanceUnworthinessEffects
open GermanLegalLean.Verification.IndependentInheritanceUnworthinessChallenge (context matter review scope judgment devolution)

set_option maxRecDepth 22000
set_option maxHeartbeats 80000000

def living (name : String) : IntestateSuccession.Person := ⟨name,{atFall := .living}⟩
def successors : IntestateSuccession.Family := {
  people := [living "Adele",living "Karel"]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line "Adele" .yes .yes [],.line "Karel" .yes .yes []],.yes⟩}
def legalScenario : IntestateSuccession.Facts := ⟨context,successors,none,.yes,[],[]⟩
def withVictim : IntestateSuccession.Facts := {
  legalScenario with family.people := living matter.affectedPerson :: successors.people}
def statutory : StatutorySubstitution := ⟨scope,withVictim,.yes⟩
def changed : Review := ⟨review,.statutory statutory⟩
def exact : AlternativeAppointment := ⟨scope,matter.affectedPerson,"Dora","Ersatztestament T1","Klausel S4","Genau der betroffene hälftige Teil",.yes,.yes,.unknown⟩
def appointed : Review := ⟨review,.byOtherCalling exact⟩
def openGuard (g : Guard) : Bool := !g.established && !g.established false
def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem the_legal_recipients_are_independently_computed_and_erwerb_is_deemed_to_be_at_the_opening :
    let notYetFinal := {changed with challenge.judgment := some {judgment with finalInThisExactScope := .no}}
    let other := {changed with appointment := .statutory {statutory with scope.right := "Ein anderer Erbschaftsausschnitt"}}
    changed.devolutionDidNotOccur.established && changed.replacements ==
      some [⟨"Adele",context.estate,some (1 / 2)⟩,⟨"Karel",context.estate,some (1 / 2)⟩] &&
    review.standing.person != "Adele" && review.standing.person != "Karel" &&
    changed.legalStart == some 600 && changed.legalStart != some 970 &&
    notYetFinal.devolutionDidNotOccur.established false && notYetFinal.replacements.isNone && other.replacements.isNone := by
  decide +kernel

theorem the_exact_testamentary_substitute_and_its_nacherbzeitpunkt_need_distinct_reviews :
    let different := {appointed with appointment := .byOtherCalling {exact with scope.right := "Anderer geschützter Anteil"}}
    let checkedButUnfallen := {appointed with appointment := .byOtherCalling {exact with isAlreadyCalledInThisCase := .no}}
    let preceding := {devolution with holder := "Selbständig zugeordneter Vorerbe"}
    let successive := {appointed with challenge.position := .successive preceding "Festgestellte spätere Berufung" .yes}
    appointed.replacements == some [⟨"Dora",exact.identifiedEstatePart,none⟩] && appointed.legalStart == some context.fallAt &&
    different.replacements.isNone && checkedButUnfallen.replacements.isNone &&
    successive.replacements.isSome && openGuard successive.retroactive && successive.legalStart.isNone := by
  decide +kernel

theorem a_complete_comparison_can_calculate_statutory_substitution_without_an_outsider :
    let onlyFamily := {statutory with family := legalScenario}
    let r := {changed with appointment := .statutory onlyFamily}
    (legalScenario.family.person matter.affectedPerson).isNone &&
    (onlyFamily.asDeadAtOpening matter.affectedPerson).shares.isSome && r.devolutionDidNotOccur.established &&
    r.replacementBasis.established && r.replacements.isSome := by
  decide +kernel

theorem an_express_earlier_death_of_the_confirmed_original_heir_disputes_the_comparison :
    let deceased : IntestateSuccession.Person := ⟨matter.affectedPerson,{atFall := .predeceased}⟩
    let conflict := {statutory with family.family.people := deceased :: successors.people}
    let r := {changed with appointment := .statutory conflict}
    devolution.legallyReachedThisHeirInThisScope == .yes && r.devolutionDidNotOccur.established &&
    !r.replacementBasis.established && disputed r.replacementBasis := by
  decide +kernel

theorem a_single_id_for_differently_dated_death_and_finality_disputes_the_judicial_basis :
    let finality := {judgment with final.name := matter.opening.name}
    let r := {changed with challenge.judgment := some finality}
    finality.final.atTime != matter.opening.atTime && !r.devolutionDidNotOccur.established &&
    disputed r.devolutionDidNotOccur && r.replacements.isNone && r.legalStart.isNone := by
  decide +kernel

#print axioms the_legal_recipients_are_independently_computed_and_erwerb_is_deemed_to_be_at_the_opening
#print axioms the_exact_testamentary_substitute_and_its_nacherbzeitpunkt_need_distinct_reviews
#print axioms a_complete_comparison_can_calculate_statutory_substitution_without_an_outsider
#print axioms an_express_earlier_death_of_the_confirmed_original_heir_disputes_the_comparison
#print axioms a_single_id_for_differently_dated_death_and_finality_disputes_the_judicial_basis

end GermanLegalLean.Verification.IndependentInheritanceUnworthinessEffects
