import GermanLegalLean.Statutes.BGB.AccruedGainsAtTermination
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

open GermanLegalLean GermanLegalLean.BGB
open FamilySupport (Couple)
open MarriageImpediments (Key)
open MaritalPropertyAdministration AccruedGainsAtTermination
open Std.Time
open Std.Internal (mkRat)

namespace GermanLegalLean.Independent.AccruedGains

private def date (year : Year.Offset) (month : Month.Ordinal) (d : Day.Ordinal) : Tick :=
  (⟨PlainDate.ofYearMonthDayClip year month d,0⟩ : AvoidanceGrounds.Moment).tick?.getD 0
private def eventDate (d : Day.Ordinal) : Tick := date 2034 4 d
private def marriage : Key := ⟨"Ehe G63","Maren Groth","Richard Hauk"⟩
private def link : Couple := ⟨marriage,eventDate 2,eventDate 27,.yes,.yes,.no⟩
private def regime : Regime := ⟨link,date 2009 3 16,link.atTime,.noEffectiveDifferentAgreement .yes⟩
private def ending : EndOfRegime := ⟨marriage,"Beendigung G77",.known (eventDate 4),.yes⟩
private def probate : IntestateSuccession.Context :=
  ⟨"Prüfung am Stadtgericht Z101","Erbfall Märzweg",marriage.first,"Nachlass K58",eventDate 4,eventDate 27,.yes,.yes,.yes⟩
private def death : DeathContext := ⟨regime,ending,probate,marriage.first,marriage.second,.yes,.yes⟩

private def living (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def earlierDead (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .predeceased}⟩
private def stem (id : String) (desc : List IntestateSuccession.Tree := []) : IntestateSuccession.Tree :=
  .line id .yes .yes desc
private def survivor : IntestateSuccession.Spouse :=
  {id := marriage.second,existingMarriageAtFall := .yes,divorceRequirements := .no,
    decedentEntitledToAnnulment := .no,separationOfProperty := .no}
private def sole : IntestateSuccession.Family :=
  {people := [living marriage.second],legalRelationshipsReviewed := .yes,descendants := {rootsClosed := .yes},
    parents := {noEligibleSecondOrder := .yes},grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}}
private def childFamily : IntestateSuccession.Family :=
  {sole with people := [living marriage.second,living "Jakob Groth"],descendants := ⟨[stem "Jakob Groth"],.yes⟩}
private def grandparents : IntestateSuccession.Family := {
  sole with
    people := [living marriage.second,living "Lotte Kaiser",living "Helga Breuer",living "Rainer Bär",
      earlierDead "Moritz Kaiser",living "Grete Kaiser"]
    grandparents := {
      pairs := some ((stem "Lotte Kaiser",stem "Moritz Kaiser" [stem "Grete Kaiser"]),(stem "Helga Breuer",stem "Rainer Bär"))
      legalPairRolesComplete := .yes}}
private def review (family : IntestateSuccession.Family) : LegalShareReview :=
  ⟨{context := probate,family,spouse := some survivor,spouseHistoryClosed := .yes},
    marriage,probate.estate,.yes,.unknown⟩
private def child := review childFamily
private def neither : NoInheritanceAndNoLegacy := ⟨marriage,probate.estate,marriage.second,.no,.no⟩
private def renounced : RenunciationReview :=
  ⟨marriage,probate.estate,marriage.second,.known (eventDate 14),.yes,.absent .yes⟩
private def training : EducationSupport :=
  ⟨marriage,probate.estate,"Jakob Groth","Schulgeld einer fachlich geeigneten Weiterbildung",.yes,.yes,.yes,.yes,.yes⟩
private def aliveDescendants : IntestateSuccession.Family := {
  childFamily with
    people := [living marriage.second,living "Jakob Groth",earlierDead "Jan Groth"]
    descendants := ⟨[stem "Jakob Groth",stem "Jan Groth"],.yes⟩}
private def bothChildren := review aliveDescendants
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 29000000
set_option maxRecDepth 21000

theorem retained_legacy_or_inheritance_bars_the_combined_renunciation_route :
    let retainedLegacy := {neither with legacy := .yes}
    let retainedInheritance := {neither with heir := .yes}
    (retainedLegacy.monetaryRoute death).established false ∧
    (renounced.compulsoryRoute death retainedLegacy).established false ∧
    (renounced.compulsoryRoute death retainedInheritance).established false ∧
    undecided (renounced.compulsoryRoute death {neither with legacy := .unknown}) ∧
    (renounced.rules death retainedLegacy).any (fun b =>
      b.id == "renouncing-spouse-may-claim-compulsory-portion-alongside-equalization" &&
        b.guard.established false) ∧
    (renounced.compulsoryRoute death neither).established := by decide

theorem a_predeceased_descendant_triggers_a_disputed_education_claim :
    let formerChild := {training with recipient := "Jan Groth"}
    bothChildren.finalQuota death = some (mkRat 1 2) ∧

    (bothChildren.increasedByAdditionalQuarter death).established ∧
    undecided (formerChild.owed death bothChildren) ∧
    (formerChild.owed death bothChildren).premises.any (·.evidence == .disputed) := by decide

theorem an_individual_share_and_a_property_regime_are_evaluated_independently :
    child.baseQuota death = some (mkRat 1 4) ∧
    child.finalQuota death = some (mkRat 1 2) ∧
    ({child with actualGainsRealized := .no}.finalQuota death) = some (mkRat 1 2) ∧
    (review sole).finalQuota death = some 1 ∧
    ((review sole).increasedByAdditionalQuarter death).established false ∧
    ({child with actualStatutorySuccessionOfSurvivingSpouse := .no}.finalQuota death) = none ∧
    child.finalQuota {death with endWasByDeathOfThisSpouse := .no} = none := by decide

theorem the_same_estate_and_surviving_spouse_are_needed_and_divorce_can_exclude_inheritance :
    let divorce := {survivor with divorceRequirements := .yes, decedentConsentedToDivorce := .yes}
    let divorcedReview := {child with caseData.spouse := some divorce}
    let otherSpouse := {child with caseData.spouse := some {survivor with id := "Person außerhalb der Ehe"}}
    divorcedReview.finalQuota death = none ∧
    (divorcedReview.statutoryRoute death quarterSource).established false ∧
    otherSpouse.finalQuota death = none ∧
    child.finalQuota {death with estate.fallAt := eventDate 5} = none ∧
    undecided ({child with caseData.spouse := some {survivor with separationOfProperty := .yes}}.statutoryRoute death
      quarterSource) := by decide

theorem proven_mixed_grandparent_branch_has_a_base_quota_and_an_open_final_quota :
    let mixed := review grandparents
    mixed.baseQuota death = some (mkRat 5 8) ∧
    (mixed.statutoryRoute death quarterSource).established ∧
    mixed.finalQuota death = none ∧
    undecided (mixed.increasedByAdditionalQuarter death) := by decide

theorem the_small_route_checks_heir_legacy_and_compulsory_standing_separately :
    (neither.monetaryRoute death).established ∧
    ({neither with heir := .yes}.monetaryRoute death).established false ∧
    ({neither with legacy := .yes}.monetaryRoute death).established false ∧
    undecided ({neither with legacy := .unknown}.monetaryRoute death) ∧
    (neither.compulsoryRule death (.survivingSpouse .yes)).supported ∧
    (neither.compulsoryRule death (.other "Jakob Groth" .yes)).supported ∧
    (neither.compulsoryRule death (.other marriage.first .yes)).guard.established false ∧
    undecided (neither.compulsoryRule death (.other "Jakob Groth" .unknown)).guard := by decide

theorem renunciation_needs_its_own_receipt_legal_effect_and_both_possible_waiver_kinds :
    let waiver : WaiverAgreement :=
      ⟨marriage,"Verzicht M77",marriage.second,marriage.first,.compulsoryShare,.known (eventDate 2),.yes⟩
    let inheritanceWaiver := {waiver with kind := .statutoryInheritance}
    (renounced.compulsoryRoute death neither).established ∧
    (renounced.bound death renunciationSource).established ∧
    ({renounced with renunciation := .known (eventDate 3)}.compulsoryRoute death neither).established false ∧
    ({renounced with renunciation := .known (eventDate 28)}.compulsoryRoute death neither).established false ∧
    ({renounced with legallyActedToRenounceThisInheritance := .no}.compulsoryRoute death neither).established false ∧
    ({renounced with waiver := .established waiver .yes}.compulsoryRoute death neither).established false ∧
    ({renounced with waiver := .established inheritanceWaiver .yes}.compulsoryRoute death neither).established false ∧
    undecided ({renounced with waiver := .unknown}.compulsoryRoute death neither) := by decide

theorem educational_capacity_extent_and_competing_needs_are_separately_required :
    (training.owed death child).established ∧
    ({training with recipientNeedsMeansInThisExtent := .no}.owed death child).established false ∧
    ({training with descendantFromOutsideThisMarriage := .no}.owed death child).established false ∧
    ({training with trainingIsAppropriate := .no}.owed death child).established false ∧
    undecided ({training with costsWithinTheAdditionalQuarterStillAvailable := .unknown}.owed death child) ∧
    (training.owed death (review sole)).established false := by decide

theorem a_non_death_termination_has_its_own_completed_event :
    let agreed : OtherTermination := ⟨ending,.yes⟩
    let premature := {agreed with endOfRegime.ended := .known (eventDate 29)}
    (agreed.equalization regime).established ∧
    ({agreed with endedForReasonOtherThanDeath := .no}.equalization regime).established false ∧
    (premature.equalization regime).established false ∧
    undecided ({agreed with endedForReasonOtherThanDeath := .unknown}.equalization regime) := by decide

private def adoptionFamily : IntestateSuccession.Family := {
  sole with
    people := [living marriage.second,earlierDead "Jens Groth",earlierDead "Beate Groth",living "Neele Bartels"]
    parents := {
      pair := some (stem "Jens Groth" [stem "Neele Bartels"],stem "Beate Groth")
      legalParentRolesComplete := .yes}}
private def adoptionExclusion : IntestateSuccession.AdoptionExclusion :=
  ⟨"Neele Bartels",marriage.first,[],.yes,.yes⟩

theorem the_reused_adoption_check_bounds_actual_and_hypothetical_quotas :
    let ordinary := review adoptionFamily
    let withExclusion := {ordinary with caseData.adoptions := [adoptionExclusion]}
    let selection := IntestateSuccession.selectOrder (adoptionFamily.ordinalPools probate)
    (adoptionExclusion.rule probate).supported ∧
    withExclusion.caseData.adoptionFits selection = false ∧
    withExclusion.baseQuota death = none ∧
    withExclusion.finalQuota death = none ∧
    ({withExclusion with caseData.context.intestacyApplies := .no}.baseQuota death) = none ∧
    ({ordinary with caseData.context.intestacyApplies := .no}.baseQuota death) = some (mkRat 1 2) ∧
    ({child with caseData.adoptions := [adoptionExclusion]}.finalQuota death) = some (mkRat 1 2) := by decide

private def posthumous : IntestateSuccession.Person := ⟨"Mira Groth",{
  atFall := .notYetBorn
  conceivedAt := some (date 2033 12 1)
  conceivedEstablished := .yes
  laterLiveBirthAt := some (date 2034 7 30)
  laterLiveBirthEstablished := .yes}⟩

theorem conceived_descendant_later_born_alive_remains_eligible :
    let later := date 2050 8 1
    let earlier := {death with
      regime.marriage.asOf := date 2034 7 1
      estate.asOf := date 2034 7 1}
    let laterReview := {death with
      regime.marriage.asOf := later
      estate.asOf := later}
    let family := {childFamily with
      people := childFamily.people ++ [posthumous]
      descendants.roots := childFamily.descendants.roots ++ [stem posthumous.id]}
    let initialFamily := review family
    let plausible := {initialFamily with caseData.context.asOf := later}
    let beforeBirth := {initialFamily with caseData.context.asOf := earlier.estate.asOf}
    let a := {training with recipient := posthumous.id}
    (posthumous.capable plausible.caseData.context).established ∧
    (a.owed laterReview plausible).established ∧
    (a.owed earlier beforeBirth).established = false := by decide

theorem realized_gain_is_irrelevant_to_the_quota_for_any_accepted_case
    (f : LegalShareReview) (d : DeathContext) (e : Evidence) :
    ({f with actualGainsRealized := e}.finalQuota d) = f.finalQuota d := by
  cases f
  rfl

#print axioms conceived_descendant_later_born_alive_remains_eligible
#print axioms realized_gain_is_irrelevant_to_the_quota_for_any_accepted_case
#print axioms the_reused_adoption_check_bounds_actual_and_hypothetical_quotas
#print axioms retained_legacy_or_inheritance_bars_the_combined_renunciation_route
#print axioms a_predeceased_descendant_triggers_a_disputed_education_claim
#print axioms an_individual_share_and_a_property_regime_are_evaluated_independently
#print axioms the_same_estate_and_surviving_spouse_are_needed_and_divorce_can_exclude_inheritance
#print axioms proven_mixed_grandparent_branch_has_a_base_quota_and_an_open_final_quota
#print axioms the_small_route_checks_heir_legacy_and_compulsory_standing_separately
#print axioms renunciation_needs_its_own_receipt_legal_effect_and_both_possible_waiver_kinds
#print axioms educational_capacity_extent_and_competing_needs_are_separately_required
#print axioms a_non_death_termination_has_its_own_completed_event

end GermanLegalLean.Independent.AccruedGains
