import GermanLegalLean.Statutes.BGB.OtherCuratorshipOffice

namespace GermanLegalLean.Verification.IndependentOtherCuratorshipOffice

open GermanLegalLean.BGB

open OtherCuratorshipGrounds (SubjectReview Need AbsentPerson)
open OtherCuratorshipOffice
open PerformanceBreach (Occurrence)

def event (name : String) (atTime : Tick) : Occurrence := ⟨name, atTime, .yes⟩

def unanswered (g : Guard) : Bool := !g.established && !g.established false

def contested (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

def caseFile : OtherCuratorshipOffice.Subject := ⟨⟨"M61 Abwesenheit nach Überschwemmung", "Grundpfandakte 18"⟩,
  .propertyAffair "Mara Veit" "Löschung der bestimmten Grundschuld L4", 890, .yes⟩

def orderAt : OtherCuratorshipOffice.Subject := {caseFile with assessedAt := 200}

def orderKey : OfficeKey :=
  ⟨caseFile.key, caseFile.scope, "Abw.-Pflegschaft M61 vom 10.4.", "Colette Frei", "AG Trier"⟩

def decision : OtherCuratorshipOffice.Decision :=
  ⟨orderKey, .absence "Mara Veit", event "Gericht ordnet M61 an" 200, event "Wirksame Bekanntgabe M61" 215,
    .yes, .yes, some "Besorgung der Löschung für abwesende Erwachsene"⟩

def venue : Venue := ⟨⟨orderAt.key, orderAt.scope, orderAt.assessedAt⟩, "AG Trier", .supervisory, .yes⟩

def adultAbroad : AbsentPerson := {
  need := ⟨venue.subject, .yes⟩
  person := "Mara Veit"
  completedYears := .found 53
  actualAgeForThisPersonAtThisTime := .yes
  currentlyAbsent := .yes
  whereabouts := .confirmedUnknown "Einwohnermelderegister, Rücklauf bei bekannter Hochwasserunterkunft" .yes
}

def willingness : Readiness := ⟨orderKey,event "Frei nimmt die bezeichnete Aufgabe an" 150,.yes,.unknown⟩

def selection : Selection := ⟨orderKey,event "Beschlussnummerierung für Wahl Frei" 175,.yes⟩

def review : AppointmentReview :=
  ⟨caseFile,.ordinary (.absent adultAbroad .unknownWhereabouts),venue,decision,some selection,some willingness⟩

theorem distinct_court_roles_selection_and_prior_personal_readiness :
    review.satisfies.established = true ∧
    ({review with venue.role := .probate}.satisfies).established false = true ∧
    unanswered ({review with readiness := some {willingness with key.curator := "Lukas Held"}}.satisfies) = true ∧
    ({review with readiness := some {willingness with expressed.atTime := 209}}.satisfies).established false = true ∧
    unanswered ({review with readiness := some {willingness with expressed.atTime := 200}}.satisfies) = true := by
  decide +kernel

def recovery : AtTrigger := ⟨orderKey,event "Eigene Besorgung wieder möglich nach Wiederaufbau" 290,.yes,.unknown⟩
def death : AtTrigger := ⟨orderKey,event "Nachgewiesener Unfalltod" 320,.yes,.unknown⟩
def recoveryGround : LiftingGround := .regainedManagement "Mara Veit" .yes
def deathGround : LiftingGround := .actualDeath "Mara Veit" .yes

theorem loss_of_absence_and_actual_death_each_impose_a_duty_without_a_performed_lifting :
    (recoveryGround.requiresLifting recovery decision caseFile).established = true ∧
    ((LiftingGround.regainedManagement "Mara Veit" .no).requiresLifting recovery decision caseFile).established false = true ∧
    (deathGround.requiresLifting death decision caseFile).established = true ∧
    (EndReview.effects ⟨caseFile,decision,some (deathGround,death),none,none,none⟩).map
      (fun (s,_,_,t) => (s,t)) = [(deathSource,320)] ∧
    ((LiftingGround.actualDeath "Olga Veit" .yes).requiresLifting death decision caseFile).established false = true := by
  decide +kernel

def finality : AtTrigger := ⟨orderKey,event "Formelle Rechtskraft VerschG 31" 456,.yes,.unknown⟩

def finding : DeathDecision :=
  ⟨finality,"Mara Veit","AG Koblenz","VG 31","Todeszeitbeschluss VG31/1",.judicialFindingOfTimeOfDeath,320,
    event "Todeszeitbeschluss erlassen" 400,.yes,.yes,.unknown⟩

theorem both_formal_death_modes_end_this_office_at_finality_only :
    (finding.endsOffice decision caseFile).established = true ∧
    ({finding with kind := .declarationOfDeath}.endsOffice decision caseFile).established = true ∧
    ({finding with thisExactDecisionIsFormallyFinalAtTheTrigger := .no}.endsOffice decision caseFile).established false = true ∧
    contested ({finding with issued.name := finality.trigger.name}.endsOffice decision caseFile) = true ∧
    (EndReview.effects ⟨caseFile,decision,none,none,some finding,none⟩).map
      (fun (s,_,_,t) => (s,t)) = [(finalitySource,456)] := by
  decide +kernel

def completion : Completion :=
  ⟨⟨orderKey,event "Im Grundbuch nachweislich gelöschte Grundschuld L4" 510,.yes,.unknown⟩,
    .singleAffair "Löschung der bestimmten Grundschuld L4" .yes,"Löschung der bestimmten Grundschuld L4",.yes⟩

theorem the_assigned_affair_itself_has_to_be_fully_completed :
    (completion.endsOffice decision caseFile).established = true ∧
    ({completion with extent := .broader .yes}.endsOffice decision caseFile).established false = true ∧
    ({completion with completedMatter := "Löschung einer anderen Grundschuld C11"}.endsOffice decision caseFile).established false = true ∧
    ({completion with legallyCompletelySettledThisMatter := .no}.endsOffice decision caseFile).established false = true := by
  decide +kernel

theorem a_negated_broad_scope_does_not_prove_an_unrelated_or_uncompleted_matter :
    ({ completion with
        extent := .broader .no
        completedMatter := "Nur Entwurf des Löschungsformulars"
        legallyCompletelySettledThisMatter := .no }.endsOffice decision caseFile |>.established) = false := by
  decide +kernel

theorem the_same_office_does_not_end_twice_at_distinct_times :
    ((EndReview.effects ⟨caseFile,decision,none,none,some finding,some completion⟩).filter
      (fun (_,_,hard,_) => hard.established)).map (fun (s,_,_,t) => (s,t)) =
      [(finalitySource,456)] := by
  decide +kernel

#print axioms distinct_court_roles_selection_and_prior_personal_readiness
#print axioms loss_of_absence_and_actual_death_each_impose_a_duty_without_a_performed_lifting
#print axioms both_formal_death_modes_end_this_office_at_finality_only
#print axioms the_assigned_affair_itself_has_to_be_fully_completed
#print axioms a_negated_broad_scope_does_not_prove_an_unrelated_or_uncompleted_matter
#print axioms the_same_office_does_not_end_twice_at_distinct_times

end GermanLegalLean.Verification.IndependentOtherCuratorshipOffice
