import GermanLegalLean.Statutes.BGB.AdultBirthNames

namespace GermanLegalLean.Verification.IndependentAdultBirthNames

open GermanLegalLean.BGB

open ChildNameBasis ChildBirthNames ChildNameChanges ChildNameTraditions AdultBirthNames
open AdoptionStatusAndName (RecordedFamilyName)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def family : Family := ⟨"Nele Mohn","Justus Mohn",some "Lea Basler"⟩
private def born (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
private def child : ChildContext := ⟨family,born "Geburt U22" 100,260,.yes,.yes,.yes⟩
private def mononym (s : String) : RecordedFamilyName := ⟨s,[s]⟩
private def nameAt (who : String) (when : Tick) (file : String) (name : RecordedFamilyName) : NameAt :=
  ⟨who,when,file,name,.yes⟩
private def firstAt (t : Tick) :=
  nameAt family.firstParent t "Aktenkundiger Familienname Mohn" (mononym "Mohn")
private def secondAt (t : Tick) :=
  nameAt "Lea Basler" t "Aktenkundig mehrteilig" ⟨"Klee-Basler",["Klee","Basler"]⟩

private def certifiedPaper : Form.DeclarationFacts :=
  {actualDocument := .yes,handwrittenNameSignature := .yes,certifiedPaperSignature := .yes}
private def file (id : String) (makers : List String) (timestamp received : Tick) (certificate : Bool := true) : NameDeclaration := {
  family := family
  act := born id timestamp
  makers := makers
  office := "Standesamt Wiesendamm"
  received := born (id ++ " zugegangen") received
  officeCompetentAndReceiptEffective := .yes
  publiclyAuthenticated := if certificate then some {
    declarations := if makers.length == 2 then .bilateral certifiedPaper certifiedPaper else .single certifiedPaper
    authenticationChoice := .paperOnly
  } else none
  certificateIsForThisActAndAllMakers := if certificate then .yes else .unknown
}

private def display (n : Datum RecordedFamilyName) : Option String :=
  match n with
  | .found value => some value.display
  | _ => none
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false
private def disputedGuard (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)

private def adult : AdultNameContext := ⟨family.child,260,244,.found 28,.yes⟩
private def declarationAdult : NameDeclaration := file "Einmalige Neubestimmung N53" [family.child] 244 245
private def fromChildhood : SingleUse := ⟨born "Historischer Geburtsnamenerwerb des Kindes" 103,.yes,.yes,.no⟩
private def adultDouble := nameAt family.child 244 "Geführter Geburtsname aus Minderjährigkeit" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩
private def shortened : Redetermination := ⟨declarationAdult,adultDouble,fromChildhood,.shorten (.subset (mononym "Mohn") .yes)⟩
private def birthHistorical : HistoricalNames := ⟨child,child.birth,.yes⟩
private def historicalParentAlternative : ParentNameSource :=
  ⟨child,family.firstParent,"Lea Basler",child.birth,.yes,.yes,firstAt 100,secondAt 100,
    .consent (file "Zustimmung zur konkreten Auswahl des anderen Elternnamens" ["Lea Basler"] 238 239) .yes,none⟩
private def attach : Redetermination :=
  ⟨declarationAdult,nameAt family.child 244 "Geführter Geburtsname Mohn" (mononym "Mohn"),fromChildhood,
    .combineWithOtherParent historicalParentAlternative "Mohn" "Basler" false .no⟩

theorem adult_choices_are_once_only_and_keep_the_correct_historical_parent_name :
    display (shortened.name adult) = some "Mohn" ∧
    display (attach.name adult) = some "Basler-Mohn" ∧
    display ({attach with choice := .useOtherParent historicalParentAlternative (.subset (mononym "Klee") .yes)}.name adult) = some "Klee" ∧
    ({shortened with history.previousExerciseOfThisRight := .yes}.qualification adult).established false ∧
    ({shortened with history.acquiredAsMinor := .no}.qualification adult).established false ∧
    ({shortened with choice := .shorten .whole}.qualification adult).established false ∧
    ({attach with choice := .useOtherParent {historicalParentAlternative with approval := .affirmativelyMissing .yes} .whole}.qualification adult).established false ∧
    ambiguous ({attach with choice := .useOtherParent {historicalParentAlternative with alternativeName := secondAt 244} .whole}.qualification adult) := by decide

private def historicalOther : PriorNaming := ⟨family.child,fromChildhood.acquisition,.found .other⟩
private def naturalNew : NewTraditionalName :=
  ⟨declarationAdult,adultDouble,fromChildhood,historicalOther,birthHistorical,.frisian ⟨family.firstParent,"Justus",100,.yes,"Justusen",.yes⟩ none,.yes⟩
private def earlierTraditional : PriorNaming :=
  {historicalOther with legalRoute := .found (.traditional .frisian)}
private def earlierTraditionalSelection : ExistingTraditionalName :=
  ⟨shortened,.frisian,.yes,earlierTraditional,.yes⟩

theorem minority_eligibility_distinguishes_the_traditional_name_already_acquired_from_a_new_traditional_selection :
    display (naturalNew.name adult) = some "Justusen" ∧
    ambiguous ({naturalNew with currentBirthName.atTime := 243}.qualification adult) ∧
    ({naturalNew with earlierName := earlierTraditional}.qualification adult).established false ∧
    ({naturalNew with membership := .no}.qualification adult).established false ∧
    ({naturalNew with history.previousExerciseOfThisRight := .yes}.qualification adult).established false ∧
    display (earlierTraditionalSelection.name adult) = some "Mohn" ∧
    ({earlierTraditionalSelection with earlierName := historicalOther}.qualification adult).established false ∧
    ({naturalNew with choice := .frisian ⟨family.firstParent,"Justus",244,.yes,"Justusen",.yes⟩ none}.qualification adult).established false := by decide

private def marriedDouble := nameAt family.child 244 "Gemeinsamer Ehename aus zwei Bestandteilen" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩
private def spouse : String := "Leonor Schubert"
private def realMarriage : MarriedNames.CurrentMarriage :=
  ⟨⟨⟨"Gemeinsame Ehe T56",family.child,spouse⟩,205,260,.yes,.yes⟩,244,.yes⟩
private def jointAdult : NameDeclaration := file "Gemeinsame Bindestricherklärung N4" [family.child,spouse] 244 245
private def removeJoint : AdultHyphenChoice := ⟨jointAdult,marriedDouble,.commonMarriedName realMarriage .yes,.no,.remove⟩

theorem hyphen_changes_retain_components_and_require_a_joint_act_in_the_common_married_name :
    display (removeJoint.name adult) = some "Mohn Hausen" ∧
    ({removeJoint with statement := declarationAdult}.qualification adult).established false ∧
    ({removeJoint with fallsUnderTraditionalException := .yes}.qualification adult).established false ∧
    ambiguous ({removeJoint with fallsUnderTraditionalException := .unknown}.qualification adult) ∧
    ({removeJoint with change := .add}.qualification adult).established false ∧
    display ({removeJoint with change := .add,existing.name.display := "Mohn Hausen"}.name adult) = some "Mohn-Hausen" := by decide

private def olderNameChange : ChildsMarriedName :=
  ⟨spouse,{realMarriage with atTime := 223},
    nameAt family.child 219 "Alter Geburtsname der vormaligen Änderung" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩,
    nameAt spouse 219 "Gleicher bisheriger gemeinsamer Ehename" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩,
    .yes,born "Weit frühere Namensänderung X3" 220,
    nameAt family.child 220 "Früherer Geburtsname aus anderem Akt" (mononym "Mohn"),
    .consent (file "Früherer Ehegattenanschluss B1" [spouse] 223 224) .yes⟩

private def registeredEffect : AdultNameEffect :=
  ⟨declarationAdult.act.name,born "Wirkung genau der Neuerklärung N53" 246,.yes⟩
private def newSpousalEffect : ChildsMarriedName := {olderNameChange with
  marriage.atTime := 250
  formerBirthName.atTime := 243
  formerSpousesName.atTime := 243
  nameChange := registeredEffect.change
  resultingBirthName.atTime := 246
  spouseAssented := .consent (file "Spätere Mitschrift genau zur wirklichen Namensänderung N53" [spouse] 250 251) .yes
}

theorem spousal_effect_must_follow_its_actual_adult_choice_with_the_same_event_and_the_same_name :
    display (shortened.name adult) = some "Mohn" ∧
    olderNameChange.nameChange.atTime < shortened.statement.act.atTime ∧
    (appliesToAdultMarriedName olderNameChange child adult (.ordinary shortened) registeredEffect).established false ∧
    (appliesToAdultMarriedName newSpousalEffect child adult (.ordinary shortened) registeredEffect).established ∧
    (appliesToAdultMarriedName newSpousalEffect child adult (.ordinary shortened)
      {registeredEffect with forDeclaration := "Ereignis desselben Namens aus anderer Erklärung"}).established false := by decide

private def nonmarital : NonmaritalNameChange :=
  ⟨"Lea Basler",nameAt "Lea Basler" 100 "Stand am Tag der Geburt" (mononym "Meier"),
    born "Namensänderung nach NamÄndG" 173,.yes,.yes⟩
private def alternativeChanged : ParentNameSource := {historicalParentAlternative with
  alternativeName := nameAt "Lea Basler" 173 "Neu rechtlich geführter Familienname" (mononym "Kaiser")
  changedSinceReference := some nonmarital
}
private def choosesChangedParent : Redetermination := {attach with choice := .useOtherParent alternativeChanged .whole}
private def relyingOnMarriage : ParentNameSource :=
  {alternativeChanged with changedSinceReference := some {nonmarital with legallyOperativeIndependentOfMarriage := .no}}

theorem historically_eligible_other_parent_can_supply_its_verified_later_nonmarital_name_at_choice :
    display (choosesChangedParent.name adult) = some "Kaiser" ∧
    ({choosesChangedParent with choice := .useOtherParent relyingOnMarriage .whole}.qualification adult).established false ∧
    ambiguous (choosesChangedParent.qualification {adult with ageAssessedAt := 259}) ∧
    (choosesChangedParent.qualification {adult with legallyCompletedYears := .found 17}).established false := by decide

private def earlierDerivation : Patronymic := ⟨family.firstParent,"Justus",100,.yes,"Justusen",.yes⟩
private def otherDerivation : Patronymic :=
  ⟨"Lea Basler","Lea",100,.yes,"Leasen",.yes⟩
private def replaceDerivation : TraditionalReplacement :=
  ⟨declarationAdult,fromChildhood,earlierTraditional,.frisian,.yes,
    nameAt family.child 244 "Historischer tatsächlich geführter Name" (mononym "Justusen"),
    birthHistorical,family.firstParent,"Lea Basler",historicalParentAlternative.approval,
    .replacePatronymic earlierDerivation otherDerivation⟩
private def oldTwo := nameAt family.child 244 "Alte Kombination der väterlichen Linie" ⟨"Justusen Mohn",["Justusen","Mohn"]⟩
private def newFromOther :=
  NewTraditionalChoice.frisian otherDerivation (some (secondAt 100,"Basler",true))
private def stillFromSame :=
  NewTraditionalChoice.frisian earlierDerivation (some (firstAt 100,"Mohn",true))
private def replaceBoth :=
  {replaceDerivation with currentBirthName := oldTwo,replacement := .replaceTwoComponents newFromOther .yes .yes}

theorem a_traditional_name_can_change_which_parents_given_name_or_line_provides_its_components :
    display (replaceDerivation.name adult) = some "Leasen" ∧
    ({replaceDerivation with replacement := .replacePatronymic earlierDerivation earlierDerivation}.qualification adult).established false ∧
    display (replaceBoth.name adult) = some "Leasen Basler" ∧
    ({replaceBoth with replacement := .replaceTwoComponents newFromOther .yes .no}.qualification adult).established false := by decide

theorem a_claimed_switch_cannot_use_two_components_from_the_same_original_parent :
    ({replaceBoth with replacement := .replaceTwoComponents stillFromSame .yes .yes}.qualification adult).established false := by decide

private def inconsistentBirthId : ParentNameSource := {historicalParentAlternative with
  legalReference := born child.birth.name 122
  usedName := firstAt 122
  alternativeName := secondAt 122
}

private def actualDifferentAdoption : ParentNameSource := {inconsistentBirthId with
  legalReference := born "Tatsächlich andere Annahmeurkunde G83" 122}

theorem a_disputed_birth_timestamp_does_not_serve_as_an_established_historical_reference :
    let contradictory := {attach with choice := .useOtherParent inconsistentBirthId (.subset (mononym "Klee") .yes)}
    let genuinelyLater := {attach with choice := .useOtherParent actualDifferentAdoption (.subset (mononym "Klee") .yes)}
    disputedGuard (contradictory.qualification adult) ∧
    display (contradictory.name adult) = none ∧
    display (genuinelyLater.name adult) = some "Klee" := by decide

private def foreignEheHistory := {newSpousalEffect with
  formerBirthName := nameAt family.child 244 "Abweichender Ausgangsname laut Anschlussakte" (mononym "Clausen")
  formerSpousesName := nameAt spouse 244 "Gleichlautender Ausgangsname des Ehegatten" (mononym "Clausen")}

private def foreignEarlierEheHistory := {foreignEheHistory with
  formerBirthName.atTime := 243
  formerSpousesName.atTime := 243}

theorem the_record_of_married_name_effect_must_use_the_actual_old_name_of_the_adult_choice :
    (foreignEheHistory.extends child).established ∧ (foreignEarlierEheHistory.extends child).established ∧
    disputedGuard (appliesToAdultMarriedName foreignEheHistory child adult (.ordinary shortened) registeredEffect) ∧
    (appliesToAdultMarriedName foreignEarlierEheHistory child adult (.ordinary shortened) registeredEffect).established false ∧
    (appliesToAdultMarriedName newSpousalEffect child adult (.ordinary shortened) registeredEffect).established := by decide

#print axioms adult_choices_are_once_only_and_keep_the_correct_historical_parent_name
#print axioms minority_eligibility_distinguishes_the_traditional_name_already_acquired_from_a_new_traditional_selection
#print axioms hyphen_changes_retain_components_and_require_a_joint_act_in_the_common_married_name
#print axioms spousal_effect_must_follow_its_actual_adult_choice_with_the_same_event_and_the_same_name
#print axioms historically_eligible_other_parent_can_supply_its_verified_later_nonmarital_name_at_choice
#print axioms a_traditional_name_can_change_which_parents_given_name_or_line_provides_its_components
#print axioms a_claimed_switch_cannot_use_two_components_from_the_same_original_parent

#print axioms a_disputed_birth_timestamp_does_not_serve_as_an_established_historical_reference
#print axioms the_record_of_married_name_effect_must_use_the_actual_old_name_of_the_adult_choice

end GermanLegalLean.Verification.IndependentAdultBirthNames
