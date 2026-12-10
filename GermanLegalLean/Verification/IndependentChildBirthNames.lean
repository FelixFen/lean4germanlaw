import GermanLegalLean.Statutes.BGB.ChildNameChanges

namespace GermanLegalLean.Verification.IndependentChildBirthNames

open GermanLegalLean.BGB

open ChildNameBasis ChildBirthNames ChildNameChanges
open AdoptionStatusAndName (RecordedFamilyName)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

private def family : Family := ⟨"Nele Mohn","Justus Mohn",some "Lea Basler"⟩
private def born (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
private def child : ChildContext := ⟨family,born "Geburt U22" 100,260,.yes,.yes,.yes⟩
private def paired (t : Tick) : CustodyReview := ⟨family,t,.yes,.yes⟩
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

private def registry (mark : Tick) : BirthRecording := ⟨family,260,.found (some (born "Geburtsurkunde nach §21 PStG" mark)),.unknown⟩
private def choice (t : Tick) (certified : Bool := true) : JointNameChoice :=
  ⟨file ("Elternwahl " ++ toString t) family.parents t t certified,paired t,.noName family t .yes,
    .wholeOrSubset (firstAt t) .whole,registry 108,.found 130⟩
private def fallback : OneMonthFallback :=
  ⟨.found 130,.found 131,paired 131,.noName family 131 .yes,
    ⟨firstAt 131,secondAt 131,131,["Basler","Klee","Mohn"],.yes⟩,.yes,some (choice 147)⟩
private def display (n : Datum RecordedFamilyName) : Option String :=
  match n with
  | .found value => some value.display
  | _ => none
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := ambiguous g && g.gaps.any (·.evidence == Evidence.disputed)

theorem the_ehename_only_supplies_the_birth_name_when_legally_current_and_matching :
    let one := nameAt family.firstParent 100 "Ehename in identischer Eheurkunde erster Elternteil" (mononym "Hain")
    let two := nameAt "Lea Basler" 100 "Ehename in identischer Eheurkunde zweiter Elternteil" (mononym "Hain")
    display (inheritedMarriedName child (.qualified one two .yes)) = some "Hain" ∧
    ambiguous (marriedNameAtBirth child (.qualified {one with atTime := 101} two .yes)) ∧
    disputed (marriedNameAtBirth child (.qualified one {two with name := mononym "Klee"} .yes)) ∧
    (marriedNameAtBirth child (.noName family 100 .yes)).established false := by decide

theorem a_timely_explicit_double_choice_matches_each_component_and_its_legal_form :
    let timely := choice 120
    let double := {timely with selection := .combined (secondAt 120) (firstAt 120) "Klee" "Mohn" true .yes}
    display (double.name child) = some "Klee Mohn" ∧
    display ({double with selection := .combined (secondAt 120) (firstAt 120) "Klee" "Mohn" false .no}.name child) = some "Mohn-Klee" ∧
    ({double with selection := .combined (secondAt 120) (firstAt 120) "Roth" "Mohn" true .yes}.applies child).established false ∧
    ambiguous ((choice 120 false).applies child) ∧
    ((choice 105 false).applies child).established ∧
    disputed ({fallback with potentialEarlierChoice := some timely}.byLaw child) := by decide

theorem the_same_confirmed_month_excludes_late_ordinary_choice :
    (fallback.byLaw child).established ∧ display (fallback.name child) = some "Basler-Mohn" ∧
    ((choice 147).applies child).established false ∧ display ((choice 147).name child) = none := by decide

private def refusal : ObjectionToFallback :=
  ⟨"Lea Basler",file "Ablehnung des gesetzlichen Namens" ["Lea Basler"] 158 159 false,
    ⟨"Basler-Mohn",["Basler","Mohn"]⟩,false,.yes⟩
private def assigned : ChoiceAssignment :=
  ⟨family,fallback,refusal,family.firstParent,born "Gerichtliche Übertragung B5" 177,.yes,.unknown,.found none⟩
private def stated : NameDeclaration := file "Ausgeübte zugewiesene Wahl" [family.firstParent] 220 221
private def infantAssent : ChildParticipation :=
  ⟨family,stated.act.name,stated.act.atTime,none,.found 0,.unknown,.unknown,.unknown,.unknown⟩
private def afterTransfer : AssignedChoice :=
  ⟨assigned,stated,.noName family 220 .yes,.wholeOrSubset (firstAt 220) .whole,registry 108,infantAssent,.unknown⟩

theorem judicial_assignment_without_a_deadline_neither_expires_nor_blocks_a_later_actual_choice :
    (assigned.effective child).established ∧
    (ExpiredAssignment.reappliesFallback ⟨assigned,.yes,none⟩ child).established false ∧
    display (afterTransfer.name child) = some "Mohn" ∧
    (ExpiredAssignment.reappliesFallback ⟨{assigned with lastDay := .found (some 205)},.yes,none⟩ child).established ∧
    ({afterTransfer with assignment.lastDay := .found (some 205)}.valid child).established false := by decide

private def younger : ChildContext := {child with family.child := "Jona Mohn",birth := born "Geburt U23" 222}
private def differentFamily : ChildContext := {younger with family.secondParent := some "Frida Weber"}

theorem a_really_exercised_determination_transfers_only_to_the_later_common_child :
    display (nameForLaterSibling child younger (.joint (choice 120))) = some "Mohn" ∧
    display (nameForLaterSibling child younger (.assigned afterTransfer)) = some "Mohn" ∧
    (laterSiblingGoverned child differentFamily (.joint (choice 120))).established false := by decide

private def marriageChange : Occurrence := born "Ehename nachträglich wirksam bestimmt" 210
private def consentBy (who : String) : NameDeclaration := file "Anschluss an den Ehenamen Hausen" [who] 220 221
private def childSaysYes : ChildParticipation :=
  ⟨family,marriageChange.name,210,some (consentBy family.child),.found 14,.yes,.yes,.yes,.found 14⟩
private def marriedChange : ParentalNameChange :=
  ⟨family,marriageChange,family.firstParent,nameAt family.child 209 "Bisheriger Geburtsname" (mononym "Mohn"),
    nameAt family.firstParent 210 "Gemeinsamer Ehename" (mononym "Hausen"),.yes,.subsequentlyCommonName .yes,childSaysYes⟩

theorem older_limited_child_acts_in_person_with_representative_assent :
    display (marriedChange.name child) = some "Hausen" ∧
    ({marriedChange with child.action := some (consentBy family.firstParent)}.applies child).established false ∧
    ({marriedChange with child.assentByLegalRepresentative := .no}.applies child).established false ∧
    ambiguous ({marriedChange with child.action := none}.applies child) := by decide

theorem the_later_actual_age_of_fourteen_controls_the_kind_of_child_declaration :
    let recorded := {childSaysYes with completedYearsDetermined := .found 13,action := some (consentBy family.firstParent)}
    ({marriedChange with child := recorded}.applies child).established false ∧
    ({marriedChange with child.completedYearsDetermined := .found 13}.applies child).established ∧
    ambiguous ({marriedChange with child.completedYearsAtChildAct := .unknown}.applies child) := by decide

theorem contradictory_month_endpoints_do_not_select_two_birth_names :
    let otherTime := {choice 147 with lastTimelyDayForInitialChoice := .found 155}
    disputed ({fallback with potentialEarlierChoice := some otherTime}.byLaw child) ∧
    display (({fallback with potentialEarlierChoice := some otherTime}).name child) = none ∧
    display (otherTime.name child) = some "Mohn" := by decide

theorem a_certified_age_cannot_decrease_between_the_parental_and_child_acts :
    let inReverse := {childSaysYes with completedYearsAtChildAct := .found 13,action := some (consentBy family.firstParent)}
    disputed ({marriedChange with child := inReverse}.applies child) := by decide

theorem a_negative_common_name_certificate_from_another_date_is_not_the_required_record :
    ambiguous ({choice 120 with parents := .noName family 115 .yes}.applies child) ∧
    ambiguous (marriedNameAtBirth child (.noName family 110 .yes)) := by decide

private def alone (t : Tick) : CustodyReview := ⟨family,t,.yes,.no⟩
private def firstMultiple (t : Tick) :=
  nameAt family.firstParent t "Mehrteiliger Familienname des sorgeberechtigten Elternteils" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩
private def fromSoleBirth : SoleBirthName := ⟨family.firstParent,alone 100,firstMultiple 100,.noName family 100 .yes⟩
private def infantFor (d : NameDeclaration) (years : Nat) : ChildParticipation :=
  ⟨family,d.act.name,d.act.atTime,none,.found years,.unknown,.unknown,.unknown,.unknown⟩
private def earlierMakers : NameDeclaration := file "Erklärung der Verkürzung nach § 1617a" [family.firstParent] 105 106 false
private def shorten : SoleShortening :=
  ⟨family.firstParent,firstMultiple 100,nameAt family.child 105 "Vorheriger voller Geburtsname" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩,
    alone 105,earlierMakers,.subset (mononym "Hausen") .yes,registry 108,infantFor earlierMakers 0⟩
private def granting : NameDeclaration := file "Erteilung des Namens der anderen Elternperson" [family.firstParent] 145 146
private def otherNamed : SoleGrant :=
  ⟨.fromBirth fromSoleBirth,"Lea Basler",nameAt family.child 145 "Bisheriger voller Geburtsname" ⟨"Mohn-Hausen",["Mohn","Hausen"]⟩,
    alone 145,granting,.wholeOrSubset (secondAt 145) .whole,infantFor granting 4,
    .consent (file "Einwilligung zu exakt dieser Namenserteilung" ["Lea Basler"] 141 142) .yes⟩

theorem sole_custody_uses_birth_time_then_optional_shortening_or_properly_consented_grant :
    display (fromSoleBirth.name child) = some "Mohn-Hausen" ∧
    display (shorten.name fromSoleBirth child) = some "Hausen" ∧
    display (otherNamed.name child) = some "Klee-Basler" ∧
    display ({otherNamed with otherConsent := .deceased "Lea Basler" (born "Beleg Sterbeeintrag" 130) .unknown}.name child) = some "Klee-Basler" ∧
    ({otherNamed with otherConsent := .deceased "Lea Basler" (born "Beleg späterer Sterbeeintrag" 150) .unknown}.valid child).established false ∧
    ({otherNamed with otherConsent := .affirmativelyMissing .yes}.valid child).established false ∧
    ambiguous ({otherNamed with child.completedYearsDetermined := .found 5}.valid child) ∧
    ambiguous ({shorten with registration := registry 104}.assigns child (firstMultiple 100).name reductionSource) := by decide

private def newCustodyChoice : JointNameChoice := choice 205
private def afterCustody : LaterJointCustody := ⟨
  nameAt family.child 190 "Nachgeburtlich schon geführter Name" (mononym "Basler"),
  .yes,born "Neue gemeinsame elterliche Sorge" 198,.unknown,.yes,newCustodyChoice,infantFor newCustodyChoice.declaration 4⟩

theorem new_joint_custody_only_enables_fresh_choice_and_does_not_import_the_birth_month_deadline :
    (newCustodyChoice.applies child).established false ∧
    display (afterCustody.name child) = some "Mohn" ∧
    ({afterCustody with newlyJointInLaw := .no}.valid child).established false ∧
    ({afterCustody with jointlyEstablished := born "Anderer, späterer Einigungsakt" 210}.valid child).established false ∧
    ambiguous ({afterCustody with child.completedYearsDetermined := .found 5}.valid child) := by decide

private def man : String := "Justus Mohn"
private def disproved : PaternityCorrection :=
  ⟨"Lea Basler",.yes,secondAt 100,man,nameAt family.child 150 "Geführter Name des Scheinvaters" (mononym "Mohn"),.yes,
    born "Rechtskraft genau bezogener Nichtvaterentscheidung" 186,.yes,file "Antrag zu genau dieser Korrektur" [man] 190 191,
    .unknown,.found 4,.byMan⟩

theorem final_nonpaternity_and_a_valid_application_restore_the_mothers_surname_from_birth :
    let childRequest := {disproved with
      applicant := .byChild none .yes .yes .yes
      ageAtRequest := .found 14
      request := file "Persönlicher Korrekturantrag des Kindes" [family.child] 190 192}
    display (disproved.name child) = some "Klee-Basler" ∧
    ({disproved with ageAtRequest := .found 5}.valid child).established false ∧
    ({disproved with decisionExcludesPaternityOfThisManForThisChild := .no}.valid child).established false ∧
    ({disproved with finalDecision := born "Erst später rechtskräftig" 194}.valid child).established false ∧
    ambiguous ({disproved with maternalNameAtBirth := secondAt 180}.valid child) ∧
    display (childRequest.name child) = some "Klee-Basler" := by decide

private def spouseEffect : ChildsMarriedName :=
  ⟨"Isabel Bertsch",⟨⟨⟨"Ehe E69 des nunmehrigen Kindes",family.child,"Isabel Bertsch"⟩,205,260,.yes,.yes⟩,226,.yes⟩,
    nameAt family.child 218 "Alter Geburtsname im Ehenamen" (mononym "Mohn"),
    nameAt "Isabel Bertsch" 218 "Alter Ehename des Ehegatten" (mononym "Mohn"),
    .yes,born "Namenswirkung aus der vorangehenden Spur" 219,
    nameAt family.child 219 "Der neue Geburtsname ist wirksam" (mononym "Hausen"),
    .consent (file "Ehegattenanschluss" ["Isabel Bertsch"] 226 227) .yes⟩

theorem the_other_parental_change_and_childs_married_name_each_have_their_own_legal_link :
    display ({marriedChange with kind := .otherChangeOfParentName .yes .yes}.name child) = some "Hausen" ∧
    ({marriedChange with kind := .otherChangeOfParentName .yes .no}.applies child).established false ∧
    (spouseEffect.extends child).established ∧
    ({spouseEffect with spouseAssented := .affirmativelyMissing .yes}.extends child).established false ∧
    ambiguous ({spouseEffect with spouseAssented := .consent (file "Fremder Anschluss" ["Isabel Bertsch"] 226 227 false) .yes}.extends child) := by decide

#print axioms the_ehename_only_supplies_the_birth_name_when_legally_current_and_matching
#print axioms contradictory_month_endpoints_do_not_select_two_birth_names
#print axioms a_certified_age_cannot_decrease_between_the_parental_and_child_acts
#print axioms a_negative_common_name_certificate_from_another_date_is_not_the_required_record
#print axioms sole_custody_uses_birth_time_then_optional_shortening_or_properly_consented_grant
#print axioms new_joint_custody_only_enables_fresh_choice_and_does_not_import_the_birth_month_deadline
#print axioms final_nonpaternity_and_a_valid_application_restore_the_mothers_surname_from_birth
#print axioms the_other_parental_change_and_childs_married_name_each_have_their_own_legal_link
#print axioms a_timely_explicit_double_choice_matches_each_component_and_its_legal_form
#print axioms the_same_confirmed_month_excludes_late_ordinary_choice
#print axioms judicial_assignment_without_a_deadline_neither_expires_nor_blocks_a_later_actual_choice
#print axioms a_really_exercised_determination_transfers_only_to_the_later_common_child
#print axioms older_limited_child_acts_in_person_with_representative_assent
#print axioms the_later_actual_age_of_fourteen_controls_the_kind_of_child_declaration

end GermanLegalLean.Verification.IndependentChildBirthNames
