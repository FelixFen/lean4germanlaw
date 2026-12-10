import GermanLegalLean.Statutes.BGB.FrisianGenderedNames

namespace GermanLegalLean.Verification.IndependentTraditionalChildNames

open GermanLegalLean.BGB

open ChildNameBasis ChildBirthNames ChildNameChanges ChildNameTraditions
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
private def display (n : Datum RecordedFamilyName) : Option String :=
  match n with
  | .found value => some value.display
  | _ => none
private def ambiguous (g : Guard) : Bool := !g.established && !g.established false

private def childInput (d : NameDeclaration) (age : Nat) : ChildParticipation :=
  ⟨family,d.act.name,d.act.atTime,none,.found age,.unknown,.unknown,.unknown,.unknown⟩
private def infantChoice := file "Traditionelle Bestimmung A61" family.parents 120 121
private def bothPower : TraditionAuthority :=
  ⟨.jointWithoutCommonName (.noName family 120 .yes) (registry 108) (.found 130),infantChoice,
    paired 120,none,childInput infantChoice 0,none,.unknown,.yes⟩
private def derived : Patronymic := ⟨family.firstParent,"Justus",120,.yes,"Justusen",.yes⟩
private def frisian : FrisianBirthName := ⟨bothPower,derived,.withParentSurname (secondAt 120) "Basler" true⟩
private def danishKin : RelativeName :=
  ⟨"Hilda Menke",nameAt "Hilda Menke" 120 "Zugeordnetes Namensregister der Angehörigen" ⟨"Olsen-Bentzen",["Olsen","Bentzen"]⟩,
    .found 120,.yes,.consent (file "Urkunde der nahen Angehörigen" ["Hilda Menke"] 115 116) .yes⟩
private def danish : DanishBirthName := ⟨bothPower,danishKin,.parentalCombination (firstAt 120) "Bentzen" "Mohn"⟩

theorem frisian_derivation_is_from_legal_parents_given_name_and_forms_the_requested_hyphenless_name :
    display (frisian.name child) = some "Justusen Basler" ∧
    display ({frisian with chosen := .derivedOnly}.name child) = some "Justusen" ∧
    ({frisian with derived.contributingParent := "Uwe Mohn ohne rechtliche Vaterschaft"}.valid child).established false ∧
    ambiguous ({frisian with derived.traditionalDerivation := .unknown}.valid child) ∧
    ({frisian with basis.groupMembership := .no}.valid child).established false := by decide

theorem danish_naming_uses_the_relatives_component_first_with_matched_consent_or_preexisting_death :
    display (danish.name child) = some "Bentzen Mohn" ∧
    ({danish with selection := .parentalCombination (firstAt 120) "Mohn" "Bentzen"}.qualifies child).established false ∧
    ({danish with relative.permission := .affirmativelyMissing .yes}.qualifies child).established false ∧
    display ({danish with relative.permission := .deceased "Hilda Menke" (born "Frühere Sterbeurkunde" 116) .unknown}.name child) = some "Bentzen Mohn" ∧
    ({danish with relative.permission := .deceased "Fremde Hilda" (born "Frühere Sterbeurkunde" 116) .unknown}.qualifies child).established false := by decide

private def oldMarriedName : ParentsCommonName :=
  .qualified (nameAt family.firstParent 100 "Ehename aus Ehe E66" (mononym "Mohn"))
    (nameAt "Lea Basler" 100 "Derselbe Ehename E66" (mononym "Mohn")) .yes
private def changeInfantChoice := file "Wahl für Kind mit Ehenamensgeburtsname G2" family.parents 180 181
private def marriedPower : TraditionAuthority :=
  ⟨.marriedName oldMarriedName (nameAt family.child 180 "Unveränderter Ehenamensgeburtsname" (mononym "Mohn")),
    changeInfantChoice,paired 180,none,childInput changeInfantChoice 4,none,.unknown,.yes⟩
private def olderDispute : FrisianBirthName :=
  ⟨marriedPower,{derived with registeredAt := 180},.derivedOnly⟩

theorem one_age_controls_both_minor_eligibility_and_the_childs_own_assent :
    (olderDispute.valid child).established ∧
    ambiguous ({olderDispute with basis.child.completedYearsDetermined := .found 17}.valid child) ∧
    ({olderDispute with basis.child.completedYearsDetermined := .found 18}.valid child).established false := by decide

private def inheritedHistoricalFrisian : ParentsCommonName :=
  .qualified (nameAt family.firstParent 100 "Historisch friesisch gebildeter Ehename" (mononym "Carstensen"))
    (nameAt "Lea Basler" 100 "Amtlicher gemeinsamer Name" (mononym "Carstensen")) .yes
private def endingStatement := file "Wirksames Verlangen zur Anpassung der Namensendung" [family.child] 230 232
private def endingEffect : ChildSpecialSurnameBasis.EffectPoint :=
  ⟨family,endingStatement.act.name,born "Belegter Auswirkungszeitpunkt der Anpassung" 234,.yes⟩
private def endingProcedure : ChildGenderedSurnames.Procedure :=
  ⟨endingStatement,endingEffect,childInput endingStatement 22,.self,registry 108⟩
private def endingProposal : ChildGenderedSurnames.Proposal :=
  ⟨⟨nameAt family.child 230 "Fortgeführter Geburtsname aus der Ehenamefolge" (mononym "Carstensen"),.yes⟩,mononym "Carstens",.yes⟩
private def inheritedChange : FrisianGenderedNames.Adaptation :=
  ⟨.inheritedMarriedName inheritedHistoricalFrisian,endingProcedure,endingProposal,.yes,.yes,.yes,
    .noneThroughDeclaration family.child endingStatement.act.name .yes⟩

theorem an_inherited_frisian_patronymic_surname_can_change_endings_under_the_corresponding_procedure :
    display (inheritedChange.name child) = some "Carstens" ∧
    ({inheritedChange with carriedNameHasFrisianBasis := .no}.applies child).established false ∧
    ({inheritedChange with individualGenderSpecificForm := .no}.applies child).established false ∧
    ambiguous ({inheritedChange with procedure.effect.declared := "Andere Änderung"}.applies child) := by decide

#print axioms frisian_derivation_is_from_legal_parents_given_name_and_forms_the_requested_hyphenless_name
#print axioms danish_naming_uses_the_relatives_component_first_with_matched_consent_or_preexisting_death
#print axioms one_age_controls_both_minor_eligibility_and_the_childs_own_assent
#print axioms an_inherited_frisian_patronymic_surname_can_change_endings_under_the_corresponding_procedure

end GermanLegalLean.Verification.IndependentTraditionalChildNames
