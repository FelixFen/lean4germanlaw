import GermanLegalLean.Statutes.BGB.ChildReacquiredSurnames
import GermanLegalLean.Statutes.BGB.ChildStepfamilySurnames
import GermanLegalLean.Statutes.BGB.ChildGenderedSurnames

namespace GermanLegalLean.Verification.IndependentChildSpecialSurnames

open GermanLegalLean.BGB

open ChildNameBasis ChildSpecialSurnameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open PerformanceBreach (Occurrence)

def mark (id : String) (point : Tick) : Occurrence := ⟨id,point,.yes⟩

def given (word : String) : RecordedFamilyName := ⟨word,[word]⟩

def family : Family := ⟨"Isa Mirek","Sven Mirek",some "Anke Neuwirt"⟩

def childFile : ChildContext := ⟨family,mark "Ganz konkret dokumentierte Geburt Isa" 20,900,.yes,.yes,.yes⟩

def certifiedSignature : Form.DeclarationFacts :=
  {actualDocument := .yes,certifiedPaperSignature := .yes}

def certificate (authors : List String) : Form.Facts :=
  { declarations := if authors.length == 2 then .bilateral certifiedSignature certifiedSignature else .single certifiedSignature
    authenticationChoice := .unrestricted }

def filing (label : String) (t received : Tick) (makers : List String) : NameDeclaration :=
  ⟨family,mark label t,makers,"Standesamt Dresden",mark ("Zugang " ++ label) received,.yes,
    some (certificate makers),.yes⟩

def effects (d : NameDeclaration) (t : Tick) : EffectPoint :=
  ⟨family,d.act.name,mark ("Wirkung " ++ d.act.name) t,.yes⟩

def age (d : NameDeclaration) (n : Nat) : ChildParticipation :=
  ⟨family,d.act.name,d.act.atTime,none,.found n,.unknown,.unknown,.unknown,.unknown⟩

def birthday : BirthRecording := ⟨family,900,.found (some (mark "Geburtsurkunde des Kindes" 50)),.unknown⟩

def originalNameAt (n : String) (time : Tick) : BirthNameAt :=
  ⟨⟨family.child,time,"Bindende Urkunde zum Geburtsnamen",given n,.yes⟩,.yes⟩

def oldFamilyName := given "Mirek"
def sorbianForm := given "Mirekowa"

def singleParent : NameDeclaration := filing "Elterliche Erklärung der sorbischen Geburtsnamensform" 300 350 [family.firstParent]
def child'sAssent : NameDeclaration := filing "Isa erklärt persönliche Zustimmung" 315 330 [family.child]
def parentCare : CustodyReview := ⟨family,300,.yes,.no⟩
def rightOfOther : OtherParentReview := ⟨family,family.secondParent,singleParent.act.name,300,.no,.unknown⟩

def consented (statement : NameDeclaration) : ChildParticipation := {
  (age singleParent 15) with
  action := some statement
  completedYearsAtChildAct := .found 15
  limitedTransactionalCapacity := .yes
  assentByLegalRepresentative := .yes
  actualChildConsentOrJoinder := .yes
}

def parent'sProcedure (statement : NameDeclaration) : ChildGenderedSurnames.Procedure :=
  ⟨singleParent,effects singleParent 360,consented statement,.parent family.firstParent parentCare rightOfOther,birthday⟩

def toSorbian : ChildGenderedSurnames.Proposal := ⟨originalNameAt "Mirek" 300,sorbianForm,.yes⟩

def adaptation (statement : NameDeclaration) : ChildGenderedSurnames.Initial :=
  let procedure := parent'sProcedure statement
  ⟨procedure,toSorbian,.sorbian (ChildGenderedSurnames.FormKey.ofProposal toSorbian procedure childFile) .yes .yes,.yes,
    .noneThroughDeclaration family.child singleParent.act.name .yes⟩

def aliasInChildAct : NameDeclaration := {child'sAssent with act.name := singleParent.received.name}

def assentByWrongPerson : NameDeclaration := {child'sAssent with makers := ["Fremde erklärende Person"]}

theorem the_childs_own_timely_consent_from_age_fourteen_is_separate :
    ((adaptation child'sAssent).applies childFile).established = true ∧
    ((adaptation assentByWrongPerson).applies childFile).established false = true ∧
    ((adaptation {child'sAssent with received.atTime := 415}).applies childFile).established false = true := by
  decide +kernel

theorem conflicting_child_declaration_and_later_parent_receipt_are_reported :
    !((adaptation aliasInChildAct).applies childFile).established = true ∧
    ((adaptation aliasInChildAct).applies childFile).gaps.any (·.evidence == .disputed) = true := by
  decide +kernel

def revokeFiled := filing "Persönlicher Widerruf der volljährig gewordenen Isa" 530 552 [family.child]
def revokeProcedure : ChildGenderedSurnames.Procedure := ⟨revokeFiled,effects revokeFiled 555,age revokeFiled 19,.self,birthday⟩

def revocation : ChildGenderedSurnames.Revocation :=
  ⟨adaptation child'sAssent,originalNameAt "Mirekowa" 530,revokeProcedure,.yes,.unknown⟩

def reusedRevocationAct : ChildGenderedSurnames.Revocation :=
  let statement := {revokeFiled with act.name := singleParent.act.name}
  {revocation with procedure := ⟨statement,effects statement 555,age statement 19,.self,birthday⟩}

def newRequest := filing "Noch eine gewünschte geschlechtsangepasste Namensform" 620 642 [family.child]

def renewed : ChildGenderedSurnames.Initial :=
  let p : ChildGenderedSurnames.Procedure := ⟨newRequest,effects newRequest 650,age newRequest 19,.self,birthday⟩
  let proposal : ChildGenderedSurnames.Proposal := ⟨originalNameAt "Mirek" 620,sorbianForm,.yes⟩
  ⟨p,proposal,.sorbian (ChildGenderedSurnames.FormKey.ofProposal proposal p childFile) .yes .yes,.yes,
    revocation.forHistory childFile⟩

theorem the_actual_adult_revocation_bars_the_later_qualified_initial_action :
    (revocation.applies childFile).established = true ∧
    (renewed.applies childFile).established false = true ∧
    ({renewed with history := .noneThroughDeclaration family.child newRequest.act.name .yes}.applies childFile).established = true ∧
    ({revocation with procedure.filed.makers := [family.firstParent]}.applies childFile).established false = true := by
  decide +kernel

theorem the_initial_action_and_much_later_revocation_cannot_share_one_confirmed_act_id :
    !(reusedRevocationAct.applies childFile).established = true ∧
    (reusedRevocationAct.applies childFile).gaps.any (·.evidence == .disputed) = true := by
  decide +kernel

def stepSpouse := "Nando Lehnert"
def stepMarriage : MarriedNames.Context := ⟨⟨"Stiefehe ML72",family.firstParent,stepSpouse⟩,100,900,.yes,.yes⟩

def commonSurname : MarriedNames.CommonNameAt :=
  ⟨stepMarriage.marriage,"Ehename der Stiefehe ML72",110,115,given "Lehnert",[stepSpouse],.continuesThrough 900,.yes⟩

def stepFamily : ChildStepfamilySurnames.Stepfamily :=
  ⟨family.firstParent,stepSpouse,⟨stepMarriage,460,.yes⟩,commonSurname,.yes⟩

def insertionAct := filing "Selbst beantragte Einbenennung nach 18" 460 470 [family.child]

def selfInsertion : ChildStepfamilySurnames.AdultInsertion :=
  ⟨stepFamily,originalNameAt "Mirek" 460,.marriedSurname,insertionAct,effects insertionAct 475,age insertionAct 19,
    .consent (filing "Sven stimmt genau dieser Einbenennung zu" 431 435 [family.firstParent]) .yes,
    .consent (filing "Nando stimmt genau dieser Einbenennung zu" 440 448 [stepSpouse]) .yes,none⟩

def restoreAct := filing "Eigene Rückbenennung Isa Lehnert" 720 725 [family.child]
def leftHousehold : ChildStepfamilySurnames.Trigger :=
  .childLeftHousehold "Gemeinsamer Haushalt an späterer Wohnanschrift" (mark "Volljähriges Kind zieht nach späterem Einzug wieder aus" 650) .yes .unknown

def endingMarriage : ChildStepfamilySurnames.Trigger :=
  .marriageEnded stepMarriage.marriage.marriage (mark "Rechtskräftige Auflösung der zugeordneten Stiefehe" 670) .yes .unknown

def restoration (trigger : ChildStepfamilySurnames.Trigger) : ChildStepfamilySurnames.Restoration :=
  ⟨.ordinaryAdult selfInsertion,trigger,originalNameAt "Lehnert" 720,restoreAct,effects restoreAct 729,.adult,age restoreAct 21⟩

theorem actual_adult_entry_without_present_household_and_later_divorce_of_this_marriage :
    (selfInsertion.applies childFile).established = true ∧
    (restoration endingMarriage |>.applies childFile).established = true ∧
    (restoration (.marriageEnded "Andere Ehe" (mark "Tatsächliche Auflösung anderer Ehe" 670) .yes .unknown)
      |>.applies childFile).established false = true := by
  decide +kernel

def originalAdultInsertionKey : ChildStepfamilySurnames.EntryKey :=
  ⟨family,family.firstParent,stepSpouse,stepMarriage.marriage.marriage,none,insertionAct.act.name⟩

def householdLaterJoined : ChildStepfamilySurnames.SubsequentHousehold :=
  ⟨originalAdultInsertionKey,"Gemeinsamer Haushalt an späterer Wohnanschrift",
    mark "Eigenständig belegter Einzug dieses Kindes zu beiden Ehegatten" 565,.yes,.unknown,.unknown⟩

def qualifiedDeparture (file : ChildStepfamilySurnames.SubsequentHousehold) : ChildStepfamilySurnames.Trigger :=
  .childLeftHousehold "Gemeinsamer Haushalt an späterer Wohnanschrift"
    (mark "Belegter späterer Auszug aus diesem gemeinsamen Haushalt" 650) .yes .unknown (some file)

theorem actually_later_joining_and_leaving_the_common_household_can_support_restoration :
    (restoration (qualifiedDeparture householdLaterJoined) |>.applies childFile).established = true ∧
    !(restoration leftHousehold |>.applies childFile).established = true ∧
    !(restoration leftHousehold |>.applies childFile).established false = true ∧
    (restoration (qualifiedDeparture {householdLaterJoined with admitted.atTime := 675}) |>.applies childFile).established false = true :=
  by decide +kernel

def formerParentsMarriage : MarriedNames.Context :=
  ⟨⟨"Frühere Ehe der beiden rechtlichen Eltern",family.firstParent,"Anke Neuwirt"⟩,40,900,.yes,.yes⟩

def parentsOldCommonName : MarriedNames.CommonNameAt :=
  ⟨formerParentsMarriage.marriage,"Gemeinsamer früherer Name Neuwirt",45,46,given "Neuwirt",
    ["Anke Neuwirt"],.continuesThrough 900,.yes⟩

def priorMarriage : MarriedNames.FormerMarriage :=
  ⟨formerParentsMarriage,family.firstParent,parentsOldCommonName,.divorced,⟨.yes,some 120⟩,.yes⟩

def regainFiling : MarriedNames.Filing :=
  ⟨formerParentsMarriage.marriage,"Namenswiederannahme Mirek S31",.regain,family.firstParent,none,175,
    ⟨.yes,some 190⟩,"Standesamt Dresden",.yes,.yes,.unknown,some (certificate [family.firstParent]),.yes⟩

def regainedBirthName : MarriedNames.AttestedName :=
  ⟨formerParentsMarriage.marriage,family.firstParent,.birthRegister,45,"Zugeordnete Geburtsurkunde Sven",given "Mirek",.yes⟩

def regained : MarriedNames.Reacquisition :=
  ⟨priorMarriage,regainFiling,.birth,regainedBirthName⟩

def adultRegainAct := filing "Volljähriges Kind nach der Scheidung" 455 479 [family.child]

def regainLink : ChildReacquiredSurnames.ResumedName :=
  ⟨regained,⟨family.firstParent,455,"Rechtswirksam angenommener Name",given "Mirek",.yes⟩,
    mark "Zugang der tatsächlichen Wiederannahme" 190,.yes,.unknown,.yes⟩

def desiredDouble : RecordedFamilyName := ⟨"Neuwirt-Mirek",["Neuwirt","Mirek"]⟩

def chosenDouble : ChildReacquiredSurnames.AdultChange :=
  ⟨regainLink,originalNameAt "Neuwirt" 455,.doubleName desiredDouble .yes,adultRegainAct,effects adultRegainAct 490,
    age adultRegainAct 20,
    .consent (filing "Zustimmung von Sven genau zum beantragten Doppelnamen" 413 425 [family.firstParent]) .yes⟩

def wrongDisplay : RecordedFamilyName := ⟨"Bachmann",["Neuwirt","Mirek"]⟩

def mismatchedRenderedName : ChildReacquiredSurnames.AdultChange :=
  {chosenDouble with choice := .doubleName wrongDisplay .yes}

def prematureResumption : ChildReacquiredSurnames.AdultChange :=
  {chosenDouble with sourceName.formerSurnameReview.former.legallyEffectiveEnd.time := some 200}

theorem actual_resumption_and_the_otherwise_established_double_name :
    (chosenDouble.applies childFile).established = true ∧
    ({chosenDouble with parentPermission := .affirmativelyMissing .yes}.applies childFile).established false = true ∧
    (prematureResumption.applies childFile).established false = true := by
  decide +kernel

theorem an_unrelated_literal_display_cannot_use_independently_valid_components :
    !(mismatchedRenderedName.applies childFile).established = true ∧
    (Obligations.Datum.value? (mismatchedRenderedName.name childFile)).isNone = true := by
  decide +kernel

#print axioms the_childs_own_timely_consent_from_age_fourteen_is_separate
#print axioms conflicting_child_declaration_and_later_parent_receipt_are_reported
#print axioms the_actual_adult_revocation_bars_the_later_qualified_initial_action
#print axioms the_initial_action_and_much_later_revocation_cannot_share_one_confirmed_act_id
#print axioms actual_adult_entry_without_present_household_and_later_divorce_of_this_marriage
#print axioms actually_later_joining_and_leaving_the_common_household_can_support_restoration
#print axioms actual_resumption_and_the_otherwise_established_double_name
#print axioms an_unrelated_literal_display_cannot_use_independently_valid_components

end GermanLegalLean.Verification.IndependentChildSpecialSurnames
