import GermanLegalLean.Statutes.BGB.ChildBirthNames

namespace GermanLegalLean.BGB.ChildNameChanges

open ChildNameBasis ChildBirthNames
open AdoptionStatusAndName (RecordedFamilyName)
open MarriedNames (fact gap SingleSelection)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev soleBirthSource := "bgb.1617a.1.1.birth_name_of_the_parent_with_sole_custody"
abbrev reductionSource := "bgb.1617a.2.1.sole_custody_parent_can_shorten_multiple_components"
abbrev grantSource := "bgb.1617a.3.1.sole_custody_can_grant_other_parents_name_or_double_name"
abbrev grantComponentsSource := "bgb.1617a.3.2.double_name_and_component_rules_apply"
abbrev soleConsentSource := "bgb.1617a.4.1.child_and_applicable_other_parent_consent"
abbrev soleFormSource := "bgb.1617a.4.2.declarations_are_authenticated_with_early_shortening_exception"
abbrev soleChildFormSource := "bgb.1617a.4.3.older_child_must_personally_declare_with_assent_as_applicable"
abbrev laterCustodySource := "bgb.1617b.1.1.new_joint_custody_can_redetermine_existing_birth_name"
abbrev laterAssentSource := "bgb.1617b.1.2.child_at_five_must_join_redetermination"
abbrev laterRulesSource := "bgb.1617b.1.3.choice_form_sibling_and_personal_declaration_rules_apply"
abbrev nonFatherSource := "bgb.1617b.2.1.after_final_disclaimer_child_or_man_under_age_limit_can_request_mothers_birth_time_name"
abbrev nonFatherFilingSource := "bgb.1617b.2.2.request_must_be_authenticated_and_filed_at_registry"
abbrev nonFatherChildSource := "bgb.1617b.2.3.child_request_personal_action_and_spouses_joinder_as_applicable"
abbrev maternalSubsetSource := "bgb.1617b.3.1.mothers_multicomponent_name_may_be_shortened_by_corresponding_rules"
abbrev laterMarriedSource := "bgb.1617c.1.1.child_at_five_must_join_later_married_name"
abbrev ownChildSource := "bgb.1617c.1.2.limited_child_at_fourteen_declares_personally_with_representative_assent"
abbrev childRegistrySource := "bgb.1617c.1.3.child_declaration_requires_registry_and_authentication"
abbrev changedMarriedSource := "bgb.1617c.2.1.1.applies_to_change_of_existing_married_name"
abbrev changedOtherSource := "bgb.1617c.2.1.2.applies_to_nonmarital_change_of_a_parents_name_used_as_birth_name"
abbrev childSpouseSource := "bgb.1617c.3.1.childs_married_name_changes_only_if_spouse_joins"
abbrev childSpouseFormSource := "bgb.1617c.3.1.spousal_declaration_requires_registry_and_authentication"

def sameName (first second : RecordedFamilyName) : Bool :=
  first.display == second.display && first.components == second.components

def evaluateName (qualification : Guard) (chosen : RecordedFamilyName) : Datum RecordedFamilyName :=
  if qualification.established then .found chosen
  else if qualification.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure SoleBirthName where
  parent : String
  birthCustody : CustodyReview
  parentNameAtBirth : NameAt
  parents : ParentsCommonName
  deriving Repr

def SoleBirthName.scope (file : SoleBirthName) (context : ChildContext) : Guard := .all [
  file.birthCustody.sole context context.birth.atTime file.parent soleBirthSource,
  file.parents.absence context context.birth.atTime soleBirthSource,
  file.parentNameAtBirth.matching file.parent context.birth.atTime soleBirthSource]

def SoleBirthName.name (file : SoleBirthName) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.scope context) file.parentNameAtBirth.name

structure SoleShortening where
  parent : String
  previousNameOfParent : NameAt
  actualChildName : NameAt
  custody : CustodyReview
  statement : NameDeclaration
  selection : SingleSelection
  registration : BirthRecording
  child : ChildParticipation
  deriving Repr

def SoleShortening.assigns (file : SoleShortening) (context : ChildContext) (before : RecordedFamilyName)
    (source : String) : Guard :=
  let t := file.statement.act.atTime
  .all [file.custody.sole context t file.parent source,
    file.actualChildName.matching context.family.child t source,
    .check "Verkürzung betrifft genau den bisher aus diesem Rechtsweg geführten mehrteiligen Namen"
      (before.components.length > 1 && sameName before file.actualChildName.name &&
        sameName before file.previousNameOfParent.name && file.previousNameOfParent.atTime ≤ t),
    file.statement.scope context [file.parent] source,
    (match file.selection with
    | .whole => .bottom
    | .subset _ _ =>
      let chosen := DeterminationKind.wholeOrSubset file.previousNameOfParent file.selection
      chosen.legalComponents file.parent file.parent file.previousNameOfParent.atTime source),
    file.registration.formWhenNeeded file.statement context soleFormSource,
    file.child.requireFromFive file.statement context true soleConsentSource]

def SoleShortening.valid (file : SoleShortening) (origin : SoleBirthName) (context : ChildContext) : Guard :=
  .all [origin.scope context,
    .check "Die Namensverkürzung erklärt der ursprünglich allein sorgeberechtigte Elternteil" (file.parent == origin.parent),
    file.assigns context origin.parentNameAtBirth.name reductionSource]

def SoleShortening.name (file : SoleShortening) (origin : SoleBirthName) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.valid origin context) (file.selection.name file.previousNameOfParent.name)

inductive PriorSoleName where
  | fromBirth (origin : SoleBirthName)
  | shortened (origin : SoleBirthName) (act : SoleShortening)
  deriving Repr

def PriorSoleName.parent : PriorSoleName → String
  | .fromBirth origin | .shortened origin _ => origin.parent

def PriorSoleName.effectiveFrom (file : PriorSoleName) (context : ChildContext) : Tick :=
  match file with
  | .fromBirth _ => context.birth.atTime
  | .shortened _ act => act.statement.received.atTime

def PriorSoleName.name (file : PriorSoleName) (context : ChildContext) : Datum RecordedFamilyName :=
  match file with
  | .fromBirth origin => origin.name context
  | .shortened origin declaration => declaration.name origin context

structure SoleGrant where
  prior : PriorSoleName
  otherParent : String
  currentChildName : NameAt
  custody : CustodyReview
  declaration : NameDeclaration
  selection : DeterminationKind
  child : ChildParticipation
  otherConsent : ParentPermission
  deriving Repr

def SoleGrant.valid (file : SoleGrant) (context : ChildContext) : Guard :=
  let parent := file.prior.parent
  let t := file.declaration.act.atTime
  .all [context.pair grantSource,file.custody.sole context t parent grantSource,
    .check "Anderer Elternteil und der erklärende sorgeberechtigte Elternteil sind unterschieden"
      (parent != file.otherParent && context.family.containsParent file.otherParent),
    .check "Der belegte Ausgangsname ist vor der betrachteten Erteilung wirksam geworden"
      (file.prior.effectiveFrom context ≤ t),
    file.currentChildName.matching context.family.child t grantSource,
    (file.prior.name context).checked "Tatsächlich geführter Name aus der ursprünglichen Regel oder der späteren Verkürzung"
      [grantSource] fun name => .check "Der Ausgangsname ist bis zu dieser Erklärung der Geburtsname geblieben"
        (sameName name file.currentChildName.name),
    file.declaration.scope context [parent] grantSource,file.declaration.authenticated soleFormSource,
    (match file.selection with
    | .wholeOrSubset original _ => .all [
      .check "Ein allein erteilter Name ist der des anderen Elternteils" (original.person == file.otherParent),
      file.selection.legalComponents parent file.otherParent t grantComponentsSource]
    | .combined .. => file.selection.legalComponents parent file.otherParent t grantComponentsSource),
    file.child.requireFromFive file.declaration context true soleChildFormSource,
    file.otherConsent.satisfied file.otherParent file.declaration context true false soleConsentSource]

def SoleGrant.name (file : SoleGrant) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := file.valid context
  if guard.established then file.selection.name
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

structure LaterJointCustody where
  childHadPriorBirthName : NameAt
  priorNameIsBirthName : Evidence := .unknown
  jointlyEstablished : Occurrence
  earlierNameBeforeJointAtSharedTick : Evidence := .unknown
  newlyJointInLaw : Evidence := .unknown
  choice : JointNameChoice
  child : ChildParticipation
  deriving Repr

def LaterJointCustody.valid (file : LaterJointCustody) (context : ChildContext) : Guard := .all [
  file.choice.sharedRequirements context,
  file.childHadPriorBirthName.matching context.family.child file.childHadPriorBirthName.atTime laterCustodySource,
  fact laterCustodySource "Der frühere belegte Name war der Geburtsname des Kindes" file.priorNameIsBirthName,
  (if file.childHadPriorBirthName.atTime == file.jointlyEstablished.atTime then
    fact laterCustodySource "Die Reihenfolge bestätigt den bereits geführten Geburtsnamen" file.earlierNameBeforeJointAtSharedTick
  else .check "Der belegte Geburtsname liegt vor der neuen gemeinsamen Sorge"
    (file.childHadPriorBirthName.atTime < file.jointlyEstablished.atTime)),
  .check "Der konkrete Zuständigkeitswechsel ist bezeichnet und geht der Neubestimmung nicht nach"
    (!file.jointlyEstablished.name.isEmpty && file.jointlyEstablished.atTime ≤ file.choice.declaration.act.atTime),
  file.jointlyEstablished.observed context.assessedAt "Gemeinsame Sorge für das Kind wurde neu begründet" [laterCustodySource],
  fact laterCustodySource "Der Wechsel ist eine nachträgliche Begründung der gemeinsamen elterlichen Sorge" file.newlyJointInLaw,
  file.child.requireFromFive file.choice.declaration context false laterAssentSource]

def LaterJointCustody.name (file : LaterJointCustody) (context : ChildContext) : Datum RecordedFamilyName :=
  let guard := file.valid context
  if guard.established then file.choice.selection.name
  else if guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def LaterJointCustody.siblingName (file : LaterJointCustody) (older younger : ChildContext) : Datum RecordedFamilyName :=
  if (laterCommonChild older younger).established then file.name older else .unknown

inductive PaternityApplication where
  | byChild (representative : Option String) (lawfullyActs : Evidence) (limitedCapacity : Evidence) (representativeAssent : Evidence)
  | byMan
  deriving Repr

structure PaternityCorrection where
  mother : String
  motherLegallyEstablished : Evidence := .unknown
  maternalNameAtBirth : NameAt
  man : String
  formerBirthName : NameAt
  derivedFromHisFamilyName : Evidence := .unknown
  finalDecision : Occurrence
  decisionExcludesPaternityOfThisManForThisChild : Evidence := .unknown
  request : NameDeclaration
  finalBeforeRequestAtSharedTick : Evidence := .unknown
  ageAtRequest : Datum Nat
  applicant : PaternityApplication
  deriving Repr

def PaternityCorrection.application (file : PaternityCorrection) (context : ChildContext) : Guard :=
  let source := nonFatherFilingSource
  .all [file.request.authenticated source,
    file.ageAtRequest.checked "Rechtlich ermitteltes Lebensalter des Kindes bei diesem Antrag" [nonFatherSource] fun age =>
      match file.applicant with
      | .byMan => .all [file.request.scope context [file.man] source,
        .check "Bei Antrag des Mannes hat das Kind das fünfte Lebensjahr noch nicht vollendet" (age < 5)]
      | .byChild representative lawful limited assent =>
        let acting := representative.getD context.family.child
        .all [file.request.scope context [acting] source,
          fact nonFatherChildSource "Die Erklärung wird rechtlich gültig durch das Kind oder für das Kind abgegeben" lawful,
          if age < 14 then .top else
            .any [.deny (fact nonFatherChildSource "Das Kind ist bei dieser Erklärung in der Geschäftsfähigkeit beschränkt" limited),
              .all [fact nonFatherChildSource "Bei der Erklärung liegt beschränkte Geschäftsfähigkeit vor" limited,
                .check "Bei vollendetem vierzehnten Lebensjahr erklärt das beschränkt geschäftsfähige Kind persönlich"
                  (acting == context.family.child),
                fact nonFatherChildSource "Gesetzliche Vertretung stimmt der persönlichen Erklärung zu" assent]]]]

def PaternityCorrection.procedure (file : PaternityCorrection) (context : ChildContext) : Guard := .all [
  context.scope nonFatherSource,
  .check "Konkreter Mann, rechtliche Mutter und gerichtliche Entscheidung sind unterschieden und identifiziert"
    (!file.man.isEmpty && file.mother != file.man && context.family.containsParent file.mother && !file.finalDecision.name.isEmpty),
  fact nonFatherSource "Die tatsächlich bezeichnete Person ist für diese Geburtsnamensfrage rechtliche Mutter" file.motherLegallyEstablished,
  file.maternalNameAtBirth.matching file.mother context.birth.atTime nonFatherSource,
  file.formerBirthName.matching context.family.child file.formerBirthName.atTime nonFatherSource,
  .check "Der frühere Geburtsname ist für die Zeit zwischen Geburt und gerichtlicher Rechtskraft dokumentiert"
    (context.birth.atTime ≤ file.formerBirthName.atTime && file.formerBirthName.atTime ≤ file.finalDecision.atTime),
  file.finalDecision.observed context.assessedAt "Rechtskräftige gerichtliche Entscheidung zu diesem konkreten Elternstatus" [nonFatherSource],
  fact nonFatherSource "Entscheidung stellt rechtskräftig fest, dass genau dieser Mann nicht Vater dieses Kindes ist"
    file.decisionExcludesPaternityOfThisManForThisChild,
  PaidBusinessManagement.chronology nonFatherSource [file.finalDecision,file.request.act,file.request.received],
  PaidBusinessManagement.ordered nonFatherSource "Der Antrag folgt der tatsächlich eingetretenen Rechtskraft"
    file.finalDecision file.request.act file.finalBeforeRequestAtSharedTick,
  file.application context]

def PaternityCorrection.valid (file : PaternityCorrection) (context : ChildContext) : Guard := .all [
  file.procedure context,
  fact nonFatherSource "Gerade der Familienname dieses Mannes war zum Geburtsnamen des Kindes geworden"
    file.derivedFromHisFamilyName]

def PaternityCorrection.name (file : PaternityCorrection) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.valid context) file.maternalNameAtBirth.name

def PaternityCorrection.mayShortenMaternalName (file : PaternityCorrection) (shortening : SoleShortening)
    (context : ChildContext) : Guard :=
  .all [file.valid context,
    .check "Verkürzung betrifft den wirklichen Namen der Mutter nach Eintragung aus dem erfolgreichen Antrag"
      (shortening.parent == file.mother && file.request.received.atTime ≤ shortening.statement.act.atTime),
    shortening.assigns context file.maternalNameAtBirth.name maternalSubsetSource]

def PaternityCorrection.maternalShortening (file : PaternityCorrection) (shortening : SoleShortening)
    (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.mayShortenMaternalName shortening context) (shortening.selection.name shortening.previousNameOfParent.name)

inductive ParentalChangeKind where
  | subsequentlyCommonName (newlyEffectiveMarriedName : Evidence)
  | changedCommonName (oldMarriedNameHadBecomeBirthName : Evidence)
  | otherChangeOfParentName (priorBasedOn1617To1617b : Evidence) (notDueToMarriage : Evidence)
  | unknown | disputed
  deriving Repr

structure ParentalNameChange where
  family : Family
  change : Occurrence
  parent : String
  oldChildName : NameAt
  newParentName : NameAt
  legallyEffectiveChangeAffectsThisChild : Evidence := .unknown
  kind : ParentalChangeKind
  child : ChildParticipation
  deriving Repr

def ParentalNameChange.applies (file : ParentalNameChange) (context : ChildContext) : Guard := .all [
  context.scope laterMarriedSource,
  .check "Namensänderung betrifft genau dieses Kind und einen bezeichneten Elternteil"
    (file.family == context.family && context.family.containsParent file.parent && !file.change.name.isEmpty &&
      context.birth.atTime ≤ file.oldChildName.atTime && file.oldChildName.atTime ≤ file.change.atTime),
  file.oldChildName.matching context.family.child file.oldChildName.atTime laterMarriedSource,
  file.change.observed context.assessedAt "Tatsächliche Änderung des Namens im konkret geprüften Zusammenhang" [laterMarriedSource],
  file.newParentName.matching file.parent file.change.atTime laterMarriedSource,
  fact laterMarriedSource "Die Ausgangslage für die beurteilte gesetzliche Erstreckung auf dieses Kind ist festgestellt"
    file.legallyEffectiveChangeAffectsThisChild,
  (match file.kind with
  | .subsequentlyCommonName established => .all [context.pair laterMarriedSource,
    fact laterMarriedSource "Eltern bestimmen ab diesem Zeitpunkt wirksam erstmals diesen gemeinsamen Ehenamen" established]
  | .changedCommonName established => .all [context.pair changedMarriedSource,
    fact changedMarriedSource "Der jetzt geänderte Ehename war zuvor der Geburtsname dieses Kindes geworden" established]
  | .otherChangeOfParentName basis nonMarriage => .all [
    fact changedOtherSource "Der Name dieses Elternteils wurde nach §§ 1617, 1617a oder 1617b als Geburtsname erworben" basis,
    fact changedOtherSource "Die konkrete Namensänderung ist auf andere Weise als durch Eheschließung erfolgt" nonMarriage]
  | .unknown => gap laterMarriedSource "Rechtliche Art der für das Kind erheblichen elterlichen Namensänderung"
  | .disputed => fact laterMarriedSource "Art der elterlichen Namensänderung ist streitig" .disputed),
  file.child.requireFromFiveForEvent file.change context true laterMarriedSource]

def ParentalNameChange.name (file : ParentalNameChange) (context : ChildContext) : Datum RecordedFamilyName :=
  evaluateName (file.applies context) file.newParentName.name

structure ChildsMarriedName where
  spouse : String
  marriage : MarriedNames.CurrentMarriage
  formerBirthName : NameAt
  formerSpousesName : NameAt
  marriedNameMatchedBirthName : Evidence := .unknown
  nameChange : Occurrence
  resultingBirthName : NameAt
  spouseAssented : ParentPermission
  deriving Repr

def ChildsMarriedName.extends (file : ChildsMarriedName) (context : ChildContext) : Guard := .all [
  file.marriage.applies childSpouseSource,
  .check "Ehename und Ehegatte betreffen die konkret benannte Ehe des Kindes"
    ((file.marriage.context.marriage.first == context.family.child && file.marriage.context.marriage.second == file.spouse) ||
      (file.marriage.context.marriage.second == context.family.child && file.marriage.context.marriage.first == file.spouse)),
  file.formerBirthName.matching context.family.child file.formerBirthName.atTime childSpouseSource,
  file.formerSpousesName.matching file.spouse file.formerBirthName.atTime childSpouseSource,
  .check "Der frühere Geburtsname und der vom Ehegatten zuvor geführte Name waren identisch und liegen vor der Änderung"
    (sameName file.formerBirthName.name file.formerSpousesName.name && file.formerBirthName.atTime < file.nameChange.atTime &&
      file.marriage.context.wedding ≤ file.formerBirthName.atTime && file.nameChange.atTime ≤ file.marriage.atTime &&
      file.marriage.context.asOf == context.assessedAt),
  file.nameChange.observed context.assessedAt "Rechtlich wirksam gewordene Änderung des Geburtsnamens" [childSpouseSource],
  file.resultingBirthName.matching context.family.child file.nameChange.atTime childSpouseSource,
  fact childSpouseSource "Der frühere Geburtsname war der betroffene Ehename dieses Kindes" file.marriedNameMatchedBirthName,
  (match file.spouseAssented with
  | .consent statement related => .all [statement.scope context [file.spouse] childSpouseFormSource,
    statement.authenticated childSpouseFormSource,
    .check "Der tatsächliche Ehegattenanschluss und sein Ehestatus betreffen denselben maßgeblichen Zeitpunkt"
      (statement.act.atTime == file.marriage.atTime),
    PaidBusinessManagement.chronology childSpouseFormSource [file.nameChange,statement.act,statement.received],
    fact childSpouseSource "Der Ehegatte schließt sich genau dieser Änderung im konkret bezeichneten Ehenamen an" related]
  | .unknown => gap childSpouseSource "Anschlusserklärung des Ehegatten zur konkreten Namensänderung"
  | .disputed => fact childSpouseSource "Anschlusserklärung des Ehegatten ist streitig" .disputed
  | .affirmativelyMissing e => if e == .yes then .bottom else gap childSpouseSource "Anschlusserklärung innerhalb der relevanten Zeit"
  | _ => .bottom)]

end GermanLegalLean.BGB.ChildNameChanges
