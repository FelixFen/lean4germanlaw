import GermanLegalLean.Statutes.BGB.ChildReacquiredSurnames
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.ChildReacquiredSurnamesCases

open ChildReacquiredSurnames ChildNameBasis ChildSpecialSurnameBasis
open AdoptionStatusAndName (RecordedFamilyName)
open MarriageImpediments (Key)
open PerformanceBreach (Occurrence)

def event (id : String) (t : Tick) : Occurrence := ⟨id,t,.yes⟩
def family : Family := ⟨"Mila Feld","Lea Feld",some "Tom Gruber"⟩
def context : ChildContext := ⟨family,event "Geburt Mila" 130,550,.yes,.yes,.yes⟩
def oldMarriage : Key := ⟨"Ehe Feld/Gruber-66","Lea Feld","Tom Gruber"⟩
def formerContext : MarriedNames.Context := ⟨oldMarriage,100,550,.yes,.yes⟩

def formSingleFacts : Form.DeclarationFacts :=
  {actualDocument := .yes,certifiedPaperSignature := .yes,actualElectronicDocument := .no}
def formFacts (two : Bool := false) : Form.Facts :=
  { declarations := if two then .bilateral formSingleFacts formSingleFacts else .single formSingleFacts
    authenticationChoice := .unrestricted
    jointNotarialRecording := .no
    recordedOffer := .no
    recordedAcceptance := .no }

def familyName (simple : String) : RecordedFamilyName := ⟨simple,[simple]⟩
def fieldName := familyName "Feld"
def previousName := familyName "Gruber"

def issuance (identity : String) (makers : List String) (issued received : Tick) : NameDeclaration :=
  ⟨family,event (identity ++ " abgegeben") issued,makers,"Standesamt Linden",event (identity ++ " zugegangen") received,
    .yes,some (formFacts (makers.length == 2)),.yes⟩

def effectFor (filing : NameDeclaration) (atTime : Tick) : EffectPoint :=
  ⟨family,filing.act.name,event (filing.act.name ++ " wurde namensrechtlich wirksam") atTime,.yes⟩

def motherFiling := issuance "Namenserteilung N-A" ["Lea Feld"] 320 324
def childFiling := issuance "Namensanschluss N-E" ["Mila Feld"] 335 339
def parentConsent (who : String) (issued received : Tick) : ParentPermission :=
  .consent (issuance (who ++ " stimmt der konkret bezeichneten Namensänderung zu") [who] issued received) .yes

def participation (d : NameDeclaration) (age : Nat) : ChildParticipation :=
  ⟨family,d.act.name,d.act.atTime,none,.found age,.no,.unknown,.unknown,.unknown⟩

def byChild (d : NameDeclaration) (age : Nat) : ChildParticipation :=
  {participation d age with
    action := some (issuance "Kindeserklärung für N-A" [family.child] 310 314)
    limitedTransactionalCapacity := .yes
    assentByLegalRepresentative := .yes
    actualChildConsentOrJoinder := .yes
    completedYearsAtChildAct := .found age }

def beginRegain : MarriedNames.Reacquisition :=
  let former : MarriedNames.FormerMarriage :=
    ⟨formerContext,"Lea Feld",
      ⟨oldMarriage,"Bestimmung E-A",100,100,previousName,["Tom Gruber"],.continuesThrough 490,.yes⟩,
      .divorced,.known 238,.yes⟩
  ⟨former,
    ⟨oldMarriage,"Wiederannahme Feld W-F",.regain,"Lea Feld",none,253,.known 257,"Standesamt Linden",
      .yes,.yes,.no,some (formFacts false),.yes⟩,
    .birth,⟨oldMarriage,"Lea Feld",.birthRegister,100,"Geburtsregister Elternteil",fieldName,.yes⟩⟩

def register (person : String) (atTime : Tick) (name : RecordedFamilyName) : NameAt :=
  ⟨person,atTime,"Eintrag für " ++ person,name,.yes⟩
def resumeAt (d : NameDeclaration) : ResumedName :=
  ⟨beginRegain,register "Lea Feld" d.act.atTime fieldName,event "Wiederannahme W-F zugegangen" 257,.yes,.unknown,.yes⟩

def childNameAt (d : NameDeclaration) : BirthNameAt := ⟨register family.child d.act.atTime previousName,.yes⟩

def minor : MinorGrant :=
  ⟨resumeAt motherFiling,childNameAt motherFiling,.parentSurname .whole,
    ⟨family,320,.yes,.yes⟩,
    ⟨family,"Wohnung von Lea Feld",["Lea Feld"],event "Aufnahme in Feld-Haushalt" 280,.yes,.yes⟩,
    motherFiling,effectFor motherFiling 326,participation motherFiling 4,
    ⟨family,some "Tom Gruber",motherFiling.act.name,320,.yes,parentConsent "Tom Gruber" 309 313⟩⟩

def approvedByCourt : ParentPermission := .replacedByCourt (event "Wirksamer familiengerichtlicher Ersatz" 325) .yes .yes

def childAdult : AdultChange :=
  ⟨resumeAt childFiling,childNameAt childFiling,.joinsParent,childFiling,effectFor childFiling 341,
    participation childFiling 18,parentConsent "Lea Feld" 330 333⟩

def scopeSpouse (permission : ParentPermission) : ChildNameChanges.ChildsMarriedName :=
  let marriage : MarriedNames.CurrentMarriage :=
    ⟨⟨⟨"Eigenständige Ehe Mila/Winter",family.child,"R. Winter"⟩,305,context.assessedAt,.yes,.yes⟩,345,.yes⟩
  ⟨"R. Winter",marriage,register family.child 328 previousName,register "R. Winter" 328 previousName,
    .yes,childAdult.effect.event,register family.child childAdult.effect.event.atTime fieldName,permission⟩

def widowed : MinorGrant := {minor with
  sourceName.formerSurnameReview.former.kind := .widowed
  custody.secondParentHasCustody := .no
  otherParent.consent := .unknown }

def pair : MinorGrant := {minor with choice := .doubleName "Feld" "Gruber" true .no}

def foreignChild : ChildContext := {context with family.firstParent := "Andere Mutter"}

private def report (id : String) (sources : List String) (guard : Guard) (outcome : String) (atTime : Tick) : Branch String :=
  ⟨id,sources,family.child,outcome,guard,if guard.established then some atTime else none⟩

private def minorCase (id description : String) (g : MinorGrant) : PackageCase :=
  let s := g.choice.source
  let base := g.applies context
  let extra := match g.sourceName.formerSurnameReview.former.kind with
    | .divorced => [otherConsentSource] ++
      (match g.otherParent.consent with | .replacedByCourt .. => [substituteSource] | _ => [])
    | .widowed => []
  ⟨id,description,[
    report "1617d-parent-may-confer-name" ([s,componentSource,minorConsentSource,formSource] ++ extra) base
      ("Erteilter Geburtsname · " ++ nameOf (g.name context)) g.effect.event.atTime],
    some context.assessedAt,[],["Das Alter und die gesetzliche Wirkung des Elternnamens werden zum Erklärungszeitpunkt geprüft."]⟩

private def adultCase (id description : String) (g : AdultChange) (ownSpouse : Option ChildNameChanges.ChildsMarriedName := none) :
    PackageCase :=
  ⟨id,description,[
    report "1617d-adult-child-chooses-name" [g.choice.source,regainParentConsentSource,formSource]
      (g.applies context) ("Eigener geänderter Geburtsname · " ++ nameOf (g.name context)) g.effect.event.atTime] ++
    ownSpouse.toList.map (fun spouse => report "1617d-adult-childs-married-name-changes" [spouseSource]
      (g.extendsToOwnMarriedName context spouse) "Der eigene Ehename erfasst auch den neuen Geburtsnamen."
      (match spouse.spouseAssented with
       | .consent related _ => max g.effect.event.atTime related.received.atTime
       | _ => g.effect.event.atTime)),
    some context.assessedAt,[],["Einwilligung des wiederannehmenden Elternteils und Erstreckung auf den Ehenamen sind eigene Feststellungen."]⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

theorem regained_name_and_composed_name_use_the_actual_parents_and_components :
    nameOf (minor.name context) = "Feld" ∧
    nameOf (pair.name context) = "Feld-Gruber" ∧
    nameOf ({pair with choice := .doubleName "Feld" "Gruber" false .yes}.name context) = "Gruber Feld" ∧
    ({pair with choice := .doubleName "Fremd" "Gruber" true .no}.applies context).established false = true ∧
    (minor.applies foreignChild).established false = true := by decide +kernel

theorem spouse_name_exclusion_and_custody_after_widowhood_are_independent :
    (widowed.applies context).established = true ∧
    ({widowed with custody.secondParentHasCustody := .yes}.applies context).established false = true ∧
    ({minor with sourceName.concreteParentalSurnameWasNotDeterminedAsCommonName := .no}.applies context).established false = true ∧
    ({minor with household.childStillIntegratedAtDeclaration := .no}.applies context).established false = true := by decide +kernel

theorem child_at_five_and_legally_required_parent_permission_are_checked_separately :
    ({minor with child := byChild motherFiling 14}.applies context).established = true ∧
    ({minor with child := {byChild motherFiling 14 with assentByLegalRepresentative := .no}}.applies context).established false = true ∧
    ({minor with child := {participation motherFiling 5 with actualChildConsentOrJoinder := .no}}.applies context).established false = true ∧
    ({minor with otherParent.consent := .affirmativelyMissing .yes}.applies context).established false = true ∧
    ({minor with otherParent.consent := approvedByCourt}.applies context).established = true := by decide +kernel

theorem age_of_majority_adult_permission_and_spousal_extension_control_different_effects :
    nameOf (childAdult.name context) = "Feld" ∧
    ({childAdult with adult := participation childFiling 17}.applies context).established false = true ∧
    ({childAdult with parentPermission := .affirmativelyMissing .yes}.applies context).established false = true ∧
    (childAdult.extendsToOwnMarriedName context (scopeSpouse (parentConsent "R. Winter" 345 347))).established = true ∧
    (childAdult.extendsToOwnMarriedName context (scopeSpouse (.affirmativelyMissing .yes))).established false = true := by decide +kernel

def admissionBeforeBirth : MinorGrant := {minor with
  household.admission := event "Behauptete Aufnahme vor dem feststehenden Geburtszeitpunkt" 90}

theorem positive_household_admission_before_birth_is_disputed :
    (admissionBeforeBirth.applies context).established = false ∧
    ((admissionBeforeBirth.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true := by decide +kernel

def inconsistentCompound : AdultChange := {childAdult with
  choice := .doubleName ⟨"Bachmann",["Gruber","Feld"]⟩ .yes}

theorem the_described_adult_double_name_has_to_render_both_selected_names :
    (inconsistentCompound.applies context).established = false ∧
    ((inconsistentCompound.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true ∧
    nameOf (inconsistentCompound.name context) = "Namensform offen" := by decide +kernel

def package : Package := ⟨"child-reacquired-surnames","Geburtsname nach dem wieder angenommenen Elternnamen",[
  minorCase "V1617d-elternname-nach-scheidung" "Der nach Scheidung wieder angenommene Name wird mit Zustimmung des mitsorgeberechtigten anderen Elternteils erteilt." minor,
  minorCase "V1617d-doppelname-mit-bindestrich" "Der Elternteil bestimmt je einen Namensbestandteil seines wieder angenommenen und des gegenwärtigen Geburtsnamens." pair,
  minorCase "V1617d-doppelname-ohne-bindestrich" "Die ausdrücklich gewählte andere Reihenfolge und der Verzicht auf den Bindestrich bestimmen die Namensform."
    {pair with choice := .doubleName "Feld" "Gruber" false .yes},
  minorCase "V1617d-fremder-doppelanteil" "Der erste ausgewählte Bestandteil stammt aus keinem der gesetzlich zugeordneten Namen."
    {pair with choice := .doubleName "Fremd" "Gruber" true .no},
  minorCase "V1617d-haushalt-nicht-aufgenommen" "Die konkrete Aufnahme in den Haushalt des wiederannehmenden Elternteils ist nicht bestätigt."
    {minor with household.childStillIntegratedAtDeclaration := .unknown},
  minorCase "V1617d-aufnahme-vor-geburt" "Der belegte Geburtstermin liegt nach der behaupteten Aufnahme desselben Kindes in den Haushalt."
    admissionBeforeBirth,
  minorCase "V1617d-verwitwet-alleinsorge" "Der andere Elternteil ist in der ehemaligen Ehe verstorben. Für das Kind sorgt die wiederannehmende Person allein." widowed,
  minorCase "V1617d-verwitwet-keine-alleinsorge" "Die vorgelegte Akte bestätigt für die zugeordnete Person keine alleinige Sorge."
    {widowed with custody.secondParentHasCustody := .yes},
  minorCase "V1617d-eigener-name-war-ehename" "Der Name des erklärenden Elternteils war in genau dieser Ehe Ehename geworden."
    {minor with sourceName.concreteParentalSurnameWasNotDeterminedAsCommonName := .no},
  minorCase "V1617d-fuenf-ohne-kindeseinwilligung" "Das Kind ist genau fünf Jahre alt. Die erforderliche Einwilligung liegt nach Prüfung nicht vor."
    {minor with child := {participation motherFiling 5 with actualChildConsentOrJoinder := .no}},
  minorCase "V1617d-vierzehn-persoenliche-erklaerung" "Das beschränkt geschäftsfähige Kind erklärt persönlich mit Zustimmung seiner Vertretung."
    {minor with child := byChild motherFiling 14},
  minorCase "V1617d-vierzehn-zustimmung-fehlt" "Wirksame Zustimmung der gesetzlichen Vertretung zur persönlichen Erklärung liegt ausdrücklich nicht vor."
    {minor with child := {byChild motherFiling 14 with assentByLegalRepresentative := .no}},
  minorCase "V1617d-mitsorge-andere-einwilligung-fehlt" "Nach Scheidung und bei gemeinsamer Sorge ist die Einwilligung des anderen Elternteils eindeutig nicht erteilt."
    {minor with otherParent.consent := .affirmativelyMissing .yes},
  minorCase "V1617d-familiengericht-ersetzt" "Das zuständige Familiengericht ersetzt die konkret erforderliche Einwilligung vor dem Wirkungszeitpunkt im Kindeswohl."
    {minor with otherParent.consent := approvedByCourt},
  minorCase "V1617d-gerichtlicher-ersatz-kindeswohl-offen" "Ein behaupteter Ersatzbeschluss braucht einen expliziten auf genau diese Entscheidung bezogenen Kindeswohlbefund."
    {minor with otherParent.consent := .replacedByCourt (event "Gerichtliche Entscheidung mit offener Rechtsbeurteilung" 325) .yes .unknown},
  adultCase "V1617d-volljaehrig-anschluss-mit-elternzustimmung" "Das volljährige Kind erklärt den Beitritt zum wieder angenommenen Namen. Der Elternteil stimmt zu." childAdult,
  adultCase "V1617d-volljaehrig-eigener-doppelname" "Im einschlägigen Fall werden frühere und wieder angenommene Namen zu einem individuell zulässigen Doppelnamen verbunden."
    {childAdult with choice := .doubleName ⟨"Gruber-Feld",["Gruber","Feld"]⟩ .yes},
  adultCase "V1617d-abweichende-wiedergabe-der-namensglieder" "Die belegten Namensglieder passen zur Wahl. Die angegebene Schreibweise enthält keines dieser Glieder."
    inconsistentCompound,
  adultCase "V1617d-volljaehrig-zustimmung-fehlt" "Der wiederannehmende Elternteil erteilt die notwendige Einwilligung ausdrücklich nicht."
    {childAdult with parentPermission := .affirmativelyMissing .yes},
  adultCase "V1617d-eigener-ehename-anschluss" "Die gesonderte öffentlich beglaubigte Erklärung des eigenen Ehegatten ist nachgewiesen."
    childAdult (some (scopeSpouse (parentConsent "R. Winter" 345 347))),
  adultCase "V1617d-eigener-ehename-kein-anschluss" "Der Geburtsname ändert sich, während der Ehegatte den Anschluss an diese bestimmte Änderung nicht erklärt hat."
    childAdult (some (scopeSpouse (.affirmativelyMissing .yes))),
  adultCase "V1617d-oeffentliche-beglaubigung-offen" "Die konkrete Erklärung und Elternzustimmung liegen vor. Der Beleg der öffentlichen Beglaubigung fehlt."
    {childAdult with filed.publiclyAuthenticated := none}
]⟩

end GermanLegalLean.BGB.ChildReacquiredSurnamesCases
