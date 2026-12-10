import GermanLegalLean.Statutes.BGB.AdultBirthNames
import GermanLegalLean.Statutes.BGB.ChildTraditionCases

namespace GermanLegalLean.BGB.AdultBirthNameCases

open AdultBirthNames ChildNameBasis ChildNameChanges ChildNameTraditions
open ChildBirthNameCases.Fixtures
open Obligations (Datum)

def adult : AdultNameContext := ⟨"Sina",260,160,.found 26,.yes⟩
def choiceAct : NameDeclaration := filing "Erwachsene Neubestimmung" 160 161 ["Sina"]
def earlyAcquisition : SingleUse := ⟨event "Geburtsnamenerwerb von Sina" 10,.yes,.yes,.no⟩
def shortened : Redetermination :=
  ⟨choiceAct,recorded "Sina" 160 neName,earlyAcquisition,.shorten (.subset (plain "Abel") .yes)⟩

def basisAtBirth : ParentNameSource :=
  ⟨ctx,"Nele","Joris",ctx.birth,.yes,.yes,ne 10,jo 10,
    .consent (filing "Joris stimmt eigener Namenseinbringung zu" 154 155 ["Joris"]) .yes,none⟩

def selected (basis : ParentNameSource := basisAtBirth) : Redetermination :=
  {shortened with choice := .useOtherParent basis .whole}
def compound (without : Evidence) : Redetermination :=
  {shortened with choice := .combineWithOtherParent basisAtBirth "Abel" "Meyer" false without}

private def longer : Redetermination :=
  {shortened with
    currentBirthName := recorded "Sina" 160 ⟨"Winter Abel Stein",["Winter","Abel","Stein"]⟩
    choice := .shorten (.subset neName .yes)}

private def selectedPart : Redetermination :=
  {shortened with choice := .useOtherParent basisAtBirth (.subset (plain "Bach") .yes)}

private def adoption : ParentNameSource :=
  {basisAtBirth with
    legalReference := event "Wirksame Annahme von Sina als Kind" 44
    usedName := ne 44
    alternativeName := recorded "Joris" 44 (plain "Jensen")}

private def disputedReference : ParentNameSource :=
  {adoption with legalReference := event ctx.birth.name 44}

private def independentChange : NonmaritalNameChange :=
  ⟨"Joris",jo 10,event "Wirksame Namensänderung von Joris außerhalb der Ehe" 97,.yes,.yes⟩

private def changedParent (change := independentChange) : ParentNameSource :=
  {basisAtBirth with
    alternativeName := recorded "Joris" 97 (plain "Lund")
    changedSinceReference := some change}

private def withoutConsent : ParentNameSource := {basisAtBirth with approval := .affirmativelyMissing .yes}

private def unrelatedConsent : ParentNameSource :=
  {basisAtBirth with approval := .consent (filing "Zustimmung der anderen Person" 154 155 ["Nele"]) .yes}

private def parentDied (t : Tick) : ParentNameSource :=
  {basisAtBirth with approval := .deceased "Joris" (event "Tod von Joris" t) .unknown}

private def appended : Redetermination :=
  {shortened with choice := .combineWithOtherParent basisAtBirth "Abel" "Meyer" true .yes}

private def invalidCompound : Redetermination :=
  {shortened with choice := .combineWithOtherParent basisAtBirth "Winter Abel" "Meyer" true .yes}

private def historical : HistoricalNames := ⟨ctx,ctx.birth,.yes⟩

private def friesAfterJoris : Patronymic := ⟨"Joris","Joris",10,.yes,"Jorissen",.yes⟩
private def friesAfterNele : Patronymic := ⟨"Nele","Nele",10,.yes,"Nelesen",.yes⟩

private def relative : RelativeName :=
  let oldestName := recorded "Asta" 10 ⟨"Nielsen Lund",["Nielsen","Lund"]⟩
  ⟨"Asta",oldestName,.found 10,.yes,.consent (filing "Einwilligung der nahen Angehörigen Asta" 152 153 ["Asta"]) .yes⟩

private def danishChoice : NewTraditionalChoice := .danish relative (ne 10) "Nielsen" "Abel"

private def originalWay (route : OriginalNaming) : PriorNaming :=
  ⟨"Sina",earlyAcquisition.acquisition,.found route⟩

private def existingFrisian : ExistingTraditionalName :=
  ⟨{shortened with currentBirthName := recorded "Sina" 160 ⟨"Abel Jorissen",["Abel","Jorissen"]⟩},
    .frisian,.yes,originalWay (.traditional .frisian),.yes⟩

private def existingDanish : ExistingTraditionalName :=
  ⟨{shortened with currentBirthName := recorded "Sina" 160 ⟨"Nielsen Abel",["Nielsen","Abel"]⟩},
    .danish,.yes,originalWay (.traditional .danish),.yes⟩

private def newFrisian : NewTraditionalName :=
  ⟨choiceAct,recorded "Sina" 160 neName,earlyAcquisition,originalWay .other,historical,
    .frisian friesAfterJoris none,.yes⟩

private def newDanish : NewTraditionalName := {newFrisian with choice := danishChoice}

private def newFrisianDouble : NewTraditionalName :=
  {newFrisian with choice := .frisian friesAfterJoris (some (ne 10,"Abel",false))}

private def previouslyTraditional : NewTraditionalName :=
  {newFrisian with earlierName := originalWay (.traditional .frisian)}

private def invalidDanishOrder : NewTraditionalName :=
  {newDanish with choice := .danish relative (ne 10) "Abel" "Nielsen"}

private def permissionFromNele : ParentPermission :=
  .consent (filing "Nele stimmt der Neubestimmung aus ihrer Linie zu" 154 155 ["Nele"]) .yes

private def switchPatronymic : TraditionalReplacement :=
  ⟨choiceAct,earlyAcquisition,originalWay (.traditional .frisian),.frisian,.yes,
    recorded "Sina" 160 (plain "Jorissen"),historical,"Joris","Nele",permissionFromNele,
    .replacePatronymic friesAfterJoris friesAfterNele⟩

private def switchDouble : TraditionalReplacement :=
  {switchPatronymic with
    earlierName := originalWay (.traditional .danish)
    chosenTradition := .danish
    currentBirthName := recorded "Sina" 160 ⟨"Jensen Meyer",["Jensen","Meyer"]⟩
    replacement := .replaceTwoComponents danishChoice .yes .yes}

private def noProvenNewLine : TraditionalReplacement :=
  {switchDouble with replacement := .replaceTwoComponents danishChoice .yes .unknown}

private def firstAdultName : AdultBirthChoice := .ordinary shortened

private def effect : AdultNameEffect :=
  ⟨choiceAct.act.name,event "Wirksame Neubestimmung von Sina" 163,.yes⟩

private def laterParentChange : ParentalNameChange :=
  let changed := event "Spätere eigenständige Änderung von Neles Namen" 210
  let joins : NameDeclaration := filing "Sina schließt sich Neles späterer Änderung an" 215 216 ["Sina"]
  ⟨household,changed,"Nele",recorded "Sina" 195 (plain "Abel"),recorded "Nele" 210 (plain "Wiese"),
    .yes,.otherChangeOfParentName .yes .yes,
    ⟨household,changed.name,210,some joins,.found 26,.no,.unknown,.yes,.found 26⟩⟩

private def laterMarriedName : ChildsMarriedName :=
  let marriage : MarriedNames.CurrentMarriage := ⟨⟨⟨"Ehe von Sina und Piet","Sina","Piet"⟩,125,260,.yes,.yes⟩,174,.yes⟩
  ⟨"Piet",marriage,recorded "Sina" 159 neName,recorded "Piet" 159 neName,.yes,
    effect.change,recorded "Sina" 163 (plain "Abel"),
    .consent (filing "Piet schließt sich der Änderung des Geburtsnamens an" 174 175 ["Piet"]) .yes⟩

private def differentNameEvent : ChildsMarriedName :=
  {laterMarriedName with nameChange := event "Anderes namensgleiches Ereignis" 163}

private def differentFormerMarriageName : ChildsMarriedName :=
  {laterMarriedName with
    formerBirthName := recorded "Sina" 159 (plain "Schulz")
    formerSpousesName := recorded "Piet" 159 (plain "Schulz")}

private def disputedFormerMarriageName : ChildsMarriedName :=
  {differentFormerMarriageName with formerBirthName.atTime := 160,formerSpousesName.atTime := 160}

private def hyphen (change : HyphenChange) : AdultHyphenChoice :=
  let display := if change == .remove then "Winter-Abel" else "Winter Abel"
  ⟨choiceAct,recorded "Sina" 160 ⟨display,["Winter","Abel"]⟩,.personal .no,.no,change⟩

private def jointHyphen : AdultHyphenChoice :=
  let jointMarriage : MarriedNames.CurrentMarriage :=
    {laterMarriedName.marriage with atTime := 160}
  {hyphen .add with
    statement := filing "Gemeinsame Änderung des Bindestrichs" 160 161 ["Sina","Piet"]
    useOfName := .commonMarriedName jointMarriage .yes}

private def notJoint : AdultHyphenChoice := {jointHyphen with statement := choiceAct}
private def jointWithoutForm : AdultHyphenChoice :=
  {jointHyphen with statement := filing "Nur mündlich gemeinsame Namenserklärung" 160 161 ["Sina","Piet"] false}

private def openResult (guard : Guard) : Bool :=
  !guard.established && !guard.established false

theorem a_proved_adult_can_select_a_proper_subset_once :
    isName (shortened.name adult) "Abel" = true ∧
    isName (longer.name adult) "Winter Abel" = true ∧
    ({shortened with choice := .shorten .whole}.qualification adult).established false = true ∧
    (shortened.qualification {adult with legallyCompletedYears := .found 17}).established false = true ∧
    openResult (shortened.qualification {adult with ageAssessedAt := 166}) = true ∧
    ({shortened with history.acquiredAsMinor := .no}.qualification adult).established false = true ∧
    ({shortened with history.previousExerciseOfThisRight := .yes}.qualification adult).established false = true ∧
    openResult ({shortened with history.previousExerciseOfThisRight := .unknown}.qualification adult) = true := by decide +kernel

theorem the_replacement_uses_the_exact_historical_parent_names :
    isName ((selected).name adult) "Meyer Bach" = true ∧
    isName (selectedPart.name adult) "Bach" = true ∧
    isName ((selected adoption).name adult) "Jensen" = true ∧
    ((selected {adoption with dateIsRelevantBirthOrAdoption := .no}).qualification adult).established false = true ∧
    openResult ((selected disputedReference).qualification adult) = true ∧
    disputedName ((selected disputedReference).name adult) = true ∧
    isName ((selected (changedParent)).name adult) "Lund" = true ∧
    ((selected (changedParent {independentChange with legallyOperativeIndependentOfMarriage := .no})).qualification adult).established false = true ∧
    openResult ((selected (changedParent {independentChange with stillOperativeAtChoice := .unknown})).qualification adult) = true := by
  decide +kernel

theorem parental_permission_and_combination_keep_their_own_conditions :
    ((selected withoutConsent).qualification adult).established false = true ∧
    ((selected unrelatedConsent).qualification adult).established false = true ∧
    isName ((selected (parentDied 145)).name adult) "Meyer Bach" = true ∧
    ((selected (parentDied 165)).qualification adult).established false = true ∧
    isName ((compound .no).name adult) "Meyer-Abel" = true ∧
    isName (appended.name adult) "Abel Meyer" = true ∧
    (invalidCompound.qualification adult).established false = true ∧
    openResult ((compound .unknown).qualification adult) = true := by decide +kernel

theorem traditions_separate_proved_earlier_routes_and_new_choices :
    isName (existingFrisian.name adult) "Abel" = true ∧
    isName (existingDanish.name adult) "Abel" = true ∧
    isName (newFrisian.name adult) "Jorissen" = true ∧
    isName (newFrisianDouble.name adult) "Abel Jorissen" = true ∧
    isName (newDanish.name adult) "Nielsen Abel" = true ∧
    (previouslyTraditional.qualification adult).established false = true ∧
    (invalidDanishOrder.qualification adult).established false = true ∧
    openResult ({newDanish with membership := .unknown}.qualification adult) = true := by decide +kernel

theorem a_traditional_replacement_identifies_both_parental_lines :
    isName (switchPatronymic.name adult) "Nelesen" = true ∧
    ({switchPatronymic with nextLineParent := "Joris"}.qualification adult).established false = true ∧
    isName (switchDouble.name adult) "Nielsen Abel" = true ∧
    openResult (noProvenNewLine.qualification adult) = true := by decide +kernel

theorem later_parental_and_marital_effects_depend_on_the_specific_adult_choice :
    (appliesToAdultParentalChange laterParentChange ctx adult firstAdultName effect).established = true ∧
    (appliesToAdultParentalChange {laterParentChange with kind := .otherChangeOfParentName .yes .no}
      ctx adult firstAdultName effect).established false = true ∧
    (appliesToAdultMarriedName laterMarriedName ctx adult firstAdultName effect).established = true ∧
    (appliesToAdultMarriedName differentNameEvent ctx adult firstAdultName effect).established false = true ∧
    (appliesToAdultMarriedName differentFormerMarriageName ctx adult firstAdultName effect).established false = true ∧
    ((appliesToAdultMarriedName disputedFormerMarriageName ctx adult firstAdultName effect).gaps.any
      (·.evidence == .disputed)) = true ∧
    openResult (appliesToAdultMarriedName {laterMarriedName with spouseAssented := .unknown}
      ctx adult firstAdultName effect) = true := by decide +kernel

theorem each_hyphen_direction_requires_the_matching_name_and_proved_public_form :
    isName ((hyphen .remove).name adult) "Winter Abel" = true ∧
    isName ((hyphen .add).name adult) "Winter-Abel" = true ∧
    ({(hyphen .add) with existing := (hyphen .remove).existing}.qualification adult).established false = true ∧
    ({(hyphen .add) with fallsUnderTraditionalException := .yes}.qualification adult).established false = true ∧
    isName (jointHyphen.name adult) "Winter-Abel" = true ∧
    (notJoint.qualification adult).established false = true ∧
    openResult (jointWithoutForm.qualification adult) = true ∧
    openResult ({shortened with statement.publiclyAuthenticated := none}.qualification adult) = true ∧
    ({newFrisian with statement.officeCompetentAndReceiptEffective := .no}.qualification adult).established false = true := by
  decide +kernel

private def packageId := "adult-birth-name-redetermination"

private def surname (value : Datum AdoptionStatusAndName.RecordedFamilyName) : String :=
  match value with
  | .found name => "Sina führt als Geburtsnamen " ++ name.display
  | _ => "Die konkret beantragte Namensbestimmung kann wirksam werden"

private def results (id description : String) (findings : List (Branch String)) : PackageCase :=
  row packageId id description adult.assessedAt findings

private def ordinary (r : Redetermination) (sources : List String) (review := adult) : Branch String :=
  finding "adult-birth-name" review.person (surname (r.name review)) sources
    (r.qualification review) r.statement.received.atTime

private def ordinaryCase (id description : String) (r : Redetermination) (sources : List String)
    (review := adult) : PackageCase :=
  results id description [ordinary r sources review]

private def existingResult (id : String) (file : ExistingTraditionalName) : Branch String :=
  finding id adult.person (surname (file.name adult)) [existingTraditionSource]
    (file.qualification adult) file.redetermination.statement.received.atTime

private def newResult (id : String) (file : NewTraditionalName) : Branch String :=
  finding id adult.person (surname (file.name adult)) [newTraditionSource,referenceSource,filingSource]
    (file.qualification adult) file.statement.received.atTime

private def switchResult (id : String) (file : TraditionalReplacement) : Branch String :=
  finding id adult.person (surname (file.name adult)) [existingTraditionSource,parentalConsentSource,referenceSource]
    (file.qualification adult) file.statement.received.atTime

private def spouseResult (id : String) (file : ChildsMarriedName) : Branch String :=
  finding id adult.person "Der gewählte Geburtsname erstreckt sich auf den gemeinsamen Ehenamen"
    [subsequentNameSource] (appliesToAdultMarriedName file ctx adult firstAdultName effect) file.marriage.atTime

private def parentalResult (id : String) (file : ParentalNameChange) : Branch String :=
  finding id adult.person "Die spätere Änderung des Elternnamens erstreckt sich auf Sinas Geburtsnamen"
    [subsequentNameSource] (appliesToAdultParentalChange file ctx adult firstAdultName effect) file.change.atTime

private def hyphenResult (id : String) (file : AdultHyphenChoice) (sources : List String) : Branch String :=
  let outcome := match file.name adult with
    | .found name => "Die neue Schreibweise des Doppelnamens lautet " ++ name.display
    | _ => "Die beantragte Schreibweise des Doppelnamens wird wirksam"
  finding id adult.person outcome sources (file.qualification adult) file.statement.received.atTime

private def general := [onceSource,shortenSource,filingSource]
private def otherSources := [replaceSource,referenceSource,componentsSource,parentalConsentSource]
private def combinationSources := [attachSource,componentsSource,parentalConsentSource,referenceSource]

def cases : List PackageCase := [
  ordinaryCase "retain-one-component" "Sina wählt erstmals als Erwachsene nur Abel aus ihrem mehrteiligen Geburtsnamen" shortened general,
  ordinaryCase "retain-two-of-three" "Aus Winter Abel Stein bleiben Winter und Abel" longer general,
  ordinaryCase "minor-when-declared" "Bei Abgabe war Sina erst siebzehn Jahre alt" shortened general
    {adult with legallyCompletedYears := .found 17},
  ordinaryCase "later-age-record" "Der Altersnachweis betrifft erst einen späteren Tag" shortened general
    {adult with ageAssessedAt := 166},
  ordinaryCase "current-name-acquired-as-adult" "Der zur Wahl gestellte Geburtsname wurde erst als Erwachsene erworben"
    {shortened with history.acquiredAsMinor := .no} general,
  ordinaryCase "already-exercised" "Dasselbe Recht wurde bereits wirksam ausgeübt"
    {shortened with history.previousExerciseOfThisRight := .yes} general,
  ordinaryCase "uncertain-prior-exercise" "Ob bereits eine wirksame Neubestimmung vorliegt, ist offen"
    {shortened with history.previousExerciseOfThisRight := .unknown} general,
  ordinaryCase "other-parent-at-birth" "Zur Geburt trug der andere Elternteil Meyer Bach" (selected) otherSources,
  ordinaryCase "one-component-of-other-parent" "Aus Meyer Bach wird nur Bach gewählt" selectedPart otherSources,
  ordinaryCase "other-parent-at-adoption" "Maßgeblich ist die konkret belegte Annahme als Kind" (selected adoption) otherSources,
  ordinaryCase "wrong-historical-date" "Der behauptete Stichtag war rechtlich weder die maßgebliche Geburt noch die Annahme"
    (selected {adoption with dateIsRelevantBirthOrAdoption := .no}) otherSources,
  ordinaryCase "same-birth-event-with-inconsistent-dates" "Dasselbe Geburtsereignis ist zu zwei widersprüchlichen Zeitmarken belegt"
    (selected disputedReference) otherSources,
  ordinaryCase "later-independent-parent-name" "Der andere Elternname wurde außerhalb einer Eheschließung wirksam zu Lund"
    (selected (changedParent)) (otherSources ++ [subsequentNameSource]),
  ordinaryCase "later-parent-name-from-marriage" "Der spätere Elternname wurde durch Eheschließung erworben"
    (selected (changedParent {independentChange with legallyOperativeIndependentOfMarriage := .no}))
    (otherSources ++ [subsequentNameSource]),
  results "no-effective-parent-consent" "Zustimmung fehlt oder stammt vom anderen als dem namensgebenden Elternteil" [
    ordinary (selected withoutConsent) otherSources,
    {ordinary (selected unrelatedConsent) otherSources with id := "consent-by-wrong-person"}],
  results "death-and-parent-consent" "Der Tod des betreffenden Elternteils vor der Wahl macht seine Einwilligung entbehrlich" [
    ordinary (selected (parentDied 145)) otherSources,
    {ordinary (selected (parentDied 165)) otherSources with id := "later-death-does-not-suffice"}],
  ordinaryCase "combine-with-default-hyphen" "Meyer und Abel werden durch einen Bindestrich verbunden"
    (compound .no) combinationSources,
  ordinaryCase "reordered-combination-without-hyphen" "Sina wählt die Reihenfolge Abel Meyer ausdrücklich ohne Bindestrich"
    appended combinationSources,
  results "combination-component-and-separator" "Mehrere Teile eines Elternnamens sind unzulässig. Die beantragte Trennung kann offen sein" [
    ordinary invalidCompound combinationSources,
    {ordinary (compound .unknown) combinationSources with id := "separator-unproved"}],
  results "existing-traditional-name" "Ein nach friesischer oder dänischer Tradition erworbener Doppelname wird entsprechend verkürzt" [
    existingResult "previous-frisian-name" existingFrisian,existingResult "previous-danish-name" existingDanish],
  results "new-frisian-choice" "Erstmalige Wahl eines friesischen Namens oder Doppelnamens aus belegten Namen" [
    newResult "single-frisian-name" newFrisian,newResult "double-frisian-name" newFrisianDouble,
    newResult "already-traditional-acquisition" previouslyTraditional],
  results "new-danish-choice" "Bei der erstmaligen dänischen Wahl steht der Name der nahen Angehörigen zuerst" [
    newResult "danish-relative-first" newDanish,newResult "reversed-roles" invalidDanishOrder],
  results "switch-frisian-patronymic" "Die frühere friesische Ableitung wird durch die Ableitung aus der anderen Elternlinie ersetzt" [
    switchResult "replacement-by-other-line" switchPatronymic,
    switchResult "same-line" {switchPatronymic with nextLineParent := "Joris"}],
  results "switch-two-traditional-components" "Beide Teile werden bei belegtem Wechsel zur anderen Elternlinie ersetzt" [
    switchResult "traditional-double-replacement" switchDouble,
    switchResult "new-line-unknown" noProvenNewLine],
  results "later-parental-effect" "Eine spätere Änderung des Elternnamens wird entsprechend ihrem Rechtsgrund geprüft" [
    parentalResult "nonmarital-parent-change" laterParentChange,
    parentalResult "parent-name-acquired-by-marriage" {laterParentChange with kind := .otherChangeOfParentName .yes .no}],
  results "married-name-and-actual-effect" "Der Ehegattenanschluss gehört zur tatsächlich wirksamen Neubestimmung" [
    spouseResult "actual-joinder" laterMarriedName,spouseResult "same-name-other-event" differentNameEvent,
    spouseResult "unproved-spousal-joinder" {laterMarriedName with spouseAssented := .unknown}],
  results "marital-extension-has-different-former-birth-name" "Die Ehewirkung setzt an einem anderen als dem bisher geführten Geburtsnamen an" [
    spouseResult "unrelated-former-birth-name" differentFormerMarriageName,
    spouseResult "two-conflicting-names-at-the-same-time" disputedFormerMarriageName],
  results "personal-hyphen-changes" "Ein Bindestrich wird aus dem persönlichen Doppelnamen entfernt oder in ihn eingefügt" [
    hyphenResult "remove-present-hyphen" (hyphen .remove) [removeHyphenSource,filingSource],
    hyphenResult "add-absent-hyphen" (hyphen .add) [addHyphenSource,filingSource],
    hyphenResult "add-existing-hyphen" {(hyphen .add) with existing := (hyphen .remove).existing} [addHyphenSource],
    hyphenResult "traditional-name-exception" {(hyphen .add) with fallsUnderTraditionalException := .yes} [addHyphenSource]],
  results "common-married-name-requires-both" "Beide Ehegatten ändern die Schreibweise gemeinsam. Eine Erklärung nur von Sina genügt nicht" [
    hyphenResult "jointly-declared" jointHyphen [spousesSource,addHyphenSource,filingSource],
    hyphenResult "one-spouse-alone" notJoint [spousesSource]],
  results "registry-and-public-form" "Die Beglaubigung und der wirksame Zugang beim zuständigen Standesamt werden gesondert geprüft" [
    hyphenResult "joint-without-proved-form" jointWithoutForm [spousesSource,filingSource],
    ordinary {shortened with statement.publiclyAuthenticated := none} [filingSource],
    newResult "wrong-registry" {newFrisian with statement.officeCompetentAndReceiptEffective := .no}]
]

def package : Package := ⟨packageId,"Neubestimmung des Geburtsnamens durch Volljährige",cases⟩

end GermanLegalLean.BGB.AdultBirthNameCases
