import GermanLegalLean.Statutes.BGB.ChildBirthNameCases

namespace GermanLegalLean.BGB.ChildNameChangeCases

open ChildNameBasis ChildBirthNames ChildNameChanges
open ChildBirthNameCases (bothChoose younger)
open ChildBirthNameCases.Fixtures

def original : SoleBirthName := ⟨"Nele",sole 10,ne 10,.noName household 10 .yes⟩

def shorteningAt (t : Tick) (hasForm : Bool) (age : Nat) : SoleShortening :=
  let d := filing "Namensverkürzung" t (t+1) ["Nele"] hasForm
  ⟨"Nele",ne 10,recorded "Sina" t neName,sole t,d,.subset (plain "Abel") .yes,registered,young d age⟩

def beforeRegistration : SoleShortening := shorteningAt 16 false 0
def afterRegistration : SoleShortening := shorteningAt 44 true 4

def grant : SoleGrant :=
  let d := filing "Erteilung des Namens des anderen Elternteils" 64 66 ["Nele"]
  ⟨.shortened original afterRegistration,"Joris",recorded "Sina" 64 (plain "Abel"),sole 64,d,
    .wholeOrSubset (jo 64) .whole,young d,
    .consent (filing "Zustimmung Joris zur Erteilung" 60 61 ["Joris"]) .yes⟩

def freeDouble : SoleGrant :=
  {grant with selection := .combined (ne 64) (jo 64) "Winter" "Meyer" false .yes}

def grantWithDeath : SoleGrant :=
  {grant with otherConsent := .deceased "Joris" (event "Tod von Joris" 57) .unknown}

theorem sole_custody_uses_birth_name_before_any_separate_reduction :
    isName (original.name ctx) "Winter Abel" = true ∧
    ({original with birthCustody := joint 10}.scope ctx).established false = true ∧
    unknownName ({original with parentNameAtBirth := ne 12}.name ctx) = true ∧
    isName (beforeRegistration.name original ctx) "Abel" = true ∧
    isName (afterRegistration.name original ctx) "Abel" = true ∧
    unknownName ((shorteningAt 44 false 4).name original ctx) = true ∧
    unknownName ((shorteningAt 44 true 5).name original ctx) = true := by decide +kernel

theorem the_correct_parents_consent_or_prior_death_and_the_childs_separate_interest_are_required :
    isName (grant.name ctx) "Meyer Bach" = true ∧
    isName (freeDouble.name ctx) "Meyer Winter" = true ∧
    isName (grantWithDeath.name ctx) "Meyer Bach" = true ∧
    ({grantWithDeath with otherConsent := .deceased "Joris" (event "Späterer Tod" 68) .unknown}.valid ctx).established false = true ∧
    ({grant with otherConsent := .affirmativelyMissing .yes}.valid ctx).established false = true ∧
    unknownName ({grant with otherConsent := .unknown}.name ctx) = true ∧
    isName ({grant with child := personJoins grant.declaration 5 ["Nele"]}.name ctx) "Meyer Bach" = true ∧
    unknownName ({grant with child := young grant.declaration 5}.name ctx) = true := by decide +kernel

def afterJoint : LaterJointCustody :=
  let selection := bothChoose (.wholeOrSubset (jo 164) (.subset (plain "Bach") .yes)) 164
  ⟨recorded "Sina" 130 (plain "Abel"),.yes,event "Erstmalige Begründung gemeinsamer Sorge" 155,.unknown,.yes,
    selection,personJoins selection.declaration 6 ["Nele"]⟩

theorem later_joint_custody_opens_a_separate_name_choice_without_reusing_the_birth_deadline :
    (afterJoint.choice.applies ctx).established false = true ∧
    (afterJoint.choice.sharedRequirements ctx).established = true ∧
    isName (afterJoint.name ctx) "Bach" = true ∧
    isName (afterJoint.siblingName ctx younger) "Bach" = true ∧
    ({afterJoint with priorNameIsBirthName := .no}.valid ctx).established false = true ∧
    ({afterJoint with jointlyEstablished := event "Erst nach der Wahl" 166}.valid ctx).established false = true ∧
    unknownName ({afterJoint with child := young afterJoint.choice.declaration 6}.name ctx) = true := by decide +kernel

def correction : PaternityCorrection :=
  let d := filing "Öffentlicher Antrag nach Rechtskraft" 91 92 ["Joris"]
  ⟨"Nele",.yes,ne 10,"Joris",recorded "Sina" 80 joName,.yes,event "Rechtskräftig: Joris ist nicht der Vater" 86,
    .yes,d,.unknown,.found 4,.byMan⟩

def childCorrection : PaternityCorrection :=
  {correction with
    request := filing "Eigener Antrag des beschränkt geschäftsfähigen Kindes" 91 92 ["Sina"],
    ageAtRequest := .found 14,applicant := .byChild none .yes .yes .yes}

def shortenCorrectedName : SoleShortening := shorteningAt 95 true 4

theorem only_the_applicant_at_the_relevant_age_can_request_the_mothers_birth_time_name :
    isName (correction.name ctx) "Winter Abel" = true ∧
    isName (childCorrection.name ctx) "Winter Abel" = true ∧
    ({correction with ageAtRequest := .found 5}.valid ctx).established false = true ∧
    ({correction with finalDecision := event "Rechtskraft erst nach Antrag" 94}.valid ctx).established false = true ∧
    ({correction with derivedFromHisFamilyName := .no}.valid ctx).established false = true ∧
    ({childCorrection with applicant := .byChild none .yes .yes .no}.valid ctx).established false = true ∧
    unknownName ({correction with request.publiclyAuthenticated := none}.name ctx) = true ∧
    isName (correction.maternalShortening shortenCorrectedName ctx) "Abel" = true := by decide +kernel

def parentalChange : ParentalNameChange :=
  ⟨household,event "Erst wirksamer Ehename beider Eltern" 210,"Nele",recorded "Sina" 195 (plain "Abel"),
    recorded "Nele" 210 (plain "Wiese"),.yes,.subsequentlyCommonName .yes,
    ⟨household,"Erst wirksamer Ehename beider Eltern",210,none,.found 4,.unknown,.unknown,.unknown,.unknown⟩⟩

def childConsent : ChildParticipation :=
  {parentalChange.child with
    completedYearsDetermined := .found 13,completedYearsAtChildAct := .found 14,
    action := some (filing "Kind erklärt Anschluss nach dem Geburtstag" 222 223 ["Sina"]),
    limitedTransactionalCapacity := .yes,assentByLegalRepresentative := .yes,actualChildConsentOrJoinder := .yes}

def withChildConsent : ParentalNameChange := {parentalChange with child := childConsent}

theorem the_five_year_trigger_and_the_fourteen_year_child_act_have_distinct_dates :
    isName (parentalChange.name ctx) "Wiese" = true ∧
    unknownName ({parentalChange with child.completedYearsDetermined := .found 5}.name ctx) = true ∧
    isName (withChildConsent.name ctx) "Wiese" = true ∧
    ({withChildConsent with child.action := some (filing "Stattdessen nur Nele" 222 223 ["Nele"])}.applies ctx).established false = true ∧
    ({withChildConsent with child.assentByLegalRepresentative := .no}.applies ctx).established false = true ∧
    disputedName ({withChildConsent with child.completedYearsDetermined := .found 14,child.completedYearsAtChildAct := .found 13}.name ctx) = true ∧
    unknownName ({withChildConsent with child.completedYearsAtChildAct := .unknown}.name ctx) = true ∧
    unknownName ({withChildConsent with child.action := some (filing "Ohne Form" 222 223 ["Sina"] false)}.name ctx) = true := by decide +kernel

def adaptSpouse : ChildsMarriedName :=
  let marriage : MarriedNames.CurrentMarriage := ⟨⟨⟨"Ehe Sina und Piet","Sina","Piet"⟩,87,260,.yes,.yes⟩,230,.yes⟩
  ⟨"Piet",marriage,recorded "Sina" 201 (plain "Abel"),recorded "Piet" 201 (plain "Abel"),.yes,
    event "Geänderter Geburtsname wurde wirksam" 223,recorded "Sina" 223 (plain "Wiese"),
    .consent (filing "Förmlicher Anschluss des Ehegatten Piet" 230 231 ["Piet"]) .yes⟩

theorem changing_an_actual_parental_name_and_changing_the_spouses_married_name_are_distinct :
    isName ({withChildConsent with kind := .changedCommonName .yes}.name ctx) "Wiese" = true ∧
    ({withChildConsent with kind := .changedCommonName .no}.applies ctx).established false = true ∧
    isName ({withChildConsent with kind := .otherChangeOfParentName .yes .yes}.name ctx) "Wiese" = true ∧
    ({withChildConsent with kind := .otherChangeOfParentName .yes .no}.applies ctx).established false = true ∧
    (adaptSpouse.extends ctx).established = true ∧
    ({adaptSpouse with spouseAssented := .affirmativelyMissing .yes}.extends ctx).established false = true ∧
    ({adaptSpouse with spouseAssented := .consent (filing "Andere Person" 230 231 ["Tamo"]) .yes}.extends ctx).established false = true := by decide +kernel

private def packageId := "changed-child-birth-names"
private def completedAt (participation : ChildParticipation) (main : Tick) : Tick :=
  match participation.action with
  | some declaration => max main declaration.received.atTime
  | none => main
private def originalRow (id description : String) (o : SoleBirthName) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "sole-custody-name-at-birth" household.child o.parentNameAtBirth.name.display
    [soleBirthSource] (o.scope ctx) ctx.birth.atTime]
private def shorteningRow (id description : String) (o : SoleShortening) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "sole-custodian-shortens" household.child (o.selection.name o.previousNameOfParent.name).display
    [reductionSource,soleConsentSource,soleFormSource,soleChildFormSource] (o.valid original ctx) (completedAt o.child o.statement.received.atTime)]
private def grantRow (id description : String) (g : SoleGrant) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "sole-custodian-grants" household.child
    (match g.name ctx with | .found n => n.display | _ => "Erteilung des gewählten Namens")
    [grantSource,grantComponentsSource,soleConsentSource,soleFormSource,soleChildFormSource] (g.valid ctx) (completedAt g.child g.declaration.received.atTime)]
private def jointRow (id description : String) (j : LaterJointCustody) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "later-joint-parents-choose" household.child
    (match j.name ctx with | .found n => n.display | _ => "Neubestimmung infolge späterer gemeinsamer Sorge")
    [laterCustodySource,laterAssentSource,laterRulesSource] (j.valid ctx) (completedAt j.child j.choice.declaration.received.atTime)]
private def correctionRow (id description : String) (c : PaternityCorrection) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "birth-name-after-paternity-decision" household.child c.maternalNameAtBirth.name.display
    [nonFatherSource,nonFatherFilingSource,nonFatherChildSource] (c.valid ctx) c.request.received.atTime]
private def maternalRow (id description : String) (c : PaternityCorrection) (s : SoleShortening) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "maternal-name-shortening" household.child (s.selection.name s.previousNameOfParent.name).display
    [maternalSubsetSource] (c.mayShortenMaternalName s ctx) s.statement.received.atTime]
private def parentalRow (id description : String) (p : ParentalNameChange) : PackageCase :=
  let grounds := match p.kind with
    | .changedCommonName .. => [changedMarriedSource]
    | .otherChangeOfParentName .. => [changedOtherSource]
    | _ => [laterMarriedSource]
  row packageId id description ctx.assessedAt [finding "a-parents-new-name" household.child p.newParentName.name.display
    (grounds ++ [ownChildSource,childRegistrySource]) (p.applies ctx) (completedAt p.child p.change.atTime)]
private def spouseRow (id description : String) (s : ChildsMarriedName) : PackageCase :=
  let atTime := match s.spouseAssented with | .consent statement _ => statement.received.atTime | _ => s.marriage.atTime
  row packageId id description ctx.assessedAt [finding "spouses-joinder" household.child s.resultingBirthName.name.display
    [childSpouseSource,childSpouseFormSource] (s.extends ctx) atTime]

def cases : List PackageCase := [
  originalRow "sole-name-at-birth" "Nele hat bei Sinas Geburt allein die Sorge. Es besteht kein Ehename. Nele führt damals den Namen Winter Abel." original,
  originalRow "joint-custody-at-birth" "Bei der Geburt ist die elterliche Sorge beider Eltern nachgewiesen." {original with birthCustody := joint 10},
  shorteningRow "shorten-before-record" "Nele reduziert vor der Geburtsbeurkundung den inzwischen geführten Namen Winter Abel auf Abel." beforeRegistration,
  shorteningRow "shorten-authenticated-after-record" "Nach der Geburtsbeurkundung wählt die Alleinsorgeberechtigte den Bestandteil Abel öffentlich beglaubigt. Sina ist vier Jahre alt." afterRegistration,
  shorteningRow "shorten-form-still-open" "Die Verkürzung nach der Geburtsbeurkundung hat in der vorliegenden Akte keinen Beglaubigungsbeleg." (shorteningAt 44 false 4),
  shorteningRow "not-a-component" "Aus dem vorhandenen Namen Winter Abel wird ein fremder Bestandteil ausgewählt." {afterRegistration with selection := .subset (plain "Bach") .yes},
  grantRow "grant-the-other-parents-name" "Die Alleinsorgeberechtigte erteilt nach der wirksamen frühen Verkürzung den Namen Meyer Bach des zustimmenden anderen Elternteils." grant,
  grantRow "grant-double-without-hyphen" "Beide nachgewiesenen Elternnamen liefern je einen Bestandteil. Die Alleinsorgeberechtigte erklärt Meyer Winter ausdrücklich ohne Bindestrich." freeDouble,
  grantRow "prior-death" "Joris ist vor der Namensbestimmung gestorben. Seine Einwilligung wäre andernfalls wegen des eingebrachten Namens erforderlich." grantWithDeath,
  grantRow "later-death" "Der einzige belegte Todeszeitpunkt des anderen Elternteils liegt nach der Erklärung der Alleinsorgeberechtigten." {grantWithDeath with otherConsent := .deceased "Joris" (event "Späterer Tod" 68) .unknown},
  grantRow "missing-other-consent" "Nach vollständiger Prüfung fehlt die notwendige Einwilligung des lebenden Joris." {grant with otherConsent := .affirmativelyMissing .yes},
  grantRow "five-with-child-assent" "Das bereits fünfjährige Kind wirkt durch nachgewiesene zulässige Vertretung an derselben Bestimmung mit." {grant with child := personJoins grant.declaration 5 ["Nele"]},
  grantRow "five-missing-child-assent" "Das bereits fünfjährige Kind hat der Bestimmung nach vollständig geprüfter Akte nicht zugestimmt." {grant with child := {young grant.declaration 5 with actualChildConsentOrJoinder := .no}},
  jointRow "later-joint-custody" "Sina führt bereits Abel. Erst danach entsteht gemeinsame Sorge. Beide Eltern wählen Bach und das sechsjährige Kind schließt sich der Wahl an." afterJoint,
  jointRow "custody-established-after-the-choice" "Die spätere gemeinsame Sorge wird erst nach der erklärten Neubestimmung begründet." {afterJoint with jointlyEstablished := event "Erst nach der Wahl" 166},
  jointRow "child-refused-later-joint-choice" "Das sechsjährige Kind hat die nach späterer gemeinsamer Sorge erklärte Neubestimmung ausdrücklich abgelehnt." {afterJoint with child.actualChildConsentOrJoinder := .no},
  correctionRow "fathers-application-before-five" "Die Nichtvaterschaft von Joris wurde rechtskräftig festgestellt. Sina trägt seinen damaligen Namen. Er stellt den öffentlich beglaubigten Antrag, bevor Sina fünf ist." correction,
  correctionRow "fathers-application-at-five" "Der Mann erklärt denselben Antrag erst nach Vollendung des fünften Lebensjahrs des Kindes." {correction with ageAtRequest := .found 5},
  correctionRow "childs-personal-application" "Das vierzehnjährige beschränkt geschäftsfähige Kind erklärt mit Zustimmung der gesetzlichen Vertretung persönlich und öffentlich beglaubigt den Antrag." childCorrection,
  correctionRow "application-without-representative-approval" "Das vierzehnjährige beschränkt geschäftsfähige Kind beantragt die Namensänderung ohne die erforderliche Zustimmung." {childCorrection with applicant := .byChild none .yes .yes .no},
  correctionRow "decision-not-final-until-after-application" "Beim Antrag ist die Entscheidung über Joris noch nicht rechtskräftig. Die Rechtskraft tritt erst später ein." {correction with finalDecision := event "Rechtskraft erst nach Antrag" 94},
  correctionRow "certificate-for-the-application-open" "Die Beglaubigung des Antrags ist noch nicht nachgewiesen." {correction with request.publiclyAuthenticated := none},
  maternalRow "shorten-mothers-birth-time-name" "Nach der wirksamen Bestimmung des mehrteiligen Namens Winter Abel der Mutter bei der Geburt wird daraus formgültig Abel gewählt." correction shortenCorrectedName,
  maternalRow "foreign-maternal-part" "Nach dem erfolgreichen Antrag wird ein Bestandteil gewählt, der nicht zum belegten Geburtszeitnamen der Mutter gehört." correction {shortenCorrectedName with selection := .subset (plain "Bach") .yes},
  parentalRow "later-married-name-for-four-year-old" "Beide Eltern erhalten nachträglich den gemeinsamen Ehenamen Wiese. Sina ist beim Namensereignis erst vier." parentalChange,
  parentalRow "five-without-joinder" "Bei einem fünfjährigen Kind fehlt der Anschluss an den später bestimmten Ehenamen nachweislich." {parentalChange with child.completedYearsDetermined := .found 5,child.actualChildConsentOrJoinder := .no},
  parentalRow "turning-fourteen-during-the-process" "Sina ist bei der Namensgebung dreizehn und erklärt den Anschluss später persönlich mit vierzehn sowie mit Zustimmung ihrer gesetzlichen Vertretung." withChildConsent,
  parentalRow "representative-cannot-replace-fourteen-year-old" "Das zunächst dreizehnjährige Kind ist bei der späteren Erklärung vierzehn. Allein die Mutter gibt den Anschluss ab." {withChildConsent with child.action := some (filing "Stattdessen nur Nele" 222 223 ["Nele"])},
  parentalRow "contradictory-child-ages" "Laut einer Akte war das Kind beim Elternvorgang bereits vierzehn Jahre alt. Eine andere Akte ordnet der erst späteren Erklärung ein vollendetes Lebensalter von dreizehn zu." {withChildConsent with child.completedYearsDetermined := .found 14,child.completedYearsAtChildAct := .found 13},
  parentalRow "own-child-expressly-refuses" "Die inzwischen vierzehnjährige Person lehnt den Anschluss an den vorgeschlagenen Ehenamen ausdrücklich ab." {withChildConsent with child.actualChildConsentOrJoinder := .no},
  parentalRow "child-acknowledgment-without-authentication" "Die eigene Erklärung des beschränkt geschäftsfähigen Kindes wurde noch nicht durch öffentliche Beglaubigung nachgewiesen." {withChildConsent with child.action := some (filing "Ohne Form" 222 223 ["Sina"] false)},
  parentalRow "actual-previous-married-name" "Der nun geänderte Ehename war nachweislich zuvor zum Geburtsnamen des Kindes geworden." {withChildConsent with kind := .changedCommonName .yes},
  parentalRow "changed-married-name-was-not-the-birth-name" "Der bisherige gemeinsame Ehename der Eltern war nie der Geburtsname des Kindes." {withChildConsent with kind := .changedCommonName .no},
  parentalRow "changed-parent-name-without-marriage" "Sina hatte zunächst den elterlichen Namen nach §§ 1617 bis 1617b. Die Elternperson ändert ihn aus einem anderen Grund als Eheschließung." {withChildConsent with kind := .otherChangeOfParentName .yes .yes},
  parentalRow "wrong-nonmarital-branch" "Die als andere Namensänderung bezeichnete Änderung ist tatsächlich durch Eheschließung eingetreten." {withChildConsent with kind := .otherChangeOfParentName .yes .no},
  spouseRow "joined-spouse" "Der vereinigte Ehename beruhte auf Sinas altem Geburtsnamen. Ihr Ehegatte Piet erklärt im konkreten Eheverhältnis öffentlich beglaubigt den Anschluss." adaptSpouse,
  spouseRow "spouse-affirmatively-did-not-join" "Sinas eigener Geburtsname ist wirksam geändert. Piet ist der Änderung nach bestätigter Prüfung nicht beigetreten." {adaptSpouse with spouseAssented := .affirmativelyMissing .yes},
  spouseRow "spouse-joinder-form-open" "Piet erklärt den Anschluss. Der erforderliche Beglaubigungsbeleg ist offen." {adaptSpouse with spouseAssented := .consent (filing "Unbeglaubigter Anschluss" 230 231 ["Piet"] false) .yes}]

def package : Package := ⟨packageId,"Geburtsname bei Alleinsorge, späterer Sorge und weiteren Namensereignissen",cases⟩

end GermanLegalLean.BGB.ChildNameChangeCases
