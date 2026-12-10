import GermanLegalLean.Statutes.BGB.ChildStepfamilySurnames
import GermanLegalLean.Statutes.BGB.ChildReacquiredSurnamesCases

namespace GermanLegalLean.BGB.ChildStepfamilySurnamesCases

open ChildNameBasis ChildSpecialSurnameBasis ChildStepfamilySurnames
open ChildReacquiredSurnamesCases (family context issuance effectFor participation byChild parentConsent register familyName previousName event)

def stepKey : MarriageImpediments.Key := ⟨"Ehe Feld/Bosch","Lea Feld","Rene Bosch"⟩
def stepAt (atTime : Tick) : Stepfamily :=
  ⟨"Lea Feld","Rene Bosch",⟨⟨stepKey,260,550,.yes,.yes⟩,atTime,.yes⟩,
    ⟨stepKey,"Ehenamensbestimmung Bosch",260,260,familyName "Bosch",["Rene Bosch"],.continuesThrough 500,.yes⟩,.yes⟩

def prior (atTime : Tick) : BirthNameAt := ⟨register family.child atTime previousName,.yes⟩

def fromMinor (choice : Choice := .marriedSurname) : MinorInsertion :=
  let filed := issuance "Einbenennung E-M" ["Lea Feld","Rene Bosch"] 350 354
  let household : HouseholdAdmission := ⟨family,"Wohnung Feld/Bosch",["Lea Feld","Rene Bosch"],
    event "Mila wurde in Wohnung Feld/Bosch aufgenommen" 310,.yes,.yes⟩
  ⟨stepAt 350,prior 350,choice,filed,effectFor filed 356,⟨family,350,.yes,.yes⟩,household,participation filed 4,
    ⟨family,some "Tom Gruber",filed.act.name,350,.yes,parentConsent "Tom Gruber" 329 334⟩⟩

def paired : MinorInsertion := fromMinor (.doubleName "Bosch" "Gruber" false .yes)
def minor := fromMinor .marriedSurname
def byAdult : AdultInsertion :=
  let filed := issuance "Eigene Einbenennung E-A" [family.child] 351 354
  ⟨stepAt 351,prior 351,.marriedSurname,filed,effectFor filed 357,
    participation filed 18,parentConsent "Lea Feld" 330 335,parentConsent "Rene Bosch" 333 338,none⟩

def restoreFile := issuance "Eigene Rückbenennung R-A" [family.child] 454 458
def backToOriginal : Restoration :=
  ⟨.ordinaryMinor minor,.marriageEnded "Ehe Feld/Bosch" (event "Auflösung dieser konkreten Stiefehe" 428) .yes .unknown,
    ⟨register family.child 454 (familyName "Bosch"),.yes⟩,
    restoreFile,effectFor restoreFile 460,.adult,participation restoreFile 19⟩

def byCustodian : Restoration :=
  let filed := issuance "Erklärung zur Rückbenennung von Lea Feld" ["Lea Feld"] 454 458
  ⟨.ordinaryMinor minor,.childLeftHousehold "Wohnung Feld/Bosch" (event "Auszug aus dem ehemaligen Haushalt" 413) .yes .unknown,
    ⟨register family.child 454 (familyName "Bosch"),.yes⟩,filed,effectFor filed 460,
    .parent "Lea Feld" ⟨family,454,.yes,.no⟩ ⟨family,some "Tom Gruber",filed.act.name,454,.no,.unknown⟩,
    participation filed 4⟩

def legacy : EarlierInsertion :=
  ⟨⟨⟨family,"Lea Feld","Rene Bosch","Ehe Feld/Bosch",some "Wohnung Feld/Bosch","Frühere Erklärung E-L"⟩,
    event "Früheres Einbenennungsereignis" 345,previousName,familyName "Bosch"⟩,.bgb1618BeforeMay2025,.yes,.yes⟩

def courtMember := ParentPermission.replacedByCourt (event "Gericht ersetzt Zustimmung zur konkreten Einbenennung" 355) .yes .yes

private def emit (id description : String) (guard : Guard) (sources : List String) (t : Tick) : Branch String :=
  ⟨id,sources,family.child,description,guard,if guard.established then some t else none⟩

private def record (id caption : String) (findings : List (Branch String)) : PackageCase :=
  ⟨id,caption,findings,some context.assessedAt,[],[
    "Der beurteilte Geburtsname, die konkrete Verfahrenslage und gegebenenfalls der eigene Ehename des Kindes werden getrennt ausgewiesen."]⟩

private def minorCase (id caption : String) (m : MinorInsertion) : PackageCase :=
  let extra := match m.otherParent.consent with | .replacedByCourt .. => [courtSource] | _ => []
  record id caption [emit "1617e-minor-name-granted" ("Geburtsname durch Einbenennung · " ++ nameOf (m.name context))
    (m.applies context) ([m.choice.source,componentSource,otherConsentSource,childConsentSource,formSource,correspondingSource] ++ extra)
    m.effect.event.atTime]

private def adultCase (id caption : String) (a : AdultInsertion) : PackageCase :=
  record id caption [emit "1617e-adult-self-insertion" ("Eigene Einbenennung · " ++ nameOf (a.name context)) (a.applies context)
    [adultSource,componentSource,formSource] a.effect.event.atTime]

private def restoreCase (id caption : String) (r : Restoration) : PackageCase :=
  let extra := match r.byActor with | .adult => [] | .parent .. => [restoreConsentsSource]
  record id caption [emit "1617e-original-birth-name-restored" ("Wiederhergestellter Geburtsname · " ++ nameOf (r.name context))
    (r.applies context) ([r.byActor.source,formSource,correspondingSource] ++ extra) r.effect.event.atTime]

set_option maxRecDepth 23000
set_option maxHeartbeats 2000000

theorem married_surname_and_composed_name_are_specific_to_this_marriage_and_household :
    nameOf (minor.name context) = "Bosch" ∧ nameOf (paired.name context) = "Gruber Bosch" ∧
    ({minor with stepfamily.exactSpouseIsNotAParentInThisMatter := .no}.applies context).established false = true ∧
    ({minor with household.childStillIntegratedAtDeclaration := .no}.applies context).established false = true ∧
    ({paired with choice := .doubleName "Anderer Name" "Gruber" true .no}.applies context).established false = true := by decide +kernel

theorem adult_self_insertion_uses_both_consents_without_a_household_requirement :
    nameOf (byAdult.name context) = "Bosch" ∧
    ({byAdult with parentConsent := .affirmativelyMissing .yes}.applies context).established false = true ∧
    ({byAdult with stepparentConsent := .unknown}.applies context).established = false := by decide +kernel

theorem household_exit_and_marriage_end_bind_to_the_actual_insertion_and_roles :
    nameOf (backToOriginal.name context) = "Gruber" ∧ nameOf (byCustodian.name context) = "Gruber" ∧
    ({backToOriginal with legalTrigger := .marriageEnded "Andere Ehe" (event "Andere Ehe aufgelöst" 430) .yes}.applies context).established false = true ∧
    ({byCustodian with legalTrigger := .childLeftHousehold "Anderer Haushalt" (event "Anderer Haushalt verlassen" 430) .yes}.applies context).established = false ∧
    ({backToOriginal with original := .transitional legacy}.applies context).established = true := by decide +kernel

theorem relevant_child_and_parent_requirements_do_not_disappear_in_their_own_procedure :
    ({minor with child := byChild minor.filed 14}.applies context).established = true ∧
    ({minor with child := {participation minor.filed 5 with actualChildConsentOrJoinder := .no}}.applies context).established false = true ∧
    ({minor with otherParent.consent := courtMember}.applies context).established = true ∧
    ({minor with otherParent.consent := .affirmativelyMissing .yes}.applies context).established false = true ∧
    ({byCustodian with ageAndParticipation := {participation byCustodian.filed 5 with actualChildConsentOrJoinder := .no}}.applies context).established false = true := by decide +kernel

def spouse : ChildNameChanges.ChildsMarriedName :=
  let marriage : MarriedNames.CurrentMarriage :=
    ⟨⟨⟨"Eigene Ehe Berg/Feld",family.child,"Simone Berg"⟩,305,context.assessedAt,.yes,.yes⟩,370,.yes⟩
  ⟨"Simone Berg",marriage,register family.child 337 previousName,register "Simone Berg" 337 previousName,
    .yes,byAdult.effect.event,register family.child byAdult.effect.event.atTime (familyName "Bosch"),
    parentConsent "Simone Berg" 370 375⟩

theorem its_own_married_name_changes_under_a_separately_accepted_joinder :
    (correspondingToOwnMarriedName byAdult.previousName.evidence.name (byAdult.name context) byAdult.effect context spouse).established = true ∧
    (correspondingToOwnMarriedName byAdult.previousName.evidence.name (byAdult.name context) byAdult.effect context
      {spouse with spouseAssented := .affirmativelyMissing .yes}).established false = true := by decide +kernel

def preBirthLegacy : Restoration := {backToOriginal with
  original := .transitional {legacy with entry.effect := event "Behauptete frühere Einbenennung vor Geburt" 91}}

theorem legacy_insertion_before_birth_cannot_support_restoration :
    (preBirthLegacy.applies context).established = false ∧
    ((preBirthLegacy.applies context).gaps.any (fun premise => premise.evidence == Evidence.disputed)) = true := by decide +kernel

def laterHome : SubsequentHousehold :=
  ⟨⟨family,"Lea Feld","Rene Bosch","Ehe Feld/Bosch",none,byAdult.filed.act.name⟩,"Erst später gemeinsamer Haushalt",
    event "Tatsächliche Aufnahme in den späteren gemeinsamen Haushalt" 401,.yes,.unknown,.unknown⟩

def departureFromLaterHome : Restoration := {backToOriginal with
  original := .ordinaryAdult byAdult
  legalTrigger := .childLeftHousehold laterHome.household (event "Austritt aus dem späteren gemeinsamen Haushalt" 420) .yes .unknown (some laterHome)}

theorem a_later_admission_to_the_same_stepparents_household_can_ground_restoration :
    let exits := event "Austritt aus einem angeblich gemeinsamen Haushalt" 420
    let invalid : Trigger := .childLeftHousehold laterHome.household exits .yes .unknown
      (some {laterHome with sameStepparentsCommonHouseholdForThisChild := .no})
    let openScope : Trigger := .childLeftHousehold laterHome.household exits .yes
    nameOf (departureFromLaterHome.name context) = "Gruber" ∧
    ({departureFromLaterHome with legalTrigger := invalid}.applies context).established false = true ∧
    ({departureFromLaterHome with legalTrigger := openScope}.applies context).established false = false := by decide +kernel

def package : Package := ⟨"child-stepfamily-surnames","Einbenennung und Rückbenennung in der Stieffamilie",[
  minorCase "V1617e-gemeinsamer-ehename" "Elternteil und rechtlich nicht verwandter Ehegatte geben den gemeinsamen Ehenamen nach Aufnahme des Kindes." minor,
  minorCase "V1617e-doppelname" "Ein Bestandteil des Ehenamens und der bisherige Geburtsname werden nach ausdrücklicher Wahl ohne Bindestrich verbunden." paired,
  minorCase "V1617e-haushalt-nicht-aufgenommen" "Die konkrete Aufnahme in den gemeinsamen Haushalt fehlt nach positivem Gegenbeleg."
    {minor with household.childStillIntegratedAtDeclaration := .no},
  minorCase "V1617e-ehegatte-elternteil" "Die Akte bestätigt die spezielle Nichtelternstellung des Ehegatten ausdrücklich nicht."
    {minor with stepfamily.exactSpouseIsNotAParentInThisMatter := .no},
  minorCase "V1617e-andere-einwilligung-fehlt" "Der andere Elternteil ist mitsorgeberechtigt, führt den bisherigen Namensbestandteil und hat nicht eingewilligt."
    {minor with otherParent.consent := .affirmativelyMissing .yes},
  minorCase "V1617e-gerichtlicher-ersatz" "Das Gericht hat für genau diese Einbenennung im Kindeswohl die Einwilligung ersetzt." {minor with otherParent.consent := courtMember},
  minorCase "V1617e-fuenf-ohne-kindeseinwilligung" "Die nach vollendetem fünften Lebensjahr erforderliche Einwilligung des Kindes fehlt."
    {minor with child := {participation minor.filed 5 with actualChildConsentOrJoinder := .no}},
  minorCase "V1617e-vierzehn-persoenlich" "Das beschränkt geschäftsfähige Kind erklärt persönlich mit zulässiger Zustimmung zur konkreten Erklärung."
    {minor with child := byChild minor.filed 14},
  adultCase "V1617e-volljaehrig-ausserhalb-haushalt" "Die volljährige Person lebt außerhalb des Familienhaushalts und erklärt mit beider Einwilligung." byAdult,
  adultCase "V1617e-volljaehrig-stiefelternzustimmung-offen" "Für die eigene Einbenennung des Erwachsenen ist die Einwilligung des Ehegatten noch nicht belegt."
    {byAdult with stepparentConsent := .unknown},
  adultCase "V1617e-public-form-offen" "Eine der ausdrücklich erforderlichen öffentlichen Beglaubigungen wird noch ermittelt."
    {byAdult with filed.publiclyAuthenticated := none},
  restoreCase "V1617e-volljaehrige-rueckbenennung-eheaufloesung" "Nach Auflösung genau der Ehe erklärt die volljährige Person die Rückbenennung." backToOriginal,
  restoreCase "V1617e-volljaehrige-rueckbenennung-spaeterer-haushalt" "Bei der wirksamen Einbenennung lebte die erwachsene Person außerhalb dieses Haushalts. Später trat sie nachweislich in den gemeinsamen Haushalt derselben Ehe ein und schied daraus aus."
    departureFromLaterHome,
  restoreCase "V1617e-volljaehrige-rueckbenennung-fremde-ehe" "Die nachgewiesene Auflösung betrifft eine andere Ehe."
    {backToOriginal with legalTrigger := .marriageEnded "Andere Ehe" (event "Fremde Ehe aufgelöst" 430) .yes},
  restoreCase "V1617e-rueckbenennung-nach-auszug" "Nach Auszug aus dem konkreten Haushalt erklärt ein sorgeberechtigter Elternteil." byCustodian,
  restoreCase "V1617e-rueckbenennung-mit-fuenf" "Bei der Rückbenennung für das nun fünfjährige Kind ist die erforderliche Einwilligung nicht gegeben."
    {byCustodian with ageAndParticipation := {participation byCustodian.filed 5 with actualChildConsentOrJoinder := .no}},
  restoreCase "V1617e-fruehere-einbenennung-229-67" "Die frühere rechtswirksame Einbenennung nach der bezeichneten Altvorschrift und ihr wirklicher Ausgangsname sind eingegeben."
    {backToOriginal with original := .transitional legacy},
  restoreCase "V1617e-fruehere-einbenennung-vor-geburt" "Die bejahte Einbenennung liegt nach demselben Beleg vor der tatsächlichen Geburt der Person."
    preBirthLegacy,
  record "V1617e-eigener-ehename-mit-anschluss" "Die wirksame Einbenennung des Erwachsenen und der spätere Anschlusssachverhalt des Ehegatten betreffen dieselbe konkrete Namensänderung."
    [emit "1617e-own-marriage-joinder" "Der eigene Ehename erstreckt sich auf den neuen Geburtsnamen."
      (correspondingToOwnMarriedName byAdult.previousName.evidence.name (byAdult.name context) byAdult.effect context spouse)
      [correspondingSource] 375]
]⟩

end GermanLegalLean.BGB.ChildStepfamilySurnamesCases
