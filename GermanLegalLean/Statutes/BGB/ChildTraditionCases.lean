import GermanLegalLean.Statutes.BGB.FrisianGenderedNames
import GermanLegalLean.Statutes.BGB.ChildNameChangeCases

namespace GermanLegalLean.BGB.ChildTraditionCases

open ChildNameBasis ChildBirthNames ChildNameChanges ChildNameTraditions
open ChildBirthNameCases (commonSurname)
open ChildBirthNameCases.Fixtures
open ChildNameChangeCases (original correction)

def earlyTradition : TraditionAuthority :=
  let d := filing "Friesische Namenswahl" 22 23 household.parents
  ⟨.jointWithoutCommonName (.noName household 22 .yes) registered (.found 40),
    d,joint 22,none,young d 0,none,.unknown,.yes⟩

def friesian : FrisianBirthName := ⟨earlyTradition,⟨"Joris","Joris",22,.yes,"Jorissen",.yes⟩,.derivedOnly⟩
def doubleFriesian : FrisianBirthName := {friesian with chosen := .withParentSurname (ne 22) "Abel" false}

def soleFriesian : FrisianBirthName :=
  let d := filing "Friesische Wahl aus dem Vornamen des anderen Elternteils" 33 34 ["Nele"]
  {friesian with
    basis := ⟨.soleWithoutCommonName (.fromBirth original) (.noName household 33 .yes) registered,
      d,sole 33,some "Nele",young d,some "Joris",
      .consent (filing "Einwilligung von Joris" 31 32 ["Joris"]) .yes,.yes⟩,
    derived.registeredAt := 33}

def marriedFriesian : FrisianBirthName :=
  let d := filing "Neubestimmung nach ursprünglichem Ehenamen" 51 52 ["Nele"]
  {friesian with
    basis := ⟨.marriedName commonSurname (recorded "Sina" 51 (plain "Albers")),
      d,sole 51,some "Nele",personJoins d 5 ["Nele"],some "Joris",
      .consent (filing "Einwilligung des anderen Elternteils" 48 49 ["Joris"]) .yes,.yes⟩,
    derived.registeredAt := 51}

def correctedFriesian : FrisianPaternityCorrection :=
  ⟨{correction with formerBirthName := recorded "Sina" 78 (plain "Jorissen"),derivedFromHisFamilyName := .no},
    friesian,{ctx with assessedAt := 45}⟩

def renamedFirstName : FrisianGivenNameChange :=
  let changed := event "Vorname des namensgebenden Elternteils geändert" 151
  let d := filing changed.name changed.atTime (changed.atTime+1) ["Joris"]
  ⟨friesian,{ctx with assessedAt := 45},recorded "Sina" 147 (plain "Jorissen"),changed,
    ⟨"Joris","Jore",151,.yes,"Joresen",.yes⟩,personJoins d 5 ["Nele"]⟩

def nearRelative : RelativeName :=
  ⟨"Asta",recorded "Asta" 22 ⟨"Nielsen Lund",["Nielsen","Lund"]⟩,.found 22,.yes,
    .consent (filing "Nahenangehörigen-Einwilligung von Asta" 20 21 ["Asta"]) .yes⟩

def danish : DanishBirthName := ⟨earlyTradition,nearRelative,.parentalCombination (ne 22) "Nielsen" "Abel"⟩

def danishAfterMarried : DanishBirthName :=
  ⟨marriedFriesian.basis,nearRelative,.prependToExistingBirthName (recorded "Sina" 51 (plain "Albers")) (plain "Lund") .yes⟩

theorem frisian_routes_use_the_exact_parents_given_name_and_limit_form_and_scope :
    isName (friesian.name ctx) "Jorissen" = true ∧
    isName (doubleFriesian.name ctx) "Abel Jorissen" = true ∧
    (friesian.valid {ctx with secondIsLegalParent := .no}).established false = true ∧
    ({doubleFriesian with chosen := .withParentSurname (ne 22) "Winter Abel" false}.valid ctx).established false = true ∧
    ({friesian with basis.child.completedYearsDetermined := .found 18}.valid ctx).established false = true ∧
    unknownName ({friesian with basis.groupMembership := .unknown}.name ctx) = true := by decide +kernel

theorem the_married_name_and_sole_custody_routes_require_their_own_actual_consents :
    isName (marriedFriesian.name ctx) "Jorissen" = true ∧
    ({marriedFriesian with basis.otherParentConsent := .affirmativelyMissing .yes}.valid ctx).established false = true ∧
    ({marriedFriesian with basis.child.actualChildConsentOrJoinder := .no}.valid ctx).established false = true ∧
    unknownName ({marriedFriesian with basis.child.action := none}.name ctx) = true ∧
    unknownName ({marriedFriesian with basis.child.completedYearsDetermined := .found 17,basis.child.action := none}.name ctx) = true ∧
    isName (soleFriesian.name ctx) "Jorissen" = true ∧
    ({soleFriesian with basis.otherParentConsent := .affirmativelyMissing .yes}.valid ctx).established false = true := by decide +kernel

theorem the_paternity_and_changed_given_name_rules_have_distinct_origins :
    isName (correctedFriesian.name ctx) "Winter Abel" = true ∧
    unknownName ({correctedFriesian with procedure.man := "Tamo"}.name ctx) = true ∧
    isName (renamedFirstName.name ctx) "Joresen" = true ∧
    unknownName ({renamedFirstName with newDerivation.contributingParent := "Nele"}.name ctx) = true ∧
    unknownName ({renamedFirstName with child.actualChildConsentOrJoinder := .no}.name ctx) = true := by decide +kernel

theorem danish_name_retains_the_prescribed_order_and_requires_the_one_near_relative :
    isName (danish.name ctx) "Nielsen Abel" = true ∧
    isName (danishAfterMarried.name ctx) "Lund Albers" = true ∧
    ({danish with selection := .parentalCombination (ne 22) "Abel" "Nielsen"}.qualifies ctx).established false = true ∧
    ({danishAfterMarried with selection := .prependToExistingBirthName (recorded "Sina" 51 (plain "Wrong")) (plain "Lund") .yes}.qualifies ctx).established false = true ∧
    ({danish with relative.permission := .consent (filing "Andere nahe Person" 20 21 ["Oda"]) .yes}.qualifies ctx).established false = true ∧
    isName ({danish with relative.permission := .deceased "Asta" (event "Tod der Angehörigen" 18) .unknown}.name ctx) "Nielsen Abel" = true ∧
    ({danish with relative.permission := .deceased "Asta" (event "Späterer Tod der Angehörigen" 26) .unknown}.qualifies ctx).established false = true := by decide +kernel

private def endingProcedure (id : String) (t : Tick) : ChildGenderedSurnames.Procedure :=
  let d := filing id t (t+1) ["Nele"]
  ⟨d,⟨household,d.act.name,event ("Wirksam " ++ id) (t+2),.yes⟩,young d,
    .parent "Nele" (sole t) ⟨household,some "Joris",d.act.name,t,.yes,
      .consent (filing ("Einwilligung des Namenselternteils zu " ++ id) (t-3) (t-2) ["Joris"]) .yes⟩,registered⟩

def endingAdaptation : FrisianGenderedNames.Adaptation :=
  let procedure := endingProcedure "Form der friesischen Endung bestimmen" 107
  ⟨.traditional friesian,procedure,⟨⟨recorded "Sina" 107 (plain "Jorissen"),.yes⟩,plain "Jorissena",.yes⟩,
    .yes,.yes,.yes,.noneThroughDeclaration "Sina" procedure.filed.act.name .yes⟩

def inheritedEnding : FrisianGenderedNames.Adaptation :=
  let prior := plain "Carstensen"
  {endingAdaptation with
    prior := .inheritedMarriedName (.qualified (recorded "Nele" 10 prior) (recorded "Joris" 10 prior) .yes),
    proposal.previous.evidence := recorded "Sina" 107 prior,
    proposal.adapted := plain "Carstens"}

def endingRevocation : FrisianGenderedNames.Revocation :=
  ⟨endingAdaptation,endingProcedure "Widerruf der Endungsanpassung" 141,
    ⟨recorded "Sina" 141 (plain "Jorissena"),.yes⟩,.unknown,.yes⟩

def endingWithPriorRevocation : FrisianGenderedNames.Adaptation :=
  {endingAdaptation with
    history := endingRevocation.history ctx,
    proposal.previous.evidence := recorded "Sina" 149 (plain "Jorissen"),
    procedure := endingProcedure "Zweite Anpassung nach Widerruf" 149}

theorem corresponding_adaptation_and_revocation_apply_to_the_proved_frisian_ending :
    isName (endingAdaptation.name ctx) "Jorissena" = true ∧
    isName (endingRevocation.name ctx) "Jorissen" = true ∧
    isName (inheritedEnding.name ctx) "Carstens" = true ∧
    (endingWithPriorRevocation.applies ctx).established false = true ∧
    ({endingAdaptation with adaptationFollowsTheFrisianTradition := .no}.applies ctx).established false = true ∧
    unknownName ({endingAdaptation with procedure.filed.publiclyAuthenticated := none}.name ctx) = true := by decide +kernel

private def packageId := "child-traditional-birth-names"

private def renderName (n : Obligations.Datum AdoptionStatusAndName.RecordedFamilyName) (otherwise : String) : String :=
  match n with | .found got => got.display | _ => otherwise

private def frisianRow (id description : String) (r : FrisianBirthName) (refs : List String) (context := ctx) : PackageCase :=
  row packageId id description context.assessedAt [finding "friesian-name" context.family.child
    (renderName (r.name context) "Geburtsname nach friesischer Tradition") refs (r.valid context) r.basis.filing.received.atTime]

private def marriedRow (id description : String) (r : FrisianBirthName) : PackageCase :=
  frisianRow id description r [frisianMarriedSource,frisianOtherConsentSource,frisianChildConsentSource,frisianChildFormSource]

private def danishRow (id description : String) (r : DanishBirthName) (refs : List String) : PackageCase :=
  let refs := if refs.contains danishComponentSource then refs ++ [danishSecondSource] else refs
  row packageId id description ctx.assessedAt [finding "danish-name" household.child
    (renderName (r.name ctx) "Geburtsname nach dänischer Tradition")
    (refs ++ [danishRelativeSource,danishRelativeFormSource]) (r.qualifies ctx) r.authority.filing.received.atTime]

private def paternityRow (id description : String) (r : FrisianPaternityCorrection) : PackageCase :=
  let result := r.name ctx
  row packageId id description ctx.assessedAt [finding "friesian-name-after-paternity-decision" household.child
    (renderName result "Geburtsname der Mutter am Geburtsstichtag") [frisianPaternitySource] (r.qualifies ctx) r.procedure.request.received.atTime]

private def changedFirstRow (id description : String) (r : FrisianGivenNameChange) : PackageCase :=
  let result := r.name ctx
  row packageId id description ctx.assessedAt [finding "friesian-name-after-a-first-name-change" household.child
    (renderName result "Neubildung des friesischen Geburtsnamens nach Vornamensänderung") [frisianLaterChangeSource] (r.qualifies ctx) r.changedFirstName.atTime]

private def endingRow (id description : String) (r : FrisianGenderedNames.Adaptation) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "friesian-dependent-ending" household.child
    (renderName (r.name ctx) "Geschlechtsbezogene Form des friesischen Geburtsnamens")
    [frisianGenderSource] (r.applies ctx) r.procedure.effect.event.atTime]

def cases : List PackageCase := [
  frisianRow "frisian-given-name" "Die für Sina fallbezogen festgestellte friesische Zugehörigkeit und die hier angenommene rechtlich bestätigte traditionelle Ableitung Jorissen aus dem belegten Vornamen Joris liegen vor." friesian [frisianSingleSource],
  frisianRow "frisian-double-no-hyphen" "Zum fallbezogen als friesisch abgeleitet geprüften Namen Jorissen tritt genau der Bestandteil Abel des anderen Elternnamens ohne Bindestrich." doubleFriesian [frisianDoubleSource],
  frisianRow "frisian-not-a-legal-parent" "Die Person mit dem fraglichen Vornamen ist nach ausdrücklich geprüftem Elternstatus kein rechtlicher Elternteil." friesian [frisianSingleSource] {ctx with secondIsLegalParent := .no},
  frisianRow "frisian-too-many-parts" "Bei dem beantragten Doppelnamen soll der mehrteilige Name Winter Abel ohne gesetzliche Auswahl eines Bestandteils hinzugefügt werden." {doubleFriesian with chosen := .withParentSurname (ne 22) "Winter Abel" false} [frisianDoubleSource],
  frisianRow "frisian-already-adult" "Die als anfängliche Wahl im Kindesverfahren bezeichnete Erklärung betrifft bereits eine Volljährige." {friesian with basis.child.completedYearsDetermined := .found 18} [frisianSingleSource],
  frisianRow "frisian-membership-open" "Die eigene Zugehörigkeit des Kindes ist im Gegensatz zur übrigen Namensakte noch offen." {friesian with basis.groupMembership := .unknown} [frisianSingleSource],
  marriedRow "frisian-after-married-name" "Zuvor erhielt Sina den Ehenamen Albers. Die alleinsorgeberechtigte Mutter bestimmt einen friesischen Namen öffentlich beglaubigt. Joris und das fünfjährige Kind stimmen wirksam zu." marriedFriesian,
  marriedRow "frisian-other-parent-explicitly-refuses" "Für dieselbe öffentlich beglaubigte Neubestimmung des aus dem Ehenamen benannten Kindes verweigert der andere Elternteil die Einwilligung." {marriedFriesian with basis.otherParentConsent := .affirmativelyMissing .yes},
  marriedRow "frisian-child-refuses" "Nach der Neubestimmung durch die Mutter hat das fünfjährige Kind diese nachweislich nicht mitgetragen." {marriedFriesian with basis.child.actualChildConsentOrJoinder := .no},
  marriedRow "frisian-child-signature-open" "Der Vorgang nennt einen Anschluss des Kindes. Dessen konkrete erforderliche Erklärung und Beglaubigung sind offen." {marriedFriesian with basis.child.action := none},
  frisianRow "frisian-other-parents-given-name" "Im Alleinsorgeweg stammt der abgeleitete Name vom Vornamen genau der Person, die die notwendige Einwilligung erteilt hat." soleFriesian [frisianDerivedConsentSource],
  frisianRow "frisian-other-parents-given-name-no-consent" "Bei der Ableitung aus dem Vornamen des anderen Elternteils fehlt dessen erforderliche Einwilligung ausdrücklich." {soleFriesian with basis.otherParentConsent := .affirmativelyMissing .yes} [frisianDerivedConsentSource],
  paternityRow "frisian-correction-after-paternity" "Jorissen wurde historisch aus dem früher zugeordneten Elternteil abgeleitet. Nach Feststellung der Nichtvaterschaft und formgerechtem Antrag wird Winter Abel geprüft." correctedFriesian,
  paternityRow "frisian-correction-for-another-man" "Der frühere friesische Name stammt aus Joris' Vornamen. Der vermeintliche berichtigte Elternstatus betrifft einen anderen Mann." {correctedFriesian with procedure.man := "Tamo"},
  changedFirstRow "frisian-parent-changes-the-given-name" "Der bisherige namensgebende Elternteil Joris ändert wirksam den Vornamen. Die konkret neue Ableitung und die nötige Kindesmitwirkung sind nachgewiesen." renamedFirstName,
  changedFirstRow "frisian-other-parent-changes-the-given-name" "Die neu angegebene Namensableitung bezieht sich auf einen anderen Elternteil als die belegte ältere Ableitung." {renamedFirstName with newDerivation.contributingParent := "Nele"},
  endingRow "gender-appropriate-frisian-ending" "Für Sina und genau den bereits rechtlich gebildeten friesischen Namen Jorissen ist die neue Endung Jorissena fallbezogen als friesisch beurteilt. Die dafür relevanten Verfahrensschritte sind belegt." endingAdaptation,
  endingRow "ending-of-an-inherited-name" "Sina hat Carstensen als Ehenamen der Eltern erworben. Friesische Namensherkunft und Zulässigkeit der gewählten Endung werden als eigene Fallprämissen geprüft." inheritedEnding,
  endingRow "ending-lacks-the-confirmed-tradition" "Die konkret beantragte Form der Endung entspricht nach der fallbezogenen Prüfung keiner einschlägigen friesischen Form." {endingAdaptation with adaptationFollowsTheFrisianTradition := .no},
  endingRow "ending-after-actual-revocation" "Die frühere geschlechtsbezogene Anpassung wurde tatsächlich widerrufen. Eine neue gleichartige Anpassung derselben Person wird geprüft." endingWithPriorRevocation,
  row packageId "actual-revocation-of-ending" "Der berechtigte Elternteil widerruft die zuvor wirksam angepasste und weiterhin geführte friesische Form nach bestätigter Einwilligung und Beglaubigung." ctx.assessedAt [
    finding "revocation-of-friesian-ending" household.child "Rückkehr zum vorherigen Namen Jorissen" [frisianGenderSource]
      (endingRevocation.applies ctx) endingRevocation.procedure.effect.event.atTime],
  danishRow "relative-first-before-parent" "Aus genau einem belegten Bestandteil Nielsen des nahen Angehörigen und einem belegten Bestandteil Abel des Elternteils entsteht Nielsen Abel." danish [danishDoubleSource,danishComponentSource],
  danishRow "wrong-danish-order-of-components" "Der beantragte Doppelname setzt zunächst den Elternnamen und dann den Namen des nahen Angehörigen ein." {danish with selection := .parentalCombination (ne 22) "Abel" "Nielsen"} [danishDoubleSource,danishComponentSource],
  danishRow "append-to-the-birth-name-by-marriage-rule" "Beim ursprünglichen Geburtsnamen Albers werden der belegte Angehörigenname Lund und alle einschlägigen Einwilligungen für die Voranstellung nachgewiesen." danishAfterMarried [danishMarriedSource,danishParentalSource],
  danishRow "different-base-birth-name-for-the-prepend-rule" "Bei der dänischen Voranstellung soll ein nicht aus dem Ehenamen der Eltern erhaltener Ausgangsname benutzt werden." {danishAfterMarried with selection := .prependToExistingBirthName (recorded "Sina" 51 (plain "Wrong")) (plain "Lund") .yes} [danishMarriedSource,danishParentalSource],
  danishRow "missing-danish-parent-consent" "Die nahe Angehörige erteilt ihre Einwilligung. Der andere Elternteil verweigert die für die besondere Voranstellung ebenfalls erforderliche Einwilligung." {danishAfterMarried with authority.otherParentConsent := .affirmativelyMissing .yes} [danishMarriedSource,danishParentalSource],
  danishRow "consent-wrong-near-relative" "Lund soll aus Astas Namen entnommen werden. Nur Oda hat eine Einwilligung abgegeben." {danish with relative.permission := .consent (filing "Andere nahe Person" 20 21 ["Oda"]) .yes} [danishDoubleSource],
  danishRow "near-relative-died-before-selection" "Die konkret belegte nahestehende Person Asta ist vor der dänischen Bestimmung bereits verstorben." {danish with relative.permission := .deceased "Asta" (event "Tod der Angehörigen" 18) .unknown} [danishDoubleSource],
  danishRow "relative-consent-authentication-open" "Asta selbst erklärt die Einwilligung beim bezeichneten Standesamt. Für die Einwilligung liegt kein Beglaubigungsbeleg vor." {danish with relative.permission := .consent (filing "Einwilligung Asta" 20 21 ["Asta"] false) .yes} [danishDoubleSource]]

def package : Package := ⟨packageId,"Friesische und dänische Geburtsnamen und zugehörige Wirkungen",cases⟩

end GermanLegalLean.BGB.ChildTraditionCases
