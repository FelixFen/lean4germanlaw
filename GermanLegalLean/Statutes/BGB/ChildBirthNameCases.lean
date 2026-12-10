import GermanLegalLean.Statutes.BGB.ChildNameChanges

namespace GermanLegalLean.BGB.ChildBirthNameCases

open ChildNameBasis ChildBirthNames ChildNameChanges
open AdoptionStatusAndName (RecordedFamilyName)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

namespace Fixtures

def household : Family := ⟨"Sina","Nele",some "Joris"⟩
def event (id : String) (atTime : Tick) : Occurrence := ⟨id,atTime,.yes⟩
def ctx : ChildContext := ⟨household,event "Geburt Sina" 10,260,.yes,.yes,.yes⟩
def plain (part : String) : RecordedFamilyName := ⟨part,[part]⟩
def neName : RecordedFamilyName := ⟨"Winter Abel",["Winter","Abel"]⟩
def joName : RecordedFamilyName := ⟨"Meyer Bach",["Meyer","Bach"]⟩
def recorded (person : String) (t : Tick) (n : RecordedFamilyName) : NameAt :=
  ⟨person,t,"Rechtmäßiger Namensbeleg für " ++ person,n,.yes⟩
def ne (t : Tick) : NameAt := recorded "Nele" t neName
def jo (t : Tick) : NameAt := recorded "Joris" t joName
def personalSignature : Form.DeclarationFacts := {
  actualDocument := .yes,actualElectronicDocument := .no,certifiedPaperSignature := .yes
}
def authenticated (count : Nat) : Form.Facts := {
  declarations := if count == 2 then .bilateral personalSignature personalSignature else .single personalSignature,
  authenticationChoice := .unrestricted,jointNotarialRecording := .no,recordedOffer := .no,
  recordedAcceptance := .no,judicialSettlement := .no
}
def filing (id : String) (t receivedAt : Tick) (makers : List String) (certified := true) : NameDeclaration :=
  ⟨household,event id t,makers,"Standesamt Uhlen",event ("Zugang " ++ id) receivedAt,.yes,
    if certified then some (authenticated makers.length) else none,if certified then .yes else .unknown⟩
def registered : BirthRecording := ⟨household,260,.found (some (event "Geburtsbeurkundung Sina" 19)),.unknown⟩
def joint (t : Tick) : CustodyReview := ⟨household,t,.yes,.yes⟩
def sole (t : Tick) : CustodyReview := ⟨household,t,.yes,.no⟩
def young (d : NameDeclaration) (age : Nat := 4) : ChildParticipation :=
  ⟨household,d.act.name,d.act.atTime,none,.found age,.unknown,.unknown,.unknown,.unknown⟩
def personJoins (d : NameDeclaration) (age : Nat) (makers : List String) : ChildParticipation :=
  ⟨household,d.act.name,d.act.atTime,some (filing ("Anschluss an " ++ d.act.name) (d.act.atTime + 1)
    (d.received.atTime + 1) makers),.found age,.yes,.yes,.yes,.found age⟩

def isName (got : Datum RecordedFamilyName) (want : String) : Bool :=
  match got with | .found n => n.display == want | _ => false
def unknownName : Datum RecordedFamilyName → Bool
  | .unknown => true | _ => false
def disputedName : Datum RecordedFamilyName → Bool
  | .disputed => true | _ => false

def finding (id subject outcome : String) (sources : List String) (guard : Guard) (appliedAt : Tick) : Branch String :=
  ⟨id,sources,subject,outcome,guard,if guard.established then some appliedAt else none⟩

def row (pkg id description : String) (asOf : Tick) (findings : List (Branch String)) : PackageCase :=
  ⟨pkg ++ "-" ++ id,description,findings,some asOf,[],[]⟩

end Fixtures

open Fixtures

def commonSurname : ParentsCommonName :=
  .qualified (recorded "Nele" 10 (plain "Albers")) (recorded "Joris" 10 (plain "Albers")) .yes

def statedDifferentCommonName : ParentsCommonName :=
  .qualified (recorded "Nele" 10 (plain "Albers")) (recorded "Joris" 10 (plain "Beck")) .yes

def bothChoose (given : DeterminationKind) (t := 22) (certified := true) : JointNameChoice :=
  ⟨filing "Gemeinsame Wahl" t (t+1) household.parents certified,joint t,.noName household t .yes,given,registered,.found 40⟩

def earlyChoice : JointNameChoice := bothChoose (.wholeOrSubset (ne 16) .whole) 16 false
def subsetChoice : JointNameChoice := bothChoose (.wholeOrSubset (ne 22) (.subset (plain "Abel") .yes))
def comboChoice : JointNameChoice := bothChoose (.combined (ne 22) (jo 22) "Winter" "Meyer" true .no)
def comboWithout : JointNameChoice := {comboChoice with selection := .combined (ne 22) (jo 22) "Winter" "Meyer" true .yes}
def invalidParts : JointNameChoice := {comboChoice with selection := .combined (ne 22) (jo 22) "Winter Abel" "Meyer" true .no}
def lateUncertified : JointNameChoice := bothChoose (.wholeOrSubset (jo 22) .whole) 22 false

def evaluatedOrder : AlphabeticalNames := ⟨ne 41,jo 41,41,["Abel","Bach","Meyer","Winter"],.yes⟩
def automatic : OneMonthFallback := ⟨.found 40,.found 41,joint 41,.noName household 41 .yes,evaluatedOrder,.yes,none⟩
def objection : ObjectionToFallback := ⟨"Nele",filing "Ablehnung" 46 47 ["Nele"],⟨"Abel-Bach",["Abel","Bach"]⟩,false,.yes⟩
def assignment : ChoiceAssignment := ⟨household,automatic,objection,"Joris",event "Gericht weist Bestimmungsrecht zu" 62,.yes,.unknown,.found (some 80)⟩

def assignedChoice : AssignedChoice :=
  let d := filing "Zugewiesene Wahl" 65 66 ["Joris"]
  ⟨assignment,d,.noName household 65 .yes,.wholeOrSubset (jo 65) (.subset (plain "Meyer") .yes),registered,young d,.unknown⟩

def expired : ExpiredAssignment := ⟨assignment,.yes,none⟩
def younger : ChildContext :=
  {ctx with family := {household with child := "Tamo"},birth := event "Geburt Tamo" 110}

theorem the_birth_name_matches_the_actual_common_name_of_both_parents :
    isName (inheritedMarriedName ctx commonSurname) "Albers" = true ∧
    (marriedNameAtBirth ctx (.noName household 10 .yes)).established false = true ∧
    disputedName (inheritedMarriedName ctx statedDifferentCommonName) = true := by decide +kernel

theorem parents_choose_registered_components_and_the_hyphen_and_only_later_need_authentication :
    isName (earlyChoice.name ctx) "Winter Abel" = true ∧
    isName (subsetChoice.name ctx) "Abel" = true ∧
    isName (comboChoice.name ctx) "Winter-Meyer" = true ∧
    isName (comboWithout.name ctx) "Winter Meyer" = true ∧
    (invalidParts.applies ctx).established false = true ∧
    unknownName (lateUncertified.name ctx) = true ∧
    (lateUncertified.registration.declaredAfter lateUncertified.declaration ctx authenticationSource).established = true := by decide +kernel

theorem automatic_name_uses_the_first_part_per_parent_after_the_month_and_reports_a_prior_choice :
    isName (automatic.name ctx) "Abel-Bach" = true ∧
    (automatic.byLaw {ctx with assessedAt := 40}).established false = true ∧
    unknownName ({automatic with lastTimelyDay := .unknown}.name ctx) = true ∧
    disputedName ({automatic with potentialEarlierChoice := some earlyChoice}.name ctx) = true ∧
    unknownName ({automatic with names.lexicalOrder := ["Abel","Bach","Winter"]}.name ctx) = true := by decide +kernel

def firstChoiceAfterDeadline : JointNameChoice := bothChoose (.wholeOrSubset (ne 48) .whole) 48

theorem a_delayed_first_choice_does_not_compete_with_the_statutory_name :
    (firstChoiceAfterDeadline.sharedRequirements ctx).established = true ∧
    (firstChoiceAfterDeadline.applies ctx).established false = true ∧
    isName ({automatic with potentialEarlierChoice := some firstChoiceAfterDeadline}.name ctx) "Abel-Bach" = true ∧
    disputedName ({automatic with potentialEarlierChoice := some {firstChoiceAfterDeadline with lastTimelyDayForInitialChoice := .found 55}}.name ctx) = true ∧
    unknownName ({comboChoice with parents := .noName household 18 .yes}.name ctx) = true := by decide +kernel

theorem objection_orders_the_court_route_and_its_independent_deadline :
    (objection.opensTransfer automatic ctx).established = true ∧
    ({objection with statement := filing "Gemeinsame Ablehnung" 46 47 household.parents,jointlyFiled := true}.opensTransfer automatic ctx).established = true ∧
    ({objection with rejectedName := plain "Falscher Name"}.opensTransfer automatic ctx).established false = true ∧
    ({objection with statement := filing "Vor Fristende" 30 31 ["Nele"]}.opensTransfer automatic ctx).established false = true ∧
    ({assignment with judgeOrder := event "Anordnung vor Ablehnung" 42}.effective ctx).established false = true ∧
    isName (assignedChoice.name ctx) "Meyer" = true ∧
    ({assignedChoice with assignment.lastDay := .found (some 64)}.valid ctx).established false = true ∧
    ({assignedChoice with assignment.lastDay := .found none}.valid ctx).established = true := by decide +kernel

theorem an_unexercised_court_deadline_restores_the_alphabetical_name_and_actual_choices_bind_siblings :
    isName (expired.name ctx) "Abel-Bach" = true ∧
    ({expired with assignment.lastDay := .found none}.reappliesFallback ctx).established false = true ∧
    disputedName ({expired with possibleExercise := some assignedChoice}.name ctx) = true ∧
    isName (nameForLaterSibling ctx younger (.assigned assignedChoice)) "Meyer" = true ∧
    isName (nameForLaterSibling ctx younger (.joint comboChoice)) "Winter-Meyer" = true ∧
    (laterSiblingGoverned ctx {younger with family.secondParent := some "Anderer Vater"} (.joint comboChoice)).established false = true := by decide +kernel

private def packageId := "child-birth-names"

private def inherited (id description : String) (parents : ParentsCommonName) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "married-name-by-birth" household.child
    (match inheritedMarriedName ctx parents with | .found n => n.display | _ => "Geburtsname aus dem Ehenamen")
    [commonNameSource] (marriedNameAtBirth ctx parents) ctx.birth.atTime]

private def jointRow (id description : String) (j : JointNameChoice) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "joint-name-choice" household.child
    (match j.name ctx with | .found n => n.display | _ => "Name aus der konkreten Wahl")
    (match j.selection with
    | .wholeOrSubset _ .whole => [oneParentNameSource,authenticationSource]
    | .wholeOrSubset _ (.subset ..) => [oneParentNameSource,subsetSource,authenticationSource]
    | .combined .. => [combinedParentsSource,hyphenSource,singleComponentSource,authenticationSource])
    (j.applies ctx) j.declaration.received.atTime]

private def automaticRow (id description : String) (b : OneMonthFallback) (c := ctx) : PackageCase :=
  row packageId id description c.assessedAt [finding "alphabetical-name" c.family.child
    (match b.name c with | .found n => n.display | _ => "Alphabetischer Doppelname aus je einem Bestandteil")
    [monthSource,firstPartSource,defaultHyphenSource] (b.byLaw c) (b.names.atTime)]

private def courtRow (id description : String) (choice : AssignedChoice) : PackageCase :=
  row packageId id description ctx.assessedAt [
    finding "objection" household.child "Das Familiengericht muss das Bestimmungsrecht übertragen"
      [objectionSource] (choice.assignment.objection.opensTransfer choice.assignment.originalFallback ctx) choice.assignment.objection.statement.received.atTime,
    finding "court-deadline" household.child "Das Gericht kann diesem Elternteil eine Frist setzen"
      [courtDeadlineSource] (choice.assignment.mayImposeDeadline ctx) choice.assignment.judgeOrder.atTime,
    finding "choice-by-assignment" household.child
      (match choice.name ctx with | .found n => n.display | _ => "Geburtsname aus dem gerichtlich übertragenen Bestimmungsrecht")
      [courtChoiceSource] (choice.valid ctx) choice.declaration.received.atTime]

private def expiredRow (id description : String) (e : ExpiredAssignment) : PackageCase :=
  row packageId id description ctx.assessedAt [finding "fallback-after-court-deadline" household.child
    (match e.name ctx with | .found n => n.display | _ => "Alphabetischer Geburtsname nach Ablauf der gerichtlichen Frist")
    [courtFallbackSource] (e.reappliesFallback ctx) ctx.assessedAt]

private def siblingRow (id description : String) (c : ChildContext) : PackageCase :=
  row packageId id description c.assessedAt [finding "name-of-later-common-child" c.family.child
    (match nameForLaterSibling ctx c (.assigned assignedChoice) with | .found n => n.display | _ => "Bindung an die konkrete ältere Bestimmung")
    [siblingsSource] (laterSiblingGoverned ctx c (.assigned assignedChoice)) c.birth.atTime]

def cases : List PackageCase := [
  inherited "actual-common-name" "Beide Eltern führen am Tag der Geburt nach den beiden geprüften Registerbelegen den Ehenamen Albers." commonSurname,
  inherited "no-common-name" "Bei der Geburt steht nach Auswertung beider Namensbelege das Fehlen eines gemeinsamen Ehenamens fest." (.noName household 10 .yes),
  inherited "opposed-register-names" "Die Akte nennt denselben Ehenamen, obwohl zwei wirkliche Namensbelege Albers und Beck ausweisen." statedDifferentCommonName,
  jointRow "early-entire-name" "Die Eltern bestimmen rechtzeitig vor der Beurkundung der Geburt den ganzen mehrteiligen Namen Winter Abel." earlyChoice,
  jointRow "late-valid-subset" "Nach der Geburtsbeurkundung bestimmen beide sorgeberechtigten Eltern mit öffentlicher Beglaubigung den belegten Bestandteil Abel." subsetChoice,
  jointRow "late-foreign-subset" "Die gewählte Komponente Bach gehört zum anderen Elternnamen, der gewählte Ausgangsname lautet Winter Abel." {subsetChoice with selection := .wholeOrSubset (ne 22) (.subset (plain "Bach") .yes)},
  jointRow "combined-by-default" "Je ein Bestandteil beider Eltern ergibt mangels erklärten Verzichts Winter-Meyer." comboChoice,
  jointRow "combined-expressly-without-hyphen" "Die formgültige gemeinsame Erklärung wählt Winter und Meyer und bestimmt ausdrücklich die Schreibweise ohne Bindestrich." comboWithout,
  jointRow "too-many-components" "Als erste Hälfte des Doppelnamens wird der ungeteilte zweigliedrige Elternname Winter Abel angegeben." invalidParts,
  jointRow "late-no-certificate" "Die Wahl des Namens Meyer Bach wurde nach Eintragung der Geburt erklärt. Ein Beglaubigungsbeleg fehlt." lateUncertified,
  jointRow "late-first-choice" "Eine formal gültige erste Wahl erreicht das Standesamt erst nach dem rechtlich feststehenden letzten Tag der gesetzlichen Monatsfrist." firstChoiceAfterDeadline,
  jointRow "negative-name-review-for-other-day" "Der Negativbefund zum Ehenamen betrifft einen früheren Tag. Für den Erklärungstag fehlt der Nachweis." {comboChoice with parents := .noName household 18 .yes},
  jointRow "established-shared-married-name" "Nach zwei zugeordneten Registerbelegen führen beide Eltern zum Zeitpunkt der angeblich freien gemeinsamen Wahl denselben Ehenamen." {comboChoice with parents := .qualified (recorded "Nele" 22 (plain "Albers")) (recorded "Joris" 22 (plain "Albers")) .yes},
  automaticRow "expired-unexercised-month" "Tatsächlich abgelaufener Monatszeitraum und feststehende Nichtausübung ergeben aus Winter Abel und Meyer Bach den Namen Abel-Bach." automatic,
  automaticRow "month-still-running" "Bewertet wird am noch zustehenden letzten Tag der ersten Monatsfrist." automatic {ctx with assessedAt := 40},
  automaticRow "missing-calendar-input" "Der für dieses Kind rechtlich maßgebliche Monatsschluss wurde noch nicht ermittelt." {automatic with lastTimelyDay := .unknown},
  automaticRow "conflicting-timely-selection" "Ein wirksamer Registrarvorgang bestätigt die gemeinsame rechtzeitige Wahl, während ein anderer Beleg jede Wahl verneint." {automatic with potentialEarlierChoice := some earlyChoice},
  automaticRow "contradictory-month-boundaries" "In derselben Akte finden sich zwei unterschiedliche letzte Tage der Monatsfrist für dieselbe Geburt. Die Wahl liegt zwischen beiden Zeitmarken." {automatic with potentialEarlierChoice := some {firstChoiceAfterDeadline with lastTimelyDayForInitialChoice := .found 55}},
  courtRow "effective-court-choice" "Die Ablehnung von Abel-Bach geht nach dem Monatsablauf ein. Das Gericht weist Joris die Wahl zu. Vor der gerichtlichen Frist wählt er öffentlich beglaubigt Meyer." assignedChoice,
  courtRow "wrong-rejected-name" "Der einzige Elternteil, der sich äußert, lehnt einen anderen Namen als Abel-Bach ab." {assignedChoice with assignment.objection.rejectedName := plain "Anders"},
  courtRow "choice-outside-deadline" "Die Wahl erreicht das Standesamt erst nach der tatsächlich gesetzten gerichtlichen Frist." {assignedChoice with assignment.lastDay := .found (some 64)},
  courtRow "choice-without-judicial-deadline" "Begründete Ablehnung und Übertragungsbeschluss stehen fest. Das Gericht hat nach dokumentierter Prüfung keine Ausübungsfrist gesetzt." {assignedChoice with assignment.lastDay := .found none},
  expiredRow "unexercised-court-deadline" "Die gesonderte gerichtliche Frist verstrich ohne wirksame Bestimmung. Abel-Bach bleibt der alphabetisch ermittelte Geburtsname." expired,
  expiredRow "court-without-deadline" "Aus der wirksamen gerichtlichen Übertragung ohne gesetzte Frist wird kein Fristablauf abgeleitet." {expired with assignment.lastDay := .found none},
  expiredRow "conflicting-exercise-of-assignment" "Eine tatsächlich vorgenommene Wahl von Meyer widerspricht der behaupteten Nichtausübung des übertragenen Rechts." {expired with possibleExercise := some assignedChoice},
  siblingRow "same-later-joint-parents" "Sina erhielt durch zugewiesene Namenswahl Meyer. Das später geborene Kind Tamo hat dieselben rechtlichen Eltern." younger,
  siblingRow "different-legal-parent" "Der später Geborene teilt nur einen rechtlichen Elternteil mit Sina." {younger with family.secondParent := some "Anderer Vater"}]

def package : Package := ⟨packageId,"Geburtsname aus dem Ehenamen oder der Bestimmung bei gemeinsamer Sorge",cases⟩

end GermanLegalLean.BGB.ChildBirthNameCases
