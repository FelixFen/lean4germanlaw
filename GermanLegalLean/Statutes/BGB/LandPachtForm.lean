import GermanLegalLean.Statutes.BGB.PachtContracts
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.Obligations

namespace GermanLegalLean.BGB.LandPachtForm

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open Obligations (Datum)
open PachtContracts (PachtRef Review LandReview branch fact gap relate sameMoment)

abbrev sourceId := "bgb.585a.1.long-land-pacht-without-required-form-deemed-indefinite"

def calendarMidnight (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day,0⟩

def reform : Moment := calendarMidnight 2025 1 1
def firstDayAfterTransition : Moment := calendarMidnight 2026 7 2

structure OriginReview where
  ref : PachtRef
  arose : Observation
  legalOriginConfirmed : Evidence := .unknown
  deriving Repr

def OriginReview.establishedBeforeReform (o : OriginReview) (r : Review) : Guard :=
  if o.ref != r.ref then gap sourceId "Entstehen gerade dieses Landpachtverhältnisses"
  else
    let assessment := Guard.all [
      o.arose.seen r.asOf "Entstehen genau dieses Landpachtverhältnisses ist für diesen Zeitpunkt belegt" [sourceId],
      fact sourceId "Der bezeichnete Zeitpunkt ist für das Entstehen im Übergangsrecht rechtlich maßgeblich"
        o.legalOriginConfirmed]
    if assessment.established then
      match o.arose.when? with
      | some arose => .all [assessment,.check "Pachtverhältnis entstand vor dem 1. Januar 2025" (!reform.noLaterThan arose)]
      | none => gap sourceId "Zeitpunkt des rechtlichen Entstehens"
    else if assessment.gaps.any (·.evidence == .disputed) then fact sourceId "Rechtliches Entstehen ist streitig" .disputed
    else gap sourceId "Rechtlich erheblicher Zeitpunkt des Entstehens des bestehenden Landpachtverhältnisses"

structure ChangedAgreement where
  ref : PachtRef
  establishedOn : Observation
  isLegallyRelevantChangeOfThisLandPacht : Evidence := .unknown
  deriving Repr

def ChangedAgreement.triggers (c : ChangedAgreement) (r : Review) : Guard :=
  if c.ref != r.ref then gap sourceId "Wirksame Änderung des konkret bezeichneten Landpachtverhältnisses"
  else .all [
    c.establishedOn.seen r.asOf "Die konkrete Änderung wurde bis zum Prüfzeitpunkt wirksam vereinbart" [sourceId],
    relate (.occurred reform) c.establishedOn Moment.noLaterThan sourceId "Die Änderung ist ab dem 1. Januar 2025 vereinbart",
    fact sourceId "Die Änderung ist nach Art. 229 § 70 Abs. 2 EGBGB für diesen Vertrag rechtlich erheblich"
      c.isLegallyRelevantChangeOfThisLandPacht]

structure ChangesReview where
  ref : PachtRef
  checkedAt : Moment
  changes : List ChangedAgreement := []
  completeReview : Evidence := .unknown
  deriving Repr

def ChangesReview.hasRelevantChange (c : ChangesReview) (r : Review) : Guard :=
  r.atSameTime c.ref c.checkedAt sourceId (.any
    (c.changes.map (·.triggers r) ++ [fact sourceId "Eine weitere einschlägige Änderung ist für den beurteilten Zeitpunkt möglich"
      (match c.completeReview with | .yes => .no | .disputed => .disputed | _ => .unknown)]))

structure RegimeReview where
  ref : PachtRef
  checkedAt : Moment
  legallyRelevantTimeForThisFormQuestion : Evidence := .unknown
  origin : Option OriginReview := none
  changes : Option ChangesReview := none
  deriving Repr

def RegimeReview.base (f : RegimeReview) (r : Review) (land : LandReview) : Guard :=
  r.atSameTime f.ref f.checkedAt sourceId (.all [land.land r,
    fact sourceId "Bewertungszeitpunkt ist für gerade diese Formfrage rechtlich maßgeblich"
      f.legallyRelevantTimeForThisFormQuestion,
    if reform.noLaterThan r.asOf then .top
    else gap sourceId "Zeitlicher Umfang der Landpachtformprüfung beginnt im geregelten Übergangszeitraum"])

def RegimeReview.textNow (f : RegimeReview) (r : Review) : Guard :=
  if firstDayAfterTransition.noLaterThan r.asOf then .top
  else .any [
    match f.origin with
    | some origin => .deny (origin.establishedBeforeReform r)
    | none => gap sourceId "Rechtlicher Beginn des konkret bezeichneten Landpachtverhältnisses",
    match f.changes with
    | some changes => changes.hasRelevantChange r
    | none => gap sourceId "Vollständig geprüfter Bestand einschlägiger Änderungsvereinbarungen"]

def RegimeReview.requiredText (f : RegimeReview) (r : Review) (land : LandReview) : Guard :=
  .all [f.base r land,f.textNow r]

def RegimeReview.requiredWriting (f : RegimeReview) (r : Review) (land : LandReview) : Guard :=
  .all [f.base r land,.deny (f.textNow r)]

structure FixedDays where
  begins : Date
  firstDateOutside : Date
  deriving Repr

structure DurationReview where
  ref : PachtRef
  testedAt : Moment
  fixedDays : Datum FixedDays := .unknown
  legallyBindingTermEstablished : Evidence := .unknown
  deriving Repr

def DurationReview.exceedsTwoYears (d : DurationReview) (r : Review) : Guard :=
  r.atSameTime d.ref d.testedAt sourceId (
    let known := fact sourceId "Gerade diese vereinbarte feste Dauer ist rechtlich maßgeblich" d.legallyBindingTermEstablished
    if known.established then .all [known,
      d.fixedDays.checked "Fester Beginn und erstes Datum außerhalb der vereinbarten Dauer" [sourceId] fun term =>
        match (Deadlines.evaluate .statute (.period term.begins .dayStart (.years 2) .other)).firstAfter? with
        | some boundary => .check "Rechtlich gewählte Dauer ist länger als zwei Kalenderjahre"
            ((compare boundary term.firstDateOutside).isLT)
        | none => gap sourceId "Kalendarischer Endpunkt von zwei Jahren für diese Bindung"]
    else known)

inductive DocumentReview where
  | recorded (ref : PachtRef) (examinedAt : Moment) (documents : Form.Facts) (completeRelevantDeclarations : Evidence)
  | examinedAbsence (ref : PachtRef) (examinedAt : Moment) (lacksWriting : Evidence) (lacksText : Evidence)
  | unknown | disputed
  deriving Repr

def DocumentReview.satisfies (f : DocumentReview) (r : Review) (kind : Form.FormKind) : Guard :=
  match f with
  | .recorded ref t facts complete => r.atSameTime ref t sourceId (
    let binding := Guard.all [
      if facts.declarations.isContract then .top else gap sourceId "Formprüfung umfasst beide Vertragserklärungen",
      fact sourceId "Vertragserklärungen und rechtlich einschlägige Vertragsänderungen sind im vorgelegten Formbeleg vollständig geprüft"
        complete]
    if binding.established then .all [binding,Form.normForm {subject := r.ref.label, kind, origin := .statutory, facts}]
    else if binding.gaps.any (·.evidence == .disputed) then fact sourceId "Vollständigkeit der Formprüfung ist streitig" .disputed
    else gap sourceId "Vollständige Formprüfung des konkret bezeichneten Vertrags und seiner Änderungen")
  | .examinedAbsence ref t noWriting noText => r.atSameTime ref t sourceId
    (.deny (fact sourceId "Das vollständige Fehlen der konkret verlangten Form ist festgestellt"
      (if kind == .written then noWriting else noText)))
  | .unknown => gap sourceId "Form der zugeordneten Vertragserklärungen"
  | .disputed => fact sourceId "Form der zugeordneten Vertragserklärungen ist streitig" .disputed

structure LandFormCase where
  review : Review
  land : LandReview
  regime : RegimeReview
  duration : DurationReview
  documents : DocumentReview
  deriving Repr

def LandFormCase.formDefect (c : LandFormCase) : Guard := .any [
  .all [c.regime.requiredWriting c.review c.land,.deny (c.documents.satisfies c.review .written)],
  .all [c.regime.requiredText c.review c.land,.deny (c.documents.satisfies c.review .text)]]

def LandFormCase.deemedIndefinite (c : LandFormCase) : Guard := .all [
  c.duration.exceedsTwoYears c.review, c.formDefect]

def writingRule (c : LandFormCase) : Branch String :=
  branch "land-pacht-form" "transitional-writing" "Für diese Vertragsdauer ist im konkret bezeichneten Übergangsfall die frühere Schriftform maßgeblich."
    c.review [sourceId] (.all [c.duration.exceedsTwoYears c.review,c.regime.requiredWriting c.review c.land])

def textRule (c : LandFormCase) : Branch String :=
  branch "land-pacht-form" "text-required" "Für den über zwei Jahre geschlossenen Landpachtvertrag ist in dieser konkreten Falllage Textform maßgeblich."
    c.review [sourceId] (.all [c.duration.exceedsTwoYears c.review,c.regime.requiredText c.review c.land])

def indefiniteRule (c : LandFormCase) : Branch String :=
  branch "land-pacht-form" "indefinite" "Der Landpachtvertrag gilt wegen des bezeugten Formmangels für unbestimmte Zeit."
    c.review [sourceId] c.deemedIndefinite

namespace Examples

open PachtContracts.Examples (review parcel farmland)

private def transitional (t : Moment) : Review :=
  {review with asOf := t, conclusion := .occurred (calendarMidnight 2024 12 30)}
private def oldOrigin : OriginReview := ⟨parcel,.occurred (calendarMidnight 2024 12 30),.yes⟩
private def message : Form.DeclarationFacts := {
  actualDocument := .no, actualElectronicDocument := .no, readable := .yes, declarantNamed := .yes,
  declarationOnMedium := .yes, personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes,
  unchangedReproduction := .yes }
private def onlyText : Form.Facts := {
  declarations := .bilateral message message, jointNotarialRecording := .no,
  recordedOffer := .no, judicialSettlement := .no }
private def dates : FixedDays := ⟨(calendarMidnight 2025 1 1).day,(calendarMidnight 2028 1 1).day⟩
private def pacht (t : Moment) (history : List ChangedAgreement := []) : LandFormCase :=
  ⟨transitional t,{farmland with examinedAt := t},⟨parcel,t,.yes,some oldOrigin,some ⟨parcel,t,history,.yes⟩⟩,
    ⟨parcel,t,.found dates,.yes⟩,.recorded parcel t onlyText .yes⟩
private def last : Moment := {calendarMidnight 2026 7 1 with second := 86399}
private def first : Moment := calendarMidnight 2026 7 2
private def change : ChangedAgreement := ⟨parcel,.occurred (calendarMidnight 2025 5 10),.yes⟩
private def exactlyTwo : FixedDays := {dates with firstDateOutside := (calendarMidnight 2027 1 1).day}
private def withoutText : LandFormCase :=
  {pacht first with documents := .examinedAbsence parcel first .yes .yes}
private def openBy (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem landTransitionRetainsWritingThroughJulyFirstAndChangesEarlierOnAgreement :
    (writingRule (pacht last)).supported = true ∧ (indefiniteRule (pacht last)).supported = true ∧
    (textRule (pacht first)).supported = true ∧ (indefiniteRule (pacht first)).guard.established false = true ∧
    (writingRule (pacht (calendarMidnight 2025 5 9) [change])).supported = true ∧
    (textRule (pacht (calendarMidnight 2025 5 10) [change])).supported = true ∧
    openBy (textRule (pacht last [{change with ref := {parcel with agreement := "Andere Landpacht"}}])).guard = true := by decide

theorem theTwoYearThresholdAndConcreteTextFormAreSeparate :
    (indefiniteRule withoutText).supported = true ∧
    (indefiniteRule {withoutText with duration := {withoutText.duration with fixedDays := .found exactlyTwo}}).guard.established false = true ∧
    openBy (indefiniteRule {withoutText with documents := .unknown}).guard = true ∧
    (indefiniteRule (pacht first)).guard.established false = true := by decide

private def demo (id description : String) (c : LandFormCase) (results : List (Branch String)) : PackageCase :=
  ⟨"LF-" ++ id,description,results,c.review.asOf.tick?,[],
    ["Die rechtlich maßgebliche Formfrage und ein etwaiger Änderungszeitpunkt werden der konkreten Pachtakte zugeordnet."]⟩

def cases : List PackageCase := [
  demo "LETZTER-TAG-SCHRIFTFORM" "Die seit 2024 bestehende Landpacht ist unverändert. Am 1. Juli 2026 genügt die beurteilte Textform noch nicht."
    (pacht last) [writingRule (pacht last),indefiniteRule (pacht last)],
  demo "ERSTER-TAG-TEXTFORM" "Ab dem 2. Juli 2026 erfüllt derselbe konkret geprüfte Vertragsbestand die verlangte Textform."
    (pacht first) [textRule (pacht first),indefiniteRule (pacht first)],
  demo "AENDERUNG-VERFRUEHT-TEXTFORM" "Die einschlägige Änderung ist wirksam am 10. Mai 2025 vereinbart worden."
    (pacht (calendarMidnight 2025 5 10) [change]) [textRule (pacht (calendarMidnight 2025 5 10) [change])],
  demo "MEHR-ALS-ZWEI-JAHRE-FORMMANGEL" "Eine über zwei Jahre feste Landpacht ist nach geprüftem Aktenbestand ohne Textform abgeschlossen."
    withoutText [textRule withoutText,indefiniteRule withoutText],
  demo "GENAU-ZWEI-JAHRE" "Die rechtlich beurteilte Festzeit beträgt genau zwei Jahre."
    withoutText [indefiniteRule {withoutText with duration := {withoutText.duration with fixedDays := .found exactlyTwo}}],
  demo "DOKUMENTENLAGE-OFFEN" "Die vorgesehene gesetzliche Form ist festgestellt. Die Unterlagen zu ihrem tatsächlichen Vollzug bleiben offen."
    withoutText [indefiniteRule {withoutText with documents := .unknown}]
]

end Examples

def package : Package := ⟨"land-pacht-form","Form der Landpacht nach § 585a BGB",Examples.cases⟩

end GermanLegalLean.BGB.LandPachtForm
