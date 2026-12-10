import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.StGB.TimeAndPlace

open BGB (Branch Package PackageCase)
open Std.Time (PlainDate)

abbrev noPunishmentWithoutLawSource := "stgb.1.1.punishability-determined-before-the-act"
abbrev timeOfActLawSource := "stgb.2.1.1.law-at-time-of-act"
abbrev changeDuringActSource := "stgb.2.2.1.law-at-end-of-act"
abbrev mildestLawSource := "stgb.2.3.1.mildest-law-after-later-change"
abbrev temporaryLawSource := "stgb.2.4.1.temporary-law-survives-expiry"
abbrev temporaryLawExceptionSource := "stgb.2.4.2.unless-otherwise-provided"
abbrev confiscationSource := "stgb.2.5.1.confiscation-follows-paragraphs-1-to-4"
abbrev measuresSource := "stgb.2.6.1.measures-by-law-at-decision"
abbrev territorialitySource := "stgb.3.1.domestic-acts"
abbrev flagSource := "stgb.4.1.german-ships-and-aircraft"
abbrev timeOfActSource := "stgb.8.1.time-of-conduct"
abbrev resultTimeIrrelevantSource := "stgb.8.2.time-of-result-irrelevant"
abbrev placeOfActSource := "stgb.9.1.1.place-of-conduct-or-result"
abbrev placeOfParticipationSource := "stgb.9.2.1.place-of-participation"
abbrev domesticParticipationSource := "stgb.9.2.2.domestic-participation-in-foreign-act"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-! ## §§ 1, 2, 8 Zeitliche Geltung -/

def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt

/-- Fassung einer Strafvorschrift. `severity` ordnet die Strafdrohung; `0` heißt: nicht mit Strafe bedroht. -/
structure Version where
  id : String
  inForceFrom : PlainDate
  severity : Nat
  temporary : Bool := false
  deriving Repr

/-- Die zu einem Tag geltende Fassung: die zuletzt in Kraft getretene. -/
def lawAt (versions : List Version) (day : PlainDate) : Option Version :=
  versions.foldl (fun best v =>
    if onOrBefore v.inForceFrom day then
      match best with
      | some b => if onOrBefore b.inForceFrom v.inForceFrom then some v else some b
      | none => some v
    else best) none

/-- Fassungen, die von der Beendigung der Tat bis zur Entscheidung gegolten haben. -/
def candidates (versions : List Version) (ended decision : PlainDate) : List Version :=
  match lawAt versions ended with
  | none => []
  | some atEnd => atEnd :: versions.filter fun v =>
      compare v.inForceFrom ended == .gt && onOrBefore v.inForceFrom decision

def mildest : List Version → Option Version
  | [] => none
  | v :: rest => match mildest rest with
    | some m => if m.severity < v.severity then some m else some v
    | none => some v

structure Prosecution where
  offence : String
  versions : List Version
  conductStart : PlainDate
  conductEnd : PlainDate
  resultDay : Option PlainDate := none
  decision : PlainDate
  temporaryOverride : Bool := false
  deriving Repr

def Prosecution.atEnd (p : Prosecution) : Option Version := lawAt p.versions p.conductEnd

def Prosecution.applicable (p : Prosecution) : Option Version :=
  match p.atEnd with
  | some v => if v.temporary && !p.temporaryOverride then some v
              else mildest (candidates p.versions p.conductEnd p.decision)
  | none => none

def Prosecution.punishableBeforeAct (p : Prosecution) : Guard :=
  .check "Die Strafbarkeit war gesetzlich bestimmt, bevor der Täter handelte"
    (match lawAt p.versions p.conductStart with | some v => v.severity > 0 | none => false)

def Prosecution.appliedLaw (p : Prosecution) (id : String) : Guard := .all [
  p.punishableBeforeAct,
  .check "Die Handlung liegt vor der Entscheidung" (onOrBefore p.conductEnd p.decision),
  .check s!"Anzuwenden ist die Fassung {id}" (match p.applicable with | some v => v.id == id | none => false)]

def Prosecution.punishable (p : Prosecution) : Guard := .all [
  p.punishableBeforeAct,
  .check "Die anzuwendende Fassung bedroht die Tat mit Strafe"
    (match p.applicable with | some v => v.severity > 0 | none => false)]

def Prosecution.measuresLaw (p : Prosecution) : Option Version := lawAt p.versions p.decision

/-! ## §§ 3, 4, 9 Örtliche Geltung -/

structure Place where
  actor : String
  conductInGermany : Evidence := .unknown
  resultInGermany : Evidence := .unknown
  intendedResultInGermany : Evidence := .unknown
  onGermanShipOrAircraft : Evidence := .unknown
  deriving Repr

def Place.domestic (p : Place) : Guard := .all [
  .check "Der Täter ist bezeichnet" !p.actor.isEmpty,
  .any [
    fact placeOfActSource "Der Täter hat im Inland gehandelt oder hätte dort handeln müssen" p.conductInGermany,
    fact placeOfActSource "Der zum Tatbestand gehörende Erfolg ist im Inland eingetreten" p.resultInGermany,
    fact placeOfActSource "Der Erfolg sollte nach der Vorstellung des Täters im Inland eintreten" p.intendedResultInGermany]]

def Place.germanLaw (p : Place) : Guard := .any [
  p.domestic,
  fact flagSource "Die Tat ist auf einem Schiff oder Luftfahrzeug unter deutscher Flagge begangen" p.onGermanShipOrAircraft]

structure Participation where
  participant : String
  principalActDomestic : Evidence := .unknown
  participantActedInGermany : Evidence := .unknown
  intendedPlaceInGermany : Evidence := .unknown
  punishableAtForeignScene : Evidence := .unknown
  deriving Repr

def Participation.domestic (p : Participation) : Guard := .all [
  .check "Der Teilnehmer ist bezeichnet" !p.participant.isEmpty,
  .any [
    fact placeOfParticipationSource "Die Haupttat ist im Inland begangen" p.principalActDomestic,
    fact placeOfParticipationSource "Der Teilnehmer hat im Inland gehandelt oder hätte dort handeln müssen"
      p.participantActedInGermany,
    fact placeOfParticipationSource "Die Tat sollte nach der Vorstellung des Teilnehmers im Inland begangen werden"
      p.intendedPlaceInGermany]]

/-- § 9 Abs. 2 Satz 2: die Strafbarkeit am ausländischen Tatort (`punishableAtForeignScene`) geht nicht ein. -/
def Participation.germanLaw (p : Participation) : Guard := p.domestic

/-! ## Fallbefunde -/

def Prosecution.findings (p : Prosecution) : List (Branch String) :=
  let chosen := match p.applicable with | some v => v.id | none => "keine"
  let measures := match p.measuresLaw with | some v => v.id | none => "keine"
  [⟨"stgb-1-2-punishable", [noPunishmentWithoutLawSource, timeOfActLawSource, changeDuringActSource, mildestLawSource,
      temporaryLawSource, timeOfActSource], p.offence,
     "Die Tat kann bestraft werden", p.punishable, none⟩,
   ⟨"stgb-2-applied-law", [timeOfActLawSource, changeDuringActSource, mildestLawSource, temporaryLawSource,
      temporaryLawExceptionSource, confiscationSource, resultTimeIrrelevantSource], p.offence,
     s!"Strafe, Nebenfolgen und Einziehung richten sich nach der Fassung {chosen}", p.appliedLaw chosen, none⟩,
   ⟨"stgb-2-6-measures", [measuresSource], p.offence,
     s!"Über Maßregeln wird nach der Fassung {measures} entschieden",
     .all [p.punishableBeforeAct, .check "Zur Zeit der Entscheidung gilt eine Fassung" p.measuresLaw.isSome], none⟩]

def Place.findings (p : Place) : List (Branch String) :=
  [⟨"stgb-3-4-9-german-law", [territorialitySource, flagSource, placeOfActSource], p.actor,
     "Das deutsche Strafrecht gilt für die Tat", p.germanLaw, none⟩]

def Participation.findings (p : Participation) : List (Branch String) :=
  [⟨"stgb-9-2-german-law", [territorialitySource, placeOfParticipationSource, domesticParticipationSource], p.participant,
     "Das deutsche Strafrecht gilt für die Teilnahme", p.germanLaw, none⟩]

namespace Examples

private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : PlainDate :=
  PlainDate.ofYearMonthDayClip y m d

def old : Version := ⟨"F2020", day 2020 1 1, 3, false⟩
def harsher : Version := ⟨"F2025", day 2025 7 1, 5, false⟩
def milder : Version := ⟨"F2026", day 2026 4 1, 2, false⟩
def repealed : Version := ⟨"Aufhebung2026", day 2026 4 1, 0, false⟩
def pandemicRule : Version := ⟨"Zeitgesetz2025", day 2025 1 1, 2, true⟩
def pandemicEnd : Version := ⟨"Auslaufen2025", day 2025 12 31, 0, false⟩

def fraud : Prosecution :=
  ⟨"Betrug", [old, harsher, milder], day 2025 3 1, day 2025 3 1, some (day 2025 9 1), day 2026 6 1, false⟩

def lateHarsher : Prosecution := { fraud with versions := [old, harsher], decision := day 2026 6 1 }

def continuing : Prosecution :=
  { fraud with versions := [old, harsher], conductEnd := day 2025 8 1, decision := day 2025 12 1 }

def decriminalised : Prosecution := { fraud with versions := [old, repealed] }

def retroactive : Prosecution :=
  { fraud with versions := [harsher], conductStart := day 2025 3 1, conductEnd := day 2025 3 1 }

def quarantine : Prosecution :=
  ⟨"Verstoß gegen Zeitgesetz", [pandemicRule, pandemicEnd], day 2025 5 1, day 2025 5 1, none, day 2026 2 1, false⟩

theorem law_at_end_of_act_governs_without_later_change :
    lateHarsher.applicable.map (·.id) = some "F2020" ∧ (lateHarsher.appliedLaw "F2020").established := by decide

theorem change_during_the_act_applies_law_at_its_end :
    continuing.applicable.map (·.id) = some "F2025" := by decide

theorem milder_change_before_decision_applies :
    fraud.applicable.map (·.id) = some "F2026" ∧ fraud.punishable.established := by decide

theorem repeal_before_decision_ends_punishability :
    decriminalised.applicable.map (·.id) = some "Aufhebung2026" ∧ decriminalised.punishable.established false := by decide

theorem no_punishment_without_prior_law :
    retroactive.punishable.established false := by decide

theorem temporary_law_survives_its_expiry_unless_provided_otherwise :
    quarantine.punishable.established ∧
    ({ quarantine with temporaryOverride := true } : Prosecution).punishable.established false := by decide

theorem time_of_result_does_not_change_the_applicable_law (p : Prosecution) (r : Option PlainDate) :
    ({ p with resultDay := r } : Prosecution).applicable = p.applicable := rfl

theorem measures_follow_the_law_at_decision :
    lateHarsher.measuresLaw.map (·.id) = some "F2025" := by decide

def shooter : Place := ⟨"Grenzschütze",.no,.yes,.yes,.no⟩

theorem result_or_intended_result_in_germany_suffices :
    shooter.germanLaw.established ∧
    ({ shooter with resultInGermany := .no } : Place).germanLaw.established ∧
    ({ shooter with resultInGermany := .no, intendedResultInGermany := .no } : Place).germanLaw.established false ∧
    ({ shooter with resultInGermany := .no, intendedResultInGermany := .no, onGermanShipOrAircraft := .yes } : Place).germanLaw.established
    := by decide

def helper : Participation := ⟨"Gehilfe in Köln",.no,.yes,.no,.no⟩

theorem domestic_participation_in_a_foreign_act_is_covered_even_if_not_punishable_there (e : Evidence) :
    ({ helper with punishableAtForeignScene := e } : Participation).germanLaw = helper.germanLaw ∧
    helper.germanLaw.established := by
  exact ⟨rfl, by decide⟩

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"stgb-" ++ id, description, findings, none, [],
    ["Die Fassungen sind synthetisch; ihre Schwere ist als Rang festgestellt, nicht aus dem Gesetzestext abgeleitet."]⟩

def cases : List PackageCase := [
  demo "2-milder-later" "Nach der Tat wird die Strafdrohung erst verschärft und vor dem Urteil gemildert."
    fraud.findings,
  demo "2-harsher-later" "Die Strafdrohung wird nach der Tat verschärft."
    lateHarsher.findings,
  demo "2-2-continuing" "Die Tat dauert über eine Verschärfung hinaus an."
    continuing.findings,
  demo "2-3-repealed" "Die Strafvorschrift wird vor dem Urteil aufgehoben."
    decriminalised.findings,
  demo "1-retroactive" "Die Handlung lag vor dem Inkrafttreten der Strafvorschrift."
    retroactive.findings,
  demo "2-4-temporary" "Verstoß gegen ein befristetes Gesetz, das vor dem Urteil ausläuft."
    quarantine.findings,
  demo "2-4-exception" "Das Auslaufgesetz bestimmt, dass Altfälle nicht mehr verfolgt werden."
    (Prosecution.findings { quarantine with temporaryOverride := true }),
  demo "9-1-result-in-germany" "Ein Schuss über die Grenze trifft im Inland."
    shooter.findings,
  demo "4-flag" "Die Tat geschieht im Ausland an Bord eines Schiffs unter deutscher Flagge."
    (Place.findings { shooter with resultInGermany := .no, intendedResultInGermany := .no, onGermanShipOrAircraft := .yes }),
  demo "3-foreign" "Handlung und Erfolg liegen vollständig im Ausland."
    (Place.findings { shooter with resultInGermany := .no, intendedResultInGermany := .no }),
  demo "9-2-domestic-helper" "Ein Gehilfe unterstützt von Köln aus eine Auslandstat, die am Tatort straflos ist."
    helper.findings
]

end Examples

def package : Package :=
  ⟨"time-and-place","Gesetzlichkeit, zeitliche und örtliche Geltung nach §§ 1–4, 8, 9 StGB",Examples.cases⟩

end GermanLegalLean.StGB.TimeAndPlace
