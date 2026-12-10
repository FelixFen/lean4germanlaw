import GermanLegalLean.Statutes.BGB.PackageTravelLodging
import GermanLegalLean.Statutes.BGB.PackageTravelDefectNotification

namespace GermanLegalLean.BGB.PackageTravelAssistance

open PackageTravelContracts (Trip fact gap)
open PackageTravelChangeEvidence (Booking orderedAfter)
open PackageTravelDefectNotification (currentTravelLawApplies)
open PackageTravelLodging (ReturnObstacle)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev dutySource := "bgb.651q.1.1.prompt-adequate-assistance-when-traveller-in-difficulty"
abbrev informationSource := "bgb.651q.1.1.1.health-local-authorities-and-consular-information"
abbrev communicationsSource := "bgb.651q.1.1.2.assistance-with-remote-communications"
abbrev alternativeTravelSource := "bgb.651q.1.1.3.assistance-in-finding-other-travel-options"
abbrev replacementUnaffectedSource := "bgb.651q.1.1.replacement-services-under-651k-remain-unaffected"
abbrev expenseSource := "bgb.651q.2.1.actual-reasonable-expenses-for-culpably-self-caused-difficulty"

inductive Difficulty where
  | impededReturn (r : ReturnObstacle)
  | other (onset : Occurrence) (travellerInRelevantDifficulty : Evidence)
  | none (allRelevantDifficultiesExcluded : Evidence)
  | unknown | disputed
  deriving Repr

def Difficulty.withOnset (d : Difficulty) (b : Booking) (t : Trip) (test : Occurrence → Guard) : Guard :=
  match d with
  | .impededReturn r => .all [r.qualifies b t,test r.failure]
  | .other onset relevant => .all [
    .check "Der Beginn der konkreten Schwierigkeit ist bezeichnet" !onset.name.isEmpty,
    onset.observed t.asOf "Festgestellter Eintritt der anderen Schwierigkeit" [dutySource],
    fact dutySource "Der Reisende befindet sich aus diesem Grund in einer beistandsrelevanten Schwierigkeit" relevant,
    b.withConclusion t dutySource (fun concluded =>
      .check "Die Schwierigkeit betrifft den bereits begründeten Pauschalreisevertrag" (concluded.atTime ≤ onset.atTime)),
    test onset]
  | .none closed => fact dutySource "Eine beistandsrelevante Schwierigkeit liegt vor" (absentEvidence closed)
  | .unknown => gap dutySource "Rückbeförderungshindernis nach § 651k Abs. 4 oder andere beistandsrelevante Schwierigkeit"
  | .disputed => fact dutySource "Vorliegen einer beistandsrelevanten Schwierigkeit ist streitig" .disputed

structure Situation where
  contract : String
  traveller : String
  id : String
  difficulty : Difficulty
  involvesThisTravellerAndTrip : Evidence := .unknown
  deriving Repr

def Situation.withDuty (s : Situation) (b : Booking) (t : Trip) (test : Occurrence → Guard) : Guard := .all [
  currentTravelLawApplies b t dutySource,
  .check "Beistandsfall ist für genau den Reisenden und die Reise bezeichnet"
    (s.contract == b.contractId && s.traveller == t.traveller && !s.id.isEmpty),
  fact dutySource "Die festgestellte Schwierigkeit betrifft diese Person im konkreten Reiseverhältnis"
    s.involvesThisTravellerAndTrip,
  s.difficulty.withOnset b t test]

def Situation.assistanceOwed (s : Situation) (b : Booking) (t : Trip) : Guard :=
  s.withDuty b t (fun _ => .top)

inductive MeasureKind where
  | information (healthServices : Evidence) (localAuthorities : Evidence) (consularSupport : Evidence)
  | remoteCommunication (connection : String)
  | alternateTravelSearch (needs : String)
  | other (measure : String)
  deriving Repr

def MeasureKind.source : MeasureKind → String
  | .information .. => informationSource
  | .remoteCommunication _ => communicationsSource
  | .alternateTravelSearch _ => alternativeTravelSource
  | .other _ => dutySource

def MeasureKind.described (kind : MeasureKind) : Guard :=
  match kind with
  | .information health authority consular => .any [
    fact informationSource "Die im Fall einschlägigen Informationen betreffen geeignete Gesundheitsdienste" health,
    fact informationSource "Die im Fall einschlägigen Informationen betreffen Behörden vor Ort" authority,
    fact informationSource "Die im Fall einschlägigen Informationen betreffen konsularische Unterstützung" consular]
  | .remoteCommunication connection => .check "Die erforderliche Fernkommunikationsverbindung ist konkret bezeichnet" !connection.isEmpty
  | .alternateTravelSearch needs => .check "Anlass für die Suche nach anderen Reisemöglichkeiten ist bezeichnet" !needs.isEmpty
  | .other measure => .check "Andere geeignete Art der Unterstützung ist bezeichnet" !measure.isEmpty

structure Measure where
  situation : String
  id : String
  kind : MeasureKind
  appropriateForThisDifficulty : Evidence := .unknown
  deriving Repr

def Measure.appropriate (m : Measure) (s : Situation) (b : Booking) (t : Trip) : Guard := .all [
  s.assistanceOwed b t,
  .check "Die bezeichnete Maßnahme betrifft genau diesen Beistandsfall" (m.situation == s.id && !m.id.isEmpty),
  m.kind.described,
  fact m.kind.source "Die Maßnahme ist nach Art und Umfang angemessener Beistand in genau dieser Schwierigkeit"
    m.appropriateForThisDifficulty]

/-- § 651q imposes assistance without changing the independent replacement-service rule. -/
def Measure.leavesReplacementDutySeparate (m : Measure) (s : Situation) (b : Booking) (t : Trip) : Guard := .all [
  m.appropriate s b t,
  fact replacementUnaffectedSource "Aus dem Beistand folgt keine Verdrängung der selbständig zu prüfenden Ersatzleistungspflicht nach § 651k Abs. 3"
    .yes]

structure ProvidedAssistance where
  contract : String
  situation : String
  measure : String
  performer : String
  beneficiary : String
  providedAt : Occurrence
  providedForThisOrganiser : Evidence := .unknown
  provisionAfterOnsetAtSameTime : Evidence := .unknown
  legallyPromptForExactlyThisCircumstance : Evidence := .unknown
  deriving Repr

def ProvidedAssistance.performed (a : ProvidedAssistance) (m : Measure) (s : Situation) (b : Booking) (t : Trip) : Guard := .all [
  m.appropriate s b t,
  .check "Ausgeführte Maßnahme ist dem Reisenden, dem Vorgang und der verantwortlichen Person zugeordnet"
    (a.contract == b.contractId && a.situation == s.id && a.measure == m.id &&
      a.beneficiary == t.traveller && !a.performer.isEmpty && !a.providedAt.name.isEmpty),
  fact dutySource "Diese Maßnahme wurde als Leistung des zuständigen Veranstalters erbracht" a.providedForThisOrganiser,
  a.providedAt.observed t.asOf "Konkrete Beistandsmaßnahme ist erbracht" [dutySource],
  s.difficulty.withOnset b t fun onset =>
    orderedAfter dutySource "Leistung wurde aufgrund der eingetretenen konkreten Schwierigkeit erbracht"
      onset a.providedAt a.provisionAfterOnsetAtSameTime]

def ProvidedAssistance.prompt (a : ProvidedAssistance) (m : Measure) (s : Situation) (b : Booking) (t : Trip) : Guard := .all [
  a.performed m s b t,
  fact dutySource "Die konkrete Maßnahme wurde ohne schuldhaftes Zögern erbracht" a.legallyPromptForExactlyThisCircumstance]

structure Expenses where
  contract : String
  situation : String
  measure : String
  incurredBy : String
  outlay : Occurrence
  travellerCulpablyCausedExactCircumstances : Evidence := .unknown
  expenseActuallyIncurredForThisMeasure : Evidence := .unknown
  expenseAfterOnsetAtSameTime : Evidence := .unknown
  actuallyIncurredCents : Datum Nat
  reasonablePortionCents : Datum Nat
  limitsLegallyAssessedForExactItem : Evidence := .unknown
  deriving Repr

def Expenses.reimbursable (e : Expenses) (m : Measure) (s : Situation)
    (b : Booking) (t : Trip) : Guard := .all [
  m.appropriate s b t,
  .check "Die Aufwendung betrifft denselben Veranstalter und genau diese Unterstützung für diese Reise"
    (e.contract == b.contractId && e.situation == s.id && e.measure == m.id &&
      e.incurredBy == b.organiser && !e.outlay.name.isEmpty),
  e.outlay.observed t.asOf "Aufwendung des Veranstalters ist tatsächlich entstanden" [expenseSource],
  s.difficulty.withOnset b t fun onset =>
    orderedAfter expenseSource "Die Aufwendung entstand für die konkrete bereits bestehende Beistandslage"
      onset e.outlay e.expenseAfterOnsetAtSameTime,
  fact expenseSource "Der Reisende hat genau die Umstände, die diesen Beistand erfordern, schuldhaft selbst herbeigeführt"
    e.travellerCulpablyCausedExactCircumstances,
  fact expenseSource "Der konkrete Aufwand ist dem Veranstalter für genau diese Maßnahme tatsächlich entstanden"
    e.expenseActuallyIncurredForThisMeasure,
  fact expenseSource "Die Angemessenheit der konkret abgrenzbaren Aufwendung ist rechtlich bewertet"
    e.limitsLegallyAssessedForExactItem,
  e.actuallyIncurredCents.checked "Betrag der tatsächlich entstandenen Aufwendung" [expenseSource] fun actual =>
    e.reasonablePortionCents.checked "Davon rechtlich angemessener Betrag" [expenseSource] fun allowed =>
      if actual < allowed then fact expenseSource "Der als Teil ausgewiesene angemessene Betrag ist höher als die tatsächliche Aufwendung" .disputed
      else .check "Ein positiver tatsächlich entstandener angemessener Betrag ist ermittelt" (0 < allowed)]

def Expenses.amount (e : Expenses) (m : Measure) (s : Situation)
    (b : Booking) (t : Trip) : Option Nat :=
  if (e.reimbursable m s b t).established then e.reasonablePortionCents.value? else none

end GermanLegalLean.BGB.PackageTravelAssistance
