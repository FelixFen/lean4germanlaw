import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.LimitationSuspension
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.AvoidanceDeadlineAdjustments

open AvoidanceGrounds (Facts Ground Moment annualStart annualStartGuard)
open Deadlines (Date)

abbrev calculatedSource := "bgb.124.2.2.suspension-reference"
abbrev ClockDay := LimitationSuspension.DayFact
abbrev MinimumCause := LimitationEffects.MinimumCause

structure DeadlineIdentity where
  declaration : String
  declarant : String
  ground : Ground
  issued : Moment
  trigger : Moment
  assessment : Moment
  deriving Repr

private def sameMoment (a b : Moment) : Bool := compare a.day b.day == .eq && a.second.val == b.second.val

def DeadlineIdentity.belongsTo (f : DeadlineIdentity) (act : Facts) : Guard :=
  let exact := !f.declaration.isEmpty && !f.declarant.isEmpty && f.declaration == act.declaration &&
    f.declarant == act.declarant && f.ground == act.challenge.ground &&
    act.issued.when?.any (sameMoment f.issued) && (annualStart act.challenge).1.when?.any (sameMoment f.trigger) &&
    sameMoment f.assessment act.asOf
  if exact then .check "Aktenzuordnung zu Erklärung, Anfechtungsgrund, Entstehung, Fristauslöser und Bewertung" true
  else .fact "Fristenakte für genau diese Erklärung und ihren Anfechtungssachverhalt fehlt" .unknown [calculatedSource]

structure ForcePeriod where
  id : String
  obstructionStart : ClockDay := .unknown
  exclusiveEnd : ClockDay := .unknown
  lastSixMonthsBegin : ClockDay := .unknown
  higherForcePreventedExercise : Evidence := .unknown
  inLegallyRelevantWindow : Evidence := .unknown
  concernsThisChallenge : Evidence := .unknown
  deriving Repr

structure MinimumPeriod where
  id : String
  cause : MinimumCause
  appliesCorrespondinglyToThisChallenge : Evidence := .unknown
  protectedConditionExistedInTime : Evidence := .unknown
  deriving Repr

structure Docket where
  identity : DeadlineIdentity
  forcePeriods : List ForcePeriod := []
  minima : List MinimumPeriod := []
  completeThroughAssessment : Evidence := .unknown
  calendarNormalizationProved : Evidence := .unknown
  interactionResolved : Evidence := .unknown
  statutoryDeclarationPlace : Option String := none
  placeApplicable : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  maxCalendarDays : Nat := 800
  maxWorkdayShift : Nat := 7
  deriving Repr

private def upperBounded (d : ClockDay) (upper : Date) : ClockDay := match d with
  | .known date => if (compare date upper).isLE then .known date else .unknown
  | other => other

def ForcePeriod.episode (period : ForcePeriod) (facts : Facts) (normalization : Evidence) : LimitationSuspension.Episode :=
  let matching : LimitationSuspension.Scope := ⟨facts.declaration, facts.declaration,
    period.concernsThisChallenge, facts.applicableLaw⟩
  let episode := LimitationSuspension.forceMajeure matching
    (upperBounded period.obstructionStart facts.asOf.day)
    (upperBounded period.exclusiveEnd (facts.asOf.day.addDays 1))
    period.lastSixMonthsBegin period.higherForcePreventedExercise period.inLegallyRelevantWindow
  let refs := episode.start.sources
  { episode with start := { episode.start with
      id := "124-force-period-" ++ period.id,
      guard := .all [episode.start.guard, .check "Hemmungsvorgang bezeichnet" !period.id.isEmpty,
        .fact "Untertägige Vorgänge und Grenzen sind rechtlich auf ganze Kalendertage eingeordnet" normalization refs] } }

def MinimumPeriod.claim (period : MinimumPeriod) (facts : Facts) : LimitationEffects.MinimumFacts := {
  claim := facts.declaration
  asOf := facts.asOf.day
  cause := period.cause
  duration := .sixMonths .yes
  limitationApplies := period.appliesCorrespondinglyToThisChallenge
  ordinaryCalendarEndApplies := .yes }

def MinimumPeriod.evaluate (period : MinimumPeriod) (facts : Facts) (normalization : Evidence) :
    Branch LimitationEffects.Effect :=
  let original := LimitationEffects.minimumRule (period.claim facts)
  { original with
    id := "124-" ++ period.id
    guard := .all [original.guard, .check "Ablaufhemmungsvorgang bezeichnet" !period.id.isEmpty,
      .fact "Qualifizierter Schutzgrund bestand bereits vor dem rechtlich maßgeblichen Fristablauf"
        period.protectedConditionExistedInTime original.sources,
      .fact "Sechsmonatige Untergrenze verwendet rechtlich normalisierte Kalenderdaten" normalization original.sources] }

inductive EndResult where
  | dated (originalLast countedLast protectedLast deadline : Date)
  | pending (reason : String)
  deriving Repr

private def later (a b : Date) : Date := if (compare a b).isLE then b else a

private def minimumEnd (baseline : Date) (floors : List (Branch LimitationEffects.Effect)) : Except String Date :=
  floors.foldlM (fun boundary floor =>
    if floor.guard.established false then pure boundary
    else if !floor.supported then throw s!"Ablaufhemmung nicht abschließend belegt ({floor.id})."
    else match floor.outcome with
      | .minimum (some date) => pure (later boundary date)
      | .minimum none => throw s!"Laufende Ablaufhemmung. Der mögliche spätere Endtag bleibt offen ({floor.id})."
      | _ => throw s!"Relevante Ablaufuntergrenze nicht festgestellt ({floor.id}).") baseline

private def scopeGuard (f : Facts) (docket : Docket) : Guard :=
  .all [annualStartGuard f, docket.identity.belongsTo f]

private def clockGap (issue : LimitationSuspension.ClockIssue) (limit : Nat) : String :=
  match issue with
  | .baseline => "Die Ausgangsgrenzen ergeben keine berechenbare positive Fristspanne."
  | .historyUnknown => "Vollständigkeit der Hemmungs- und Ablaufhemmungsakte ist ungeklärt."
  | .historyDisputed => "Die Angaben zur Vollständigkeit der Hemmungsakte widersprechen einander."
  | .reversed _ => "Ein belegtes Hemmungsende liegt vor dem dazu angegebenen Beginn."
  | .pending _ => "Beginn, Voraussetzungen oder Ende eines fristrelevanten Hemmungsabschnitts sind ungeklärt."
  | .horizon => s!"Die Prüfung hat ihre Grenze von {limit} Kalendertagen erreicht."
  | .floorUnknown | .floorInteraction => "Die Wechselwirkung mit einer vorgeschalteten Mindestgrenze bleibt offen."

def annualAdjustment (f : Facts) (docket : Docket) : EndResult :=
  if !(scopeGuard f docket).established then .pending "Fristauslöser oder Aktenzuordnung ungeklärt."
  else if docket.calendarNormalizationProved != .yes then .pending "Rechtliche Einordnung der Tagesgrenzen ungeklärt."
  else Id.run do
    let trigger := docket.identity.trigger.day
    let .ok initial := Deadlines.periodEnd trigger .event (.years 1) |
      return .pending "Gesetzliches Ausgangsende der Jahresfrist ungeklärt."
    let input : LimitationSuspension.ClockInput := ⟨f.declaration, trigger.addDays 1, initial.lastDay.addDays 1,
      docket.completeThroughAssessment, docket.maxCalendarDays⟩
    let episodes := docket.forcePeriods.map (fun period => period.episode f docket.calendarNormalizationProved)
    let clockResult := LimitationSuspension.computeClock input episodes
    let .closed firstAfter _ := clockResult |
      return .pending (match clockResult with
        | .openClock issue _ => clockGap issue input.maxDays
        | .closed .. => "Geschlossenes Fristkonto ist nicht nachgewiesen.")
    let counted := firstAfter.subDays 1
    let floors := docket.minima.map (fun minimum => minimum.evaluate f docket.calendarNormalizationProved)
    let floorResult := minimumEnd counted floors
    let .ok protectedLast := floorResult |
      return .pending (match floorResult with | .error issue => issue | .ok _ => "Ablaufhemmung ungeklärt.")
    if compare protectedLast counted == .gt && episodes.any (fun episode => !episode.start.guard.established false) &&
        docket.interactionResolved != .yes then
      return .pending "Wechselwirkung des maßgeblichen Sechsmonatsfensters mit der Ablaufuntergrenze ungeklärt."
    if docket.placeApplicable != .yes then return .pending "Rechtlich maßgeblicher Ort für § 193 ungeklärt."
    let adjusted := Deadlines.adjustEnd .period ⟨protectedLast, [calculatedSource]⟩
      (.declaration docket.statutoryDeclarationPlace) docket.holidays docket.maxWorkdayShift
    match adjusted.adjusted.final with
    | .ok day => return .dated initial.lastDay counted protectedLast day
    | .error _ => return .pending "Werktag oder maßgeblicher Feiertagskalender noch ungeklärt."

def adjustedFacts (f : Facts) (docket : Docket) : Facts :=
  let endSetting := match annualAdjustment f docket with
    | .dated _ _ _ day => AvoidanceGrounds.EndSetting.determined day .yes
    | .pending _ => .unknown
  { f with challenge := { f.challenge with finalAnnualEnd := endSetting } }

def assessmentRules (f : Facts) (docket : Docket) : List (Branch String) :=
  let scope := scopeGuard f docket
  let review := Guard.all [scope,
    .fact "Zeitakte zu §§ 206, 210 und 211 bis zur Bewertung vollständig" docket.completeThroughAssessment [calculatedSource],
    .fact "Tagesgrenzen für die ausgewerteten Ereignisse rechtlich bestimmt" docket.calendarNormalizationProved [calculatedSource],
    .fact "Maßgeblicher Ort für § 193 rechtlich bestimmt" docket.placeApplicable [calculatedSource]]
  let set := adjustedFacts f docket
  let endFinding : Branch String := match annualAdjustment f docket with
    | .dated ordinary counted protectedLast day =>
      ⟨"124-adjusted-annual-end", [calculatedSource], f.declaration,
        s!"Letzter Anfechtungstag {Deadlines.dateText day}. Regulär {Deadlines.dateText ordinary}. Nach Hemmung {Deadlines.dateText counted}. Mit Ablaufuntergrenze {Deadlines.dateText protectedLast}.",
        review, none⟩
    | .pending reason => ⟨"124-adjusted-annual-end", [calculatedSource], f.declaration, reason,
        .all [scope, .fact reason .unknown [calculatedSource]], none⟩
  let annotate (branch : Branch AvoidanceGrounds.Outcome) :=
    { branch.map (·.text) with sources := calculatedSource :: branch.sources }
  let periods := docket.forcePeriods.map fun fact =>
    let start := (fact.episode f docket.calendarNormalizationProved).start
    { start.map (fun first => match first with
        | .known date => s!"Hemmung wegen höherer Gewalt ab {Deadlines.dateText date}."
        | _ => "Beginn der Hemmung wegen höherer Gewalt ist zu bestimmen.") with
      guard := .all [scope, start.guard] }
  let minima := docket.minima.flatMap fun fact =>
    let minimum := fact.evaluate f docket.calendarNormalizationProved
    let exception := LimitationEffects.proceduralException (fact.claim f)
    [ { minimum.map (fun effect => match effect with
        | .minimum (some endDay) => s!"Ablauf der Jahresfrist frühestens am {Deadlines.dateText endDay} vor § 193."
        | _ => "Ablaufhemmung dauert bis zum Bewertungszeitpunkt. Der spätere Mindestablauf bleibt offen.") with
        guard := .all [scope, minimum.guard] },
      { exception.map (·.text) with
        id := "124-procedural-exclusion-" ++ fact.id
        guard := .all [scope, exception.guard] }]
  [endFinding, annotate (AvoidanceGrounds.annualTimelyRule set),
    annotate (AvoidanceGrounds.annualBarRule set), (AvoidanceGrounds.tenYearBarRule f).map (·.text)] ++ periods ++ minima

namespace Examples

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

private def date26 := day 2026
private def date27 := day 2027

private def trigger : Moment := ⟨date26 1 12, 43200⟩
private def issued : Moment := ⟨day 2018 1 15, 43200⟩
private def assessment : Moment := ⟨date27 1 20, 60000⟩

private def facts : Facts := {
  declaration := "Erklärung E", declarant := "Person P", audience := .specified "Empfänger G",
  asOf := assessment, issued := .occurred issued, applicableLaw := .yes,
  fraud := {
    deceptiveConduct := .yes, intentionallyDeceived := .yes, causedDeclaration := .yes,
    actor := .attributableToRecipient },
  challenge := {
    ground := .fraud, fraudDiscovered := .occurred trigger,
    declarationEffective := .occurred ⟨date27 1 18, 36000⟩, finalTenYearEnd := .ordinary .yes } }

private def holidays : Deadlines.Holidays :=
  [⟨date27 1 12, "Berlin", .no⟩, ⟨date27 1 15, "Berlin", .no⟩, ⟨date27 1 18, "Berlin", .no⟩,
   ⟨date27 4 20, "Berlin", .no⟩, ⟨date27 4 26, "Berlin", .no⟩]

private def ordinary : Docket := {
  identity := ⟨facts.declaration, facts.declarant, .fraud, issued, trigger, assessment⟩,
  completeThroughAssessment := .yes, calendarNormalizationProved := .yes,
  statutoryDeclarationPlace := some "Berlin", placeApplicable := .yes, holidays }

private def firstForce : ForcePeriod :=
  ⟨"F1", .known (date26 12 1), .known (date26 12 4), .known (date26 7 13), .yes, .yes, .yes⟩
private def secondForce : ForcePeriod := { firstForce with
  id := "F2"
  obstructionStart := .known (date26 12 3)
  exclusiveEnd := .known (date26 12 7) }
private def suspended : Docket := { ordinary with forcePeriods := [firstForce, secondForce] }

private def capacity : MinimumPeriod := ⟨"Vertretung", LimitationEffects.MinimumCause.capacity .limited .yes .no
  .absentThroughAssessment (.known (date26 10 20)), .yes, .yes⟩
private def proceduralCapacity : MinimumPeriod := { capacity with
  cause := .capacity .limited .yes .yes .absentThroughAssessment (.known (date26 10 20)) }
private def estate : MinimumPeriod := ⟨"Nachlass", .estate .yes
  (.known (date26 11 2)) .absentThroughAssessment (.known (date26 10 26)), .yes, .yes⟩
private def unknownEstate : MinimumPeriod := { estate with
  cause := .estate .yes (.known (date26 11 2)) .absentThroughAssessment .unknown }
private def protectedDocket : Docket := { ordinary with minima := [capacity, estate] }

private def expiresAt (f : Facts) (docket : Docket) (expected : Date) : Bool :=
  match annualAdjustment f docket with
  | .dated _ _ _ finalDay => compare finalDay expected == .eq
  | .pending _ => false

private def openEnd (f : Facts) (docket : Docket) : Bool :=
  match annualAdjustment f docket with | .pending _ => true | .dated .. => false

private def timely (f : Facts) (docket : Docket) : Bool :=
  (AvoidanceGrounds.annualTimelyRule (adjustedFacts f docket)).supported

private def earlierAbsolute : Facts := { facts with issued := .occurred ⟨day 2017 1 15, 6000⟩ }
private def absoluteDocket : Docket := { suspended with
  identity := { suspended.identity with issued := ⟨day 2017 1 15, 6000⟩ } }

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem overlappingSuspensionsOnlyCountOnce :
    expiresAt facts ordinary (date27 1 12) = true ∧
    expiresAt facts { ordinary with forcePeriods := [firstForce] } (date27 1 15) = true ∧
    expiresAt facts suspended (date27 1 18) = true ∧
    timely facts ordinary = false ∧
    timely facts suspended = true := by decide

theorem protectiveFloorsAreNotSuspensionsAndDoNotAccumulate :
    expiresAt facts { ordinary with minima := [capacity] } (date27 4 20) = true ∧
    expiresAt facts { ordinary with minima := [proceduralCapacity] } (date27 1 12) = true ∧
    expiresAt facts protectedDocket (date27 4 26) = true ∧
    expiresAt facts { ordinary with minima := [{ capacity with protectedConditionExistedInTime := .no }] }
      (date27 1 12) = true := by decide

theorem openAndForeignFactsDoNotSetADeadline :
    openEnd facts { ordinary with identity := { ordinary.identity with declaration := "Andere Erklärung" } } = true ∧
    openEnd facts { ordinary with completeThroughAssessment := .unknown } = true ∧
    openEnd facts { ordinary with forcePeriods := [{ firstForce with exclusiveEnd := .unknown }] } = true ∧
    openEnd facts { ordinary with minima := [unknownEstate] } = true ∧
    openEnd facts { protectedDocket with forcePeriods := [firstForce] } = true := by decide

theorem resultingAnnualTimelinessDoesNotChangeTheTenYearBar :
    expiresAt earlierAbsolute absoluteDocket (date27 1 18) = true ∧
    (AvoidanceGrounds.tenYearBarRule earlierAbsolute).supported = true ∧
    (AvoidanceGrounds.annualTimelyRule (adjustedFacts earlierAbsolute absoluteDocket)).guard.established false = true := by decide

private def weekendFacts : Facts := { facts with challenge := { facts.challenge with
  fraudDiscovered := .occurred ⟨date26 1 16, 43200⟩ } }
private def weekendDocket : Docket := { ordinary with
  identity := { ordinary.identity with trigger := ⟨date26 1 16, 43200⟩ } }

theorem nonworkingDayAfterTheAdjustedCalendarBound :
    expiresAt weekendFacts weekendDocket (date27 1 18) = true ∧
    openEnd weekendFacts { weekendDocket with holidays := [] } = true ∧
    timely weekendFacts weekendDocket = true := by decide

private def demo (id description : String) (f : Facts) (docket : Docket) : PackageCase :=
  ⟨id, description, assessmentRules f docket, f.asOf.tick?, [], []⟩

def cases : List PackageCase := [
  demo "ada-ordinary" "Entdeckung am 12.1.2026. Die vollständige Akte belegt keinen Anpassungstatbestand. Zugang am 18.1.2027." facts ordinary,
  demo "ada-force-single" "Eine als höhere Gewalt vorgegebene Verhinderung schließt drei rechtlich bestimmte Tage aus der Jahresfrist aus." facts
    { ordinary with forcePeriods := [firstForce] },
  demo "ada-force-overlap" "Zwei belegte Hindernisse überschneiden sich. Die gemeinsam erfassten Tage werden einmal abgezogen." facts suspended,
  demo "ada-force-open" "Zeitpunkt des Wegfalls der höheren Gewalt offen. Der Endtag bleibt offen." facts
    { ordinary with forcePeriods := [{ firstForce with exclusiveEnd := .unknown }] },
  demo "ada-capacity-floor" "Die belegt rechtzeitig eingetretene Schutzlage endet mit Behebung des Vertretungsmangels am 20.10.2026." facts
    { ordinary with minima := [capacity] },
  demo "ada-procedural-exclusion" "Die beschränkt geschäftsfähige Person ist insoweit prozessfähig. § 210 Abs. 2 greift ein." facts
    { ordinary with minima := [proceduralCapacity] },
  demo "ada-parallel-minima" "Zwei Ablaufuntergrenzen. Beim Nachlass liegt die mögliche Geltendmachung durch Vertretung zeitlich vor der Annahme der Erbschaft." facts protectedDocket,
  demo "ada-parallel-interaction-open" "Für die Wechselwirkung zwischen dem letzten Sechsmonatsfenster und der Ablaufuntergrenze fehlt eine Beurteilung." facts
    { protectedDocket with forcePeriods := [firstForce] },
  demo "ada-other-declaration" "Die Zeitakte ist einer anderen Erklärung zugeordnet." facts
    { ordinary with identity := { ordinary.identity with declaration := "Andere Erklärung" } },
  demo "ada-absolute-cutoff" "Die Jahresfrist erreicht den Zugangstag. Die eigenständige Zehnjahresgrenze ist vorher erreicht." earlierAbsolute absoluteDocket,
  demo "ada-weekend-end" "Das rechnerische Fristende fällt auf einen Sonnabend. Der als Werktag festgestellte Montag ist maßgeblich." weekendFacts weekendDocket,
  demo "ada-weekend-holiday-open" "Ein Feiertagsbefund für den ersten möglichen Werktag fehlt." weekendFacts { weekendDocket with holidays := [] }]

end Examples

def package : Package :=
  ⟨"avoidance-deadline-adjustments", "Anpassung der Anfechtungsfrist (§ 124 Abs. 2 Satz 2 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.AvoidanceDeadlineAdjustments
