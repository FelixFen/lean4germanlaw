import GermanLegalLean.Statutes.BGB.PurchaseDefectRemediesAndLimitation

namespace GermanLegalLean.BGB.RepurchaseRights

open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence)

abbrev exerciseSource := "bgb.456.1.1.repurchase-created-by-exercise"
abbrev formSource := "bgb.456.1.2.no-original-sale-form-for-exercise"
abbrev priceSource := "bgb.456.2.1.original-price-in-doubt"
abbrev deliverySource := "bgb.457.1.1.return-item-and-accessories"
abbrev impairmentSource := "bgb.457.2.1.prior-impairment-or-substantial-alteration"
abbrev minorSource := "bgb.457.2.2.no-reduction-for-listed-minor-or-faultless-change"
abbrev thirdRightSource := "bgb.458.1.remove-rights-created-by-earlier-disposition"
abbrev equivalentSource := "bgb.458.2.equivalent-enforcement-arrest-insolvency-disposition"
abbrev expensesSource := "bgb.459.1.increased-value-expense-compensation"
abbrev removalSource := "bgb.459.2.remove-installed-equipment"
abbrev assessedDamageSource := "bgb.460.1.assessed-price-excludes-listed-impairment-liability"
abbrev assessedExpensesSource := "bgb.460.1.assessed-price-excludes-expense-compensation"
abbrev collectiveSource := "bgb.461.1.joint-right-exercised-as-a-whole"
abbrev remainingSource := "bgb.461.2.remaining-holders-may-exercise-whole-right"
abbrev landDeadlineSource := "bgb.462.1.thirty-years-for-land"
abbrev otherDeadlineSource := "bgb.462.1.three-years-for-other-subjects"
abbrev alternativeDeadlineSource := "bgb.462.2.determined-deadline-replaces-statutory-deadline"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨"repurchase-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

structure Reservation where
  originalPurchase : String
  id : String
  item : String
  originalSeller : String
  originalBuyer : String
  agreed : DatedOccurrence
  initialPurchase : Occurrence
  asOf : Tick
  appliedEdition : Evidence := .unknown
  initialSaleEffective : Evidence := .unknown
  repurchaseRightReservedInSale : Evidence := .unknown
  deriving Repr

def Reservation.subject (r : Reservation) : String := s!"{r.originalPurchase}, Wiederkaufsrecht {r.id} betreffend {r.item}"

def Reservation.scope (r : Reservation) (src : String) : Guard := .all [
  .check "Ursprünglicher Kauf, Wiederkaufsrecht, Gegenstand und verschiedene ursprüngliche Parteien sind bezeichnet"
    (!r.originalPurchase.isEmpty && !r.id.isEmpty && !r.item.isEmpty && !r.initialPurchase.name.isEmpty &&
      !r.originalSeller.isEmpty && !r.originalBuyer.isEmpty && r.originalSeller != r.originalBuyer),
  r.initialPurchase.observed r.asOf "Ursprünglicher Kauf" [src],
  r.agreed.scope r.asOf "Vereinbarung des konkret bezeichneten Wiederkaufsvorbehalts" src,
  .fact "Zeitlicher Anwendungsbereich der gepinnten Normfassung ist für den konkreten Kauf bestimmt" r.appliedEdition [src],
  .fact "Konkreter ursprünglicher Kauf ist einschließlich seiner Voraussetzungen und Form wirksam" r.initialSaleEffective [src],
  .fact "Der bezeichnete Wiederkaufsvorbehalt wurde als Bestandteil dieses Kaufvertrags rechtlich vereinbart"
    r.repurchaseRightReservedInSale [src]]

structure Matter where
  purchase : String
  right : String
  item : String
  deriving BEq, Repr

def Matter.from (r : Reservation) : Matter := ⟨r.originalPurchase, r.id, r.item⟩

def Matter.scope (m : Matter) (r : Reservation) : Guard :=
  .check "Beleg umfasst denselben Kauf, dasselbe vorbehaltene Recht und genau den betroffenen Gegenstand"
    (m == Matter.from r)

inductive SubjectClass where
  | land | other | unknown | disputed
  deriving BEq, Repr

def SubjectClass.statutorySpan : SubjectClass → Option Deadlines.Span
  | .land => some (.years 30) | .other => some (.years 3) | _ => none

structure DeterminedDeadline where
  matter : Matter
  firstExcluded : Moment
  setAt : Occurrence
  effectiveForThisRight : Evidence := .unknown
  deriving Repr

inductive DeadlineCalendar where
  | unadjustedApplies (legallyDetermined : Evidence)
  | applySection193 (place : String) (holidays : Deadlines.Holidays) (legallyApplies : Evidence)
  | unknown | disputed
  deriving Repr

inductive Deadline where
  | determined (bound : DeterminedDeadline)
  | statutory (subject : SubjectClass) (noDeterminedPeriod : Evidence) (calendar : DeadlineCalendar)
  | unknown | disputed
  deriving Repr

def Deadline.calendarBoundary (f : Deadline) (r : Reservation) : Option Moment :=
  match f with
  | .determined b => some b.firstExcluded
  | .statutory c _ calendar => do
    let span ← c.statutorySpan
    let (purpose, holidays) ← match calendar with
      | .unadjustedApplies .yes => some (Deadlines.Purpose.other, [])
      | .applySection193 place listings .yes => some (.declaration (some place), listings)
      | _ => none
    let d ← (Deadlines.evaluate .statute (.period r.agreed.calendar.day .event span purpose) holidays).firstAfter?
    pure ⟨d, 0⟩
  | _ => none

def Deadline.scope (f : Deadline) (r : Reservation) : Guard :=
  match f with
  | .determined b =>
    let src := alternativeDeadlineSource
    .all [b.matter.scope r,
      .check "Bestimmung der Ausübungsfrist ist für genau dieses Wiederkaufsrecht bezeichnet" !b.setAt.name.isEmpty,
      b.setAt.observed r.asOf "Bestimmung der Ersatzfrist" [src],
      .fact "Die bestimmte Frist wurde rechtlich wirksam festgelegt und ersetzt die gesetzliche Frist"
        b.effectiveForThisRight [src],
      match b.firstExcluded.tick? with
      | some boundary => .check "Wirksamkeitszeit des Vorbehalts und Bestimmung liegen vor Ausschluss"
          (r.agreed.occurrence.atTime < boundary && b.setAt.atTime < boundary)
      | none => .fact "Bestimmte Fristgrenze ist im unterstützten Bereich" .unknown [src]]
  | .statutory classed absent _ => .all [
      .fact "Eine vorrangig bestimmte Ausübungsfrist fehlt tatsächlich"
        absent [landDeadlineSource, otherDeadlineSource, alternativeDeadlineSource],
      match classed with
      | .land | .other => .top
      | .unknown => .fact "Rechtlich einschlägige Klassifikation als Grundstück oder anderer Gegenstand" .unknown [landDeadlineSource, otherDeadlineSource]
      | .disputed => .fact "Klassifikation als Grundstück oder anderer Gegenstand" .disputed [landDeadlineSource, otherDeadlineSource]]
  | .unknown => .fact "Bestimmte oder gesetzliche Ausübungsfrist des konkret bezeichneten Wiederkaufsrechts"
      .unknown [landDeadlineSource, otherDeadlineSource, alternativeDeadlineSource]
  | .disputed => .fact "Ausübungsfrist des konkret bezeichneten Wiederkaufsrechts ist streitig"
      .disputed [landDeadlineSource, otherDeadlineSource, alternativeDeadlineSource]

def statutoryDeadlineRule (r : Reservation) (f : Deadline) (land : Bool) : Branch String :=
  let src := if land then landDeadlineSource else otherDeadlineSource
  branch (if land then "statutory-thirty-year-period-for-land" else "statutory-three-year-period-for-other-subject")
    [src] r.subject
    (if land then "Ohne andere bestimmte Frist läuft die gesetzliche Ausübungsfrist für dieses Grundstück dreißig Jahre ab Vereinbarung des Vorbehalts."
     else "Ohne andere bestimmte Frist läuft die gesetzliche Ausübungsfrist für den zugeordneten anderen Gegenstand drei Jahre ab Vereinbarung des Vorbehalts.")
    (.all [r.scope src, f.scope r,
      match f with
      | .statutory .land _ _ => .check "Gegenstand ist ein Grundstück" land
      | .statutory .other _ _ => .check "Gegenstand fällt in die Gruppe der anderen Gegenstände" !land
      | .determined _ => .bottom
      | _ => .top]) (some r.agreed.occurrence.atTime)

def determinedDeadlineRule (r : Reservation) (f : Deadline) : Branch String :=
  let src := alternativeDeadlineSource
  branch "determined-exercise-period-replaces-statutory-period" [src] r.subject
    "Für das konkrete Wiederkaufsrecht gilt die rechtlich wirksam bestimmte Frist anstelle der gesetzlichen Frist."
    (.all [r.scope src, f.scope r,
      match f with | .determined _ => .top | .statutory _ _ _ => .bottom | _ => .top])

inductive HolderState where
  | exercises (includedInJointExercise : Evidence)
  | expired (establishedAt : Occurrence) (expiryLegallyDetermined : Evidence)
  | doesNotExercise (establishedAt : Occurrence) (legallyDoesNotParticipate : Evidence)
  | unknown | disputed
  deriving Repr

structure CoHolder where
  person : String
  state : HolderState
  deriving Repr

inductive Holdings where
  | individual (holder : String) (lawfullyHolds : Evidence)
  | joint (right : Matter) (people : List CoHolder) (completeAndJoint : Evidence)
  | unknown | disputed
  deriving Repr

structure RepurchaseDeclaration where
  matter : Matter
  byHolders : List String
  towardOriginalBuyer : String
  receipt : DatedOccurrence
  exercisedEntireRight : Evidence := .unknown
  lawfullyReceivedAndExpressesExercise : Evidence := .unknown
  deriving Repr

def Holdings.jointScope (f : Holdings) (r : Reservation) : Guard :=
  let src := collectiveSource
  match f with
  | .joint matter people e =>
    let names := people.map (·.person)
    if matter != Matter.from r then
      .fact "Die vorgelegte Beteiligtenliste gehört zu einem anderen Wiederkaufsrecht" .unknown [src]
    else if e == .yes then
      .fact "Mindestens zwei ursprünglich gemeinsam Berechtigte sind vollständig und eindeutig bestimmt"
        (if names.length ≥ 2 && names.length == names.eraseDups.length && names.all (fun n => !n.isEmpty) then
          .yes else .disputed) [src]
    else
      .fact "Vollständigkeit der Liste der gemeinsam Berechtigten für dieses Recht"
        (if e == .disputed then .disputed else .unknown) [src]
  | .individual person e =>
    .fact "Das konkret bezeichnete Wiederkaufsrecht steht mehreren gemeinschaftlich zu"
      (if !person.isEmpty && e == .yes then .no else if e == .disputed then .disputed else .unknown) [src]
  | .unknown => .fact "Gemeinschaftsberechtigung am konkret bezeichneten Wiederkaufsrecht" .unknown [src]
  | .disputed => .fact "Gemeinschaftsberechtigung an diesem Wiederkaufsrecht ist streitig" .disputed [src]

def CoHolder.nonParticipant (h : CoHolder) (r : Reservation) (d : RepurchaseDeclaration) : Guard :=
  let confirmed (e : Occurrence) (label : String) (proof : Evidence) := Guard.all [
    .check "Zuordnung der ausgeschiedenen oder nicht teilnehmenden Person vor dem festgestellten Ausübungszeitpunkt"
      (!d.byHolders.contains h.person && !e.name.isEmpty && e.atTime ≤ d.receipt.occurrence.atTime),
    e.observed r.asOf label [remainingSource], .fact label proof [remainingSource]]
  match h.state with
  | .expired e legal => confirmed e "Erlöschen dieses Anteils am gemeinschaftlichen Wiederkaufsrecht" legal
  | .doesNotExercise e legal => confirmed e "Rechtlich feststehende Nichtausübung dieses Berechtigten" legal
  | .exercises _ => .bottom
  | .unknown => .fact s!"Teilnahme dieser Person ({h.person}) an der gemeinschaftlichen Ausübung" .unknown [remainingSource]
  | .disputed => .fact s!"Teilnahme dieser Person ({h.person}) an der gemeinschaftlichen Ausübung ist streitig" .disputed [remainingSource]

def CoHolder.authorizesExercise (h : CoHolder) (r : Reservation) (d : RepurchaseDeclaration) : Guard :=
  match h.state with
  | .exercises e => .all [
      .check "Zugeordneter gemeinschaftlich Berechtigter wirkt an der Ausübung mit" (d.byHolders.contains h.person),
      .fact s!"Mitwirkung dieser Person ({h.person}) gilt für die konkrete Ausübung im Ganzen" e [collectiveSource]]
  | _ => h.nonParticipant r d

def Holdings.authorizes (f : Holdings) (r : Reservation) (d : RepurchaseDeclaration) : Guard :=
  match f with
  | .individual person e => .all [
      .check "Erklärung stammt von dem genau bezeichneten Einzelberechtigten" (!person.isEmpty && d.byHolders == [person]),
      .fact "Der individuell Handelnde ist rechtlich Inhaber des konkret auszuübenden Rechts" e [exerciseSource]]
  | .joint _ people _ =>
    let roster := f.jointScope r
    if roster.established then
      .all [roster, .check "Ausübung stammt von mindestens einem und ausschließlich zugeordneten Berechtigten"
          (!d.byHolders.isEmpty && d.byHolders.length == d.byHolders.eraseDups.length &&
            d.byHolders.all (fun person => people.any (·.person == person))),
        .all (people.map (·.authorizesExercise r d))]
    else roster
  | .unknown => .fact "Inhaber oder gemeinschaftlich Berechtigte des Wiederkaufsrechts" .unknown [exerciseSource]
  | .disputed => .fact "Berechtigung zur Ausübung des Wiederkaufsrechts ist streitig" .disputed [exerciseSource]

structure Exercise where
  reservation : Reservation
  holders : Holdings
  deadline : Deadline
  declaration : RepurchaseDeclaration
  rightOtherwiseStillAvailable : Evidence := .unknown
  deriving Repr

def Exercise.beforeCutoff (e : Exercise) : Guard :=
  match (e.deadline.calendarBoundary e.reservation).bind (·.tick?) with
  | some t => .check "Zugang der wirksamen Ausübung liegt vor der ersten ausgeschlossenen Zeitmarke" (e.declaration.receipt.occurrence.atTime < t)
  | none =>
    let calendarOpen := Guard.fact "Gesetzlicher oder bestimmter Ablauf einschließlich anwendbarer Werktags- und Feiertagsregeln"
        (match e.deadline with | .statutory _ _ .disputed => .disputed | _ => .unknown)
        [landDeadlineSource, otherDeadlineSource, alternativeDeadlineSource, Deadlines.workingSource]
    let earliest := match e.deadline with
      | .statutory kind _ _ => do
        let span ← kind.statutorySpan
        let day ← (Deadlines.evaluate .statute (.period e.reservation.agreed.calendar.day .event span .other)).firstAfter?
        (⟨day, 0⟩ : Moment).tick?
      | _ => none
    match earliest with
    | some t => .any [calendarOpen,
        .check "Zugang liegt bereits vor dem gesetzlich rechnerischen Ablauf ohne etwaige Verschiebung"
          (e.declaration.receipt.occurrence.atTime < t)]
    | none => calendarOpen

def Exercise.scope (f : Exercise) : Guard :=
  let r := f.reservation
  let d := f.declaration
  let src := exerciseSource
  .all [r.scope src, d.matter.scope r, f.deadline.scope r, f.holders.authorizes r d, f.beforeCutoff,
    match f.deadline with
    | .determined b => .check "Die maßgebliche bestimmte Frist bestand spätestens bei Ausübung"
        (b.setAt.atTime ≤ d.receipt.occurrence.atTime)
    | _ => .top,
    d.receipt.scope r.asOf "Zugang der Ausübungserklärung des Wiederkaufsrechts" src,
    .check "Erklärung ist für dasselbe Wiederkaufsrecht nach Vereinbarung gegenüber dem ursprünglichen Käufer abgegeben"
      (d.towardOriginalBuyer == r.originalBuyer && r.agreed.occurrence.atTime ≤ d.receipt.occurrence.atTime),
    .fact "Die rechtlich wirksam zugegangene Erklärung übt das Wiederkaufsrecht aus"
      d.lawfullyReceivedAndExpressesExercise [src],
    .fact "Geprüfte Ausübung erfasst den gesamten rechtlich bezeichneten Wiederkauf dieses Gegenstands"
      d.exercisedEntireRight [src],
    .fact "Das konkrete Wiederkaufsrecht war bei dieser Erklärung im Übrigen ausübbar" f.rightOtherwiseStillAvailable [src]]

def repurchaseExerciseRule (f : Exercise) : Branch String :=
  branch "repurchase-contract-created-by-lawful-exercise" [exerciseSource] f.reservation.subject
    "Der Wiederkauf ist durch die konkret zugeordnete wirksam zugegangene Ausübungserklärung zustande gekommen. Der dingliche Vollzug bleibt gesondert prüfbar."
    f.scope (some f.declaration.receipt.occurrence.atTime)

def exerciseDoesNotRequireOriginalFormRule (f : Exercise) : Branch String :=
  let src := formSource
  branch "exercise-does-not-require-form-of-the-original-sale" [src] f.reservation.subject
    "Für genau diese Ausübungserklärung gilt nach § 456 Abs. 1 Satz 2 keine Wiederholung der für den ursprünglichen Kaufvertrag bestimmten Form."
    (.all [f.reservation.scope src, f.declaration.matter.scope f.reservation])

def collectivelyOnlyAsWholeRule (f : Exercise) : Branch String :=
  let src := collectiveSource
  branch "joint-right-only-exercisable-in-its-entirety" [src] f.reservation.subject
    "Das gemeinschaftliche Wiederkaufsrecht muss im Ganzen ausgeübt werden."
    (.all [f.reservation.scope src, f.holders.jointScope f.reservation])

def remainingHoldersPower (f : Exercise) : Guard :=
  let src := remainingSource
  let roster := f.holders.jointScope f.reservation
  .all [f.reservation.scope src, roster, f.holders.authorizes f.reservation f.declaration,
    f.declaration.matter.scope f.reservation, f.deadline.scope f.reservation, f.beforeCutoff,
    .check "Befugnis wird im zeitlichen Anwendungsbereich des vereinbarten Vorbehalts beurteilt"
      (f.reservation.agreed.occurrence.atTime ≤ f.declaration.receipt.occurrence.atTime &&
        f.declaration.receipt.occurrence.atTime ≤ f.reservation.asOf),
    match f.deadline with
    | .determined b => .check "Die maßgebliche bestimmte Frist bestand spätestens zum geprüften Zeitpunkt"
        (b.setAt.atTime ≤ f.declaration.receipt.occurrence.atTime)
    | _ => .top,
    .fact "Vorgesehene Ausübung betrifft den gesamten Gegenstand des gemeinschaftlichen Wiederkaufsrechts"
      f.declaration.exercisedEntireRight [src],
    .fact "Das gemeinschaftliche Wiederkaufsrecht ist zum geprüften Zeitpunkt im Übrigen ausübbar"
      f.rightOtherwiseStillAvailable [src],
    match f.holders with
    | .joint _ people _ =>
      if roster.established then .any (people.map (·.nonParticipant f.reservation f.declaration)) else .top
    | _ => .top]

def remainingHoldersPowerRule (f : Exercise) : Branch String :=
  branch "remaining-joint-holders-may-exercise-the-entire-right" [remainingSource] f.reservation.subject
    "Nach feststehendem Erlöschen oder Nichtausüben für einen Beteiligten können die übrigen Berechtigten das gemeinschaftliche Wiederkaufsrecht im Ganzen ausüben."
    (remainingHoldersPower f)

def remainingHoldersExerciseRule (f : Exercise) : Branch String :=
  let src := remainingSource
  branch "remaining-joint-holders-exercise-the-entire-right" [src] f.reservation.subject
    "Nachdem für einen Beteiligten Erlöschen oder Nichtausübung feststeht, haben die übrigen Berechtigten das gemeinschaftliche Wiederkaufsrecht im Ganzen ausgeübt."
    (.all [f.scope, remainingHoldersPower f]) (some f.declaration.receipt.occurrence.atTime)

structure EstimatedAtRepurchase where
  matter : Matter
  valueTime : Tick
  existsAsApplicablePriceAgreement : Evidence := .unknown
  deriving Repr

def EstimatedAtRepurchase.scope (p : EstimatedAtRepurchase) (f : Exercise) (src : String) : Guard :=
  if p.matter != Matter.from f.reservation then
    .fact "Vorgelegte Schätzungswertabrede betrifft einen anderen Kauf, Vorbehalt oder Gegenstand" .unknown [src]
  else
    .all [.fact "Die bezeichnete Schätzungswertabrede für diesen Wiederkauf ist rechtlich festgestellt"
        p.existsAsApplicablePriceAgreement [src],
      if p.existsAsApplicablePriceAgreement == .yes then
        .check "Preisabrede bezieht sich auf den Schätzungswert zur Zeit des konkret ausgeübten Wiederkaufs"
          (p.valueTime == f.declaration.receipt.occurrence.atTime)
      else .top]

inductive PriceBasis where
  | originalPriceInDoubt (originalPrice : Nat) (unit : String) (legalPriceAndDoubt : Evidence)
  | otherAgreedPrice (agreementLegallyDetermined : Evidence)
  | estimatedAtRepurchase (agreement : EstimatedAtRepurchase)
  | unknown | disputed
  deriving Repr

def PriceBasis.estimatedRuleApplies (p : PriceBasis) (f : Exercise) (src : String) : Guard :=
  match p with
  | .estimatedAtRepurchase e => e.scope f src
  | .originalPriceInDoubt _ _ legal | .otherAgreedPrice legal =>
    .fact "Eine zugeordnete Schätzungswertabrede zur Wiederkaufszeit liegt vor"
      (match legal with | .yes => .no | .disputed => .disputed | _ => .unknown) [src]
  | .unknown => .fact "Bestehen einer einschlägigen Schätzungswertabrede zur Zeit des Wiederkaufs" .unknown [src]
  | .disputed => .fact "Bestehen einer einschlägigen Schätzungswertabrede zur Zeit des Wiederkaufs" .disputed [src]

def originalPriceAppliesInDoubtRule (f : Exercise) (p : PriceBasis) : Branch String :=
  let src := priceSource
  let (outcome, condition) := match p with
    | .originalPriceInDoubt amount unit legal =>
      (s!"Im konkret festgestellten Zweifelsfall gilt der Preis des ursprünglichen Verkaufs von {amount} {unit} auch für den Wiederkauf.",
        Guard.all [.check "Rechnungseinheit des ursprünglichen Vertragspreises besteht" !unit.isEmpty,
          .fact "Ursprünglicher Verkaufspreis und Zweifelslage zum Wiederkaufspreis sind festgestellt" legal [src]])
    | .otherAgreedPrice e => ("Der Preis des ursprünglichen Verkaufs gilt auch für den Wiederkauf, wenn die Zweifelsregel greift.",
        .all [.deny (.fact "Es besteht ein anderer rechtlich vereinbarter Preis" e [src]),
          .fact "Beleg des ursprünglichen Preises und seiner Anwendung im Zweifel" .unknown [src]])
    | .estimatedAtRepurchase e => ("Der Preis des ursprünglichen Verkaufs gilt auch für den Wiederkauf, wenn die Zweifelsregel greift.",
        .all [.deny (e.scope f src), .fact "Beleg des ursprünglichen Preises und seiner Anwendung im Zweifel" .unknown [src]])
    | .unknown => ("Der Preis des ursprünglichen Verkaufs gilt im Zweifelsfall auch für den Wiederkauf.",
        .fact "Beleg des ursprünglichen Preises und seiner Anwendung im Zweifel" .unknown [src])
    | .disputed => ("Der Preis des ursprünglichen Verkaufs gilt im Zweifelsfall auch für den Wiederkauf.",
        .fact "Beleg des ursprünglichen Preises und seiner Anwendung im Zweifel" .disputed [src])
  branch "original-sale-price-also-applies-in-doubt" [src] f.reservation.subject outcome (.all [f.scope, condition])

structure Accessory where
  matter : Matter
  id : String
  legallyAccessoryAndIncluded : Evidence := .unknown
  deriving Repr

def returnItemAndAccessoriesRule (f : Exercise) : Branch String :=
  branch "reseller-must-return-object-and-accessories" [deliverySource] f.reservation.subject
    "Der Wiederverkäufer schuldet die Herausgabe des konkret wiedergekauften Gegenstands samt rechtlich dazugehörigem Zubehör."
    f.scope (some f.declaration.receipt.occurrence.atTime)

def returnAccessoryRule (f : Exercise) (a : Accessory) : Branch String :=
  let src := deliverySource
  branch "reseller-must-return-the-identified-accessory" [src] (f.reservation.subject ++ ", Zubehör " ++ a.id)
    "Die Herausgabepflicht erfasst im konkret bestätigten Umfang auch das bezeichnete Zubehörstück."
    (.all [f.scope, a.matter.scope f.reservation,
      .check "Zubehör ist ein konkret bezeichnetes Zubehörstück zum Hauptgegenstand" (!a.id.isEmpty && a.id != f.reservation.item),
      .fact "Das konkrete Stück gehört rechtlich zum mit herauszugebenden Zubehör" a.legallyAccessoryAndIncluded [src]])

private def occursBeforeExercise (f : Exercise) (e : Occurrence) (order : Evidence) (source : String) : Guard :=
  let when := f.declaration.receipt.occurrence.atTime
  .all [.check "Der vor dem Wiederkauf untersuchte Vorgang ist konkret bezeichnet" !e.name.isEmpty,
    e.observed f.reservation.asOf "Festgestelltes Ereignis bezogen auf die Wiederkaufsausübung" [source],
    if e.atTime == when then .fact "Vorrang des Ereignisses vor Ausübung bei unverfeinerter Zeitmarke" order [source]
    else .check "Ereignis lag vor der Ausübung des Wiederkaufsrechts" (e.atTime < when)]

inductive ImpairmentKind where
  | deterioration | loss | impossibleForOtherReason | substantialAlteration | minorAlteration
  deriving BEq, Repr

def ImpairmentKind.valuationException : ImpairmentKind → Bool
  | .deterioration | .loss | .impossibleForOtherReason => true
  | .substantialAlteration | .minorAlteration => false

def ImpairmentKind.description : ImpairmentKind → String
  | .deterioration => "Verschlechterung" | .loss => "Untergang"
  | .impossibleForOtherReason => "Unmöglichkeit der Herausgabe aus anderem Grund"
  | .substantialAlteration => "wesentliche Veränderung" | .minorAlteration => "unwesentliche Veränderung"

structure Impairment where
  matter : Matter
  actorAsReseller : String
  kind : ImpairmentKind
  event : Occurrence
  orderAtSameTime : Evidence := .unknown
  legalKindAndSubjectEstablished : Evidence := .unknown
  resellerAtFault : Evidence := .unknown
  causallyResultingHarm : Evidence := .unknown
  deriving Repr

def Impairment.scope (d : Impairment) (f : Exercise) (src : String) : Guard := .all [
  d.matter.scope f.reservation,
  .check "Vorgang trifft die konkret zugeordnete Position als Wiederverkäufer" (d.actorAsReseller == f.reservation.originalBuyer),
  occursBeforeExercise f d.event d.orderAtSameTime src,
  .fact s!"Einordnung als {d.kind.description} für den konkreten Gegenstand ist rechtlich festgestellt" d.legalKindAndSubjectEstablished [src]]

def Impairment.liabilityGround (d : Impairment) (f : Exercise) : Guard :=
  let src := impairmentSource
  .all [d.scope f src,
    match d.kind with
    | .substantialAlteration => .top
    | .minorAlteration => .bottom
    | .deterioration | .loss | .impossibleForOtherReason =>
      .fact "Wiederverkäufer hat den genau zugeordneten Vorgang verschuldet" d.resellerAtFault [src],
    .fact "Aus dem konkret festgestellten Vorgang ist der bezeichnete Schaden kausal entstanden"
      d.causallyResultingHarm [src]]

def impairmentLiabilityGroundRule (f : Exercise) (d : Impairment) : Branch String :=
  branch "prior-impairment-or-substantial-alteration-liability-elements" [impairmentSource] f.reservation.subject
    "Die geprüften Tatbestandsmerkmale der Schadensverantwortung aus § 457 Abs. 2 Satz 1 liegen vor. Eine einschlägige Verdrängung nach § 460 wird getrennt geprüft."
    (.all [f.scope, d.liabilityGround f])

def assessedPriceExcludesImpairmentRule (f : Exercise) (d : Impairment) (p : PriceBasis) : Branch String :=
  let src := assessedDamageSource
  branch "assessed-price-displaces-liability-for-listed-impairment" [src] f.reservation.subject
    "Aufgrund der vereinbarten Schätzungswertabrede ist der Wiederverkäufer in diesem gesetzlich bezeichneten Umfang für die festgestellte Beeinträchtigung nicht verantwortlich."
    (.all [f.scope, d.scope f src,
      .check "Art der Beeinträchtigung ist vom besonderen Tatbestand des § 460 erfasst" d.kind.valuationException,
      p.estimatedRuleApplies f src])

def impairmentLiabilityRule (f : Exercise) (d : Impairment) (p : PriceBasis) : Branch String :=
  branch "reseller-responsible-for-causally-linked-loss" [impairmentSource] f.reservation.subject
    "Der Wiederverkäufer ist im konkret bezeichneten Umfang für den durch den geprüften Vorgang entstandenen Schaden verantwortlich."
    (.all [f.scope, d.liabilityGround f,
      if d.kind.valuationException then .deny (p.estimatedRuleApplies f assessedDamageSource) else .top])

def noPriceReductionForMinorOrFaultlessChangeRule (f : Exercise) (d : Impairment) : Branch String :=
  let src := minorSource
  branch "specified-change-does-not-permit-price-reduction" [src] f.reservation.subject
    "Aus der konkret zugeordneten schuldlosen Verschlechterung oder unwesentlichen Veränderung kann der Wiederkäufer keine Minderung verlangen."
    (.all [f.scope, d.scope f src,
      match d.kind with
      | .minorAlteration => .top
      | .deterioration => .deny (.fact "Wiederverkäufer hat die konkrete Verschlechterung verschuldet" d.resellerAtFault [src])
      | _ => .bottom])

inductive DispositionMode where
  | byReseller | enforcement | arrest | byInsolvencyAdministrator
  deriving BEq, Repr

def DispositionMode.label : DispositionMode → String
  | .byReseller => "Verfügung des Wiederverkäufers" | .enforcement => "Zwangsvollstreckungsverfügung"
  | .arrest => "Verfügung bei Arrestvollziehung" | .byInsolvencyAdministrator => "Verfügung des Insolvenzverwalters"

structure ThirdRightDisposition where
  matter : Matter
  affectedOwnerAsReseller : String
  actor : String
  beneficiary : String
  resultingRight : String
  mode : DispositionMode
  event : Occurrence
  orderAtSameTime : Evidence := .unknown
  relevantDispositionAttributable : Evidence := .unknown
  createdThisThirdRight : Evidence := .unknown
  deriving Repr

def ThirdRightDisposition.scope (d : ThirdRightDisposition) (f : Exercise) (src : String) : Guard := .all [
  d.matter.scope f.reservation,
  .check "Wiederverkäufer, Beteiligte und konkretes dadurch begründetes Drittrecht sind zugeordnet"
    (d.affectedOwnerAsReseller == f.reservation.originalBuyer && !d.actor.isEmpty && !d.beneficiary.isEmpty &&
      d.beneficiary != d.affectedOwnerAsReseller && !f.declaration.byHolders.contains d.beneficiary && !d.resultingRight.isEmpty &&
      (d.mode != .byReseller || d.actor == d.affectedOwnerAsReseller)),
  occursBeforeExercise f d.event d.orderAtSameTime src,
  .fact (d.mode.label ++ " betrifft rechtlich diese Position des Wiederverkäufers") d.relevantDispositionAttributable [src],
  .fact "Das bezeichnete Recht dieses Dritten wurde gerade durch diese Verfügung begründet"
    d.createdThisThirdRight [src]]

def removeThirdRightRule (f : Exercise) (d : ThirdRightDisposition) : Branch String :=
  let refs := if d.mode == .byReseller then [thirdRightSource] else [thirdRightSource, equivalentSource]
  branch "reseller-must-remove-right-created-by-prior-disposition" refs (f.reservation.subject ++ ", Recht " ++ d.resultingRight)
    "Der Wiederverkäufer hat das durch diese vor Ausübung des Wiederkaufsrechts erfolgte Verfügung begründete Drittrecht zu beseitigen."
    (.all [f.scope, d.scope f thirdRightSource])

structure UseExpense where
  matter : Matter
  costId : String
  spender : String
  spent : Occurrence
  orderAtSameTime : Evidence := .unknown
  paidExpense : Nat
  increasedValue : Nat
  unit : String
  useForThisThingAndValueLegallyAssessed : Evidence := .unknown
  deriving Repr

def UseExpense.scope (a : UseExpense) (f : Exercise) : Guard := .all [
  a.matter.scope f.reservation,
  .check "Verwendung und Rechnungseinheit sind bezeichnet. Handelnder ist genau dieser Wiederverkäufer"
    (!a.costId.isEmpty && !a.unit.isEmpty && a.spender == f.reservation.originalBuyer),
  occursBeforeExercise f a.spent a.orderAtSameTime expensesSource,
  .fact "Verwendung auf diesen Gegenstand, ihr Aufwand und gerade der dadurch bewirkte Mehrwert sind rechtlich festgestellt"
    a.useForThisThingAndValueLegallyAssessed [expensesSource]]

def UseExpense.reimbursement (a : UseExpense) : Nat := min a.paidExpense a.increasedValue

def improvementCostRule (f : Exercise) (a : UseExpense) (p : PriceBasis) : Branch String :=
  branch "reseller-may-recover-expenses-only-within-increased-value" [expensesSource] (f.reservation.subject ++ ", " ++ a.costId)
    s!"Der Wiederverkäufer kann in Höhe von {a.reimbursement} {a.unit} Verwendungsersatz bis zur Höhe des verursachten Mehrwerts verlangen."
    (.all [f.scope, a.scope f,
      .check "Nachgewiesener Aufwand und dadurch verursachter Mehrwert tragen einen positiven Ersatzbetrag" (a.reimbursement > 0),
      .deny (p.estimatedRuleApplies f assessedExpensesSource)])

def assessedPriceExcludesExpenseRule (f : Exercise) (a : UseExpense) (p : PriceBasis) : Branch String :=
  let src := assessedExpensesSource
  branch "assessed-price-excludes-compensation-for-improvements" [src] (f.reservation.subject ++ ", " ++ a.costId)
    "Bei der konkret vereinbarten Schätzungswertabrede schuldet der Wiederkäufer keinen Ersatz für die bezeichnete Verwendung."
    (.all [f.scope, a.scope f, p.estimatedRuleApplies f src])

structure InstalledEquipment where
  matter : Matter
  equipment : String
  fittedByReseller : String
  fitted : Occurrence
  actuallyFittedOnTheThing : Evidence := .unknown
  legallyQualifiesForRemoval : Evidence := .unknown
  deriving Repr

def removeEquipmentRule (f : Exercise) (e : InstalledEquipment) : Branch String :=
  let src := removalSource
  branch "reseller-may-remove-identified-installed-equipment" [src] (f.reservation.subject ++ ", Einrichtung " ++ e.equipment)
    "Der Wiederverkäufer darf die konkret bezeichnete, auf der herauszugebenden Sache angebrachte Einrichtung wegnehmen."
    (.all [f.scope, e.matter.scope f.reservation,
      .check "Die konkret bezeichnete Einrichtung wurde vom Wiederverkäufer angebracht"
        (!e.equipment.isEmpty && e.equipment != f.reservation.item && !e.fitted.name.isEmpty && e.fittedByReseller == f.reservation.originalBuyer),
      e.fitted.observed f.reservation.asOf "Tatsächliches Anbringen der Einrichtung" [src],
      .fact "Wiederverkäufer hat die konkret herauszugebende Sache mit genau dieser Einrichtung versehen"
        e.actuallyFittedOnTheThing [src],
      .fact "Die Sache und Einrichtung erfüllen für diesen Ausschnitt die rechtlichen Wegnahmevoraussetzungen"
        e.legallyQualifiesForRemoval [src]])

private def dated (name : String) (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal)
    (d : Std.Time.Day.Ordinal) : DatedOccurrence :=
  let cal : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d, 0⟩
  ⟨⟨name, cal.tick?.getD 0, .yes⟩, cal, .yes⟩

private def asOf := (dated "Bewertung" 2060 1 1).occurrence.atTime
private def original := dated "Ursprünglicher wirksamer Kauf" 2026 8 1
private def reserved := dated "Rechtlich vereinbarter Vorbehalt des Wiederkaufs" 2026 8 5
private def reservation : Reservation := ⟨"Vertrag K", "Wiederkaufsrecht R", "Gegenstand S", "V", "K",
  reserved, original.occurrence, asOf, .yes, .yes, .yes⟩
private def matter := Matter.from reservation
private def available := dated "Rechtlich zugegangene Ausübung" 2029 8 5
private def action : RepurchaseDeclaration := ⟨matter, [reservation.originalSeller], reservation.originalBuyer, available, .yes, .yes⟩
private def workingMonday := dated "Montag nach dem regulären Fristende" 2029 8 6
private def weekendOther : DeadlineCalendar := .applySection193 "Beispielort" [⟨workingMonday.calendar.day, "Beispielort", .no⟩] .yes
private def ordinary : Exercise := ⟨reservation, .individual reservation.originalSeller .yes, .statutory .other .yes weekendOther, action, .yes⟩
private def expired : Exercise := { ordinary with declaration := { action with receipt := dated "Zugang erst nach Ende der Dreijahresfrist" 2029 8 7 } }
private def landReservation : Reservation := { reservation with item := "Grundstück P" }
private def lastLand := dated "Zugang am letzten Tag der Grundstücksfrist" 2056 8 7
private def weekendLand : DeadlineCalendar := .applySection193 "Beispielort" [⟨lastLand.calendar.day, "Beispielort", .no⟩] .yes
private def landExercise : Exercise := ⟨landReservation, .individual "V" .yes, .statutory .land .yes weekendLand,
  { action with matter := Matter.from landReservation, receipt := lastLand }, .yes⟩
private def agreed : DeterminedDeadline := ⟨matter, (dated "Erste ausgeschlossene Zeitmarke" 2035 1 1).calendar,
  reserved.occurrence, .yes⟩
private def contractExtension : Exercise := { expired with deadline := .determined agreed }
private def extensionAgreedTooLate : Exercise := { expired with deadline := .determined { agreed with
  setAt := (dated "Bestimmung erst nach zugegangener Ausübung" 2029 8 8).occurrence } }
private def ordinaryPrice : PriceBasis := .originalPriceInDoubt 100000 "Cent" .yes
private def agreedValue : EstimatedAtRepurchase := ⟨matter, available.occurrence.atTime, .yes⟩
private def valuePrice := PriceBasis.estimatedAtRepurchase agreedValue
private def wrongEstimate := PriceBasis.estimatedAtRepurchase { agreedValue with valueTime := original.occurrence.atTime }
private def foreignEstimate := PriceBasis.estimatedAtRepurchase { agreedValue with
  matter := { matter with purchase := "Fremder Kauf L", right := "Fremder Vorbehalt E" } }
private def accessory : Accessory := ⟨matter, "Konkretes Zubehörstück Z", .yes⟩
private def deterioration : Impairment := ⟨matter, reservation.originalBuyer, .deterioration,
  (dated "Sache durch schuldhafte Handlung verschlechtert" 2029 7 28).occurrence, .unknown, .yes, .yes, .yes⟩
private def major : Impairment := { deterioration with kind := .substantialAlteration, resellerAtFault := .unknown }
private def loss : Impairment := { deterioration with kind := .loss }
private def lossWithoutDefinedSameMark : Impairment := { loss with event := available.occurrence }
private def minorChange : Impairment := { deterioration with kind := .minorAlteration, resellerAtFault := .unknown }
private def knownDisposition : ThirdRightDisposition := ⟨matter, reservation.originalBuyer, reservation.originalBuyer, "Dritter D", "Recht X",
  .byReseller, (dated "Dritten durch Verfügung belastet" 2029 7 27).occurrence, .unknown, .yes, .yes⟩
private def insolvencyDisposition : ThirdRightDisposition := { knownDisposition with mode := .byInsolvencyAdministrator, actor := "Insolvenzverwalter I" }
private def arrestDisposition : ThirdRightDisposition := { knownDisposition with mode := .arrest, actor := "Arrestvollziehung A" }
private def executionDisposition : ThirdRightDisposition := { knownDisposition with mode := .enforcement, actor := "Zwangsvollstreckung Z" }
private def expense : UseExpense := ⟨matter, "Verwendung U", reservation.originalBuyer,
  (dated "Tatsächlich vorgenommene Verwendung" 2028 12 12).occurrence, .unknown, 42000, 30000, "Cent", .yes⟩
private def equipment : InstalledEquipment := ⟨matter, "Einrichtung E", reservation.originalBuyer,
  (dated "Einrichtung eingebaut" 2028 11 5).occurrence, .yes, .yes⟩
private def cooperative : Exercise := { ordinary with
  holders := .joint matter [⟨"V1", .exercises .yes⟩, ⟨"V2", .exercises .yes⟩] .yes
  declaration := { action with byHolders := ["V1", "V2"] } }
private def lapsedMember : CoHolder := ⟨"V2", .expired (dated "Berechtigung von V2 ist erloschen" 2029 5 1).occurrence .yes⟩
private def declinedMember : CoHolder := ⟨"V2", .doesNotExercise (dated "Rechtlich festgestellte Nichtausübung von V2" 2029 7 27).occurrence .yes⟩
private def surviving (other : CoHolder) : Exercise := { cooperative with
  holders := .joint matter [⟨"V1", .exercises .yes⟩, other] .yes
  declaration := { action with byHolders := ["V1"] } }
private def incompleteRoster : Exercise := { cooperative with
  holders := .joint matter [⟨"V1", .exercises .yes⟩, lapsedMember] .no
  declaration := { action with byHolders := ["V1"] } }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 8192 in
theorem exercisePriceAndLegalBoundariesCases :
    (repurchaseExerciseRule ordinary).eventAt = some available.occurrence.atTime ∧
    (repurchaseExerciseRule { ordinary with declaration := { action with receipt := workingMonday } }).supported = true ∧
    (repurchaseExerciseRule { ordinary with deadline := .statutory .other .yes (.applySection193 "Beispielort" [] .yes) }).supported = true ∧
    isOpen (repurchaseExerciseRule { expired with deadline := .statutory .other .yes (.applySection193 "Beispielort" [] .yes) }) = true ∧
    (repurchaseExerciseRule expired).guard.established false = true ∧
    (repurchaseExerciseRule landExercise).eventAt = some lastLand.occurrence.atTime ∧
    (repurchaseExerciseRule { landExercise with declaration := { landExercise.declaration with receipt := dated "Tag nach Grundstücksgrenze" 2056 8 8 } }).guard.established false = true ∧
    (statutoryDeadlineRule reservation ordinary.deadline false).supported = true ∧
    (determinedDeadlineRule reservation contractExtension.deadline).supported = true ∧
    (repurchaseExerciseRule contractExtension).supported = true ∧
    (repurchaseExerciseRule extensionAgreedTooLate).guard.established false = true ∧
    (exerciseDoesNotRequireOriginalFormRule ordinary).supported = true ∧
    (repurchaseExerciseRule { ordinary with declaration := { action with towardOriginalBuyer := "Andere Partei" } }).guard.established false = true ∧
    (originalPriceAppliesInDoubtRule ordinary ordinaryPrice).supported = true ∧
    (originalPriceAppliesInDoubtRule ordinary valuePrice).guard.established false = true := by decide

set_option maxHeartbeats 4300000 in
set_option maxRecDepth 8192 in
theorem damageBeforeExerciseAndAssessedPriceDisplacementCases :
    (returnItemAndAccessoriesRule ordinary).supported = true ∧
    (returnAccessoryRule ordinary accessory).supported = true ∧
    (impairmentLiabilityGroundRule ordinary deterioration).supported = true ∧
    (impairmentLiabilityRule ordinary deterioration ordinaryPrice).supported = true ∧
    (impairmentLiabilityRule ordinary { deterioration with event := (dated "Nach Ausübung" 2029 8 7).occurrence } ordinaryPrice).guard.established false = true ∧
    isOpen (impairmentLiabilityRule ordinary lossWithoutDefinedSameMark ordinaryPrice) = true ∧
    (assessedPriceExcludesImpairmentRule ordinary loss valuePrice).supported = true ∧
    (impairmentLiabilityRule ordinary loss valuePrice).guard.established false = true ∧
    isOpen (impairmentLiabilityRule ordinary loss foreignEstimate) = true ∧
    isOpen (assessedPriceExcludesImpairmentRule ordinary loss foreignEstimate) = true ∧
    (impairmentLiabilityRule ordinary loss (.otherAgreedPrice .yes)).supported = true ∧
    (assessedPriceExcludesImpairmentRule ordinary major valuePrice).guard.established false = true ∧
    (impairmentLiabilityRule ordinary major valuePrice).supported = true ∧
    (noPriceReductionForMinorOrFaultlessChangeRule ordinary { deterioration with resellerAtFault := .no }).supported = true ∧
    (noPriceReductionForMinorOrFaultlessChangeRule ordinary minorChange).supported = true := by decide

set_option maxHeartbeats 3800000 in
set_option maxRecDepth 8192 in
theorem dispositionExpensesAndRemovalCases :
    (removeThirdRightRule ordinary knownDisposition).supported = true ∧
    (removeThirdRightRule ordinary insolvencyDisposition).supported = true ∧
    (removeThirdRightRule ordinary executionDisposition).supported = true ∧
    (removeThirdRightRule ordinary arrestDisposition).supported = true ∧
    (removeThirdRightRule ordinary { knownDisposition with createdThisThirdRight := .no }).guard.established false = true ∧
    (removeThirdRightRule ordinary { knownDisposition with event := (dated "Verfügung nach Ausübung" 2029 8 6).occurrence }).guard.established false = true ∧
    expense.reimbursement = 30000 ∧
    (improvementCostRule ordinary expense ordinaryPrice).supported = true ∧
    (improvementCostRule ordinary { expense with increasedValue := 0 } ordinaryPrice).guard.established false = true ∧
    (assessedPriceExcludesExpenseRule ordinary expense valuePrice).supported = true ∧
    (assessedPriceExcludesExpenseRule ordinary expense wrongEstimate).guard.established false = true ∧
    (improvementCostRule ordinary expense valuePrice).guard.established false = true ∧
    isOpen (improvementCostRule ordinary expense foreignEstimate) = true ∧
    isOpen (assessedPriceExcludesExpenseRule ordinary expense foreignEstimate) = true ∧
    (removeEquipmentRule ordinary equipment).supported = true := by decide

set_option maxHeartbeats 3100000 in
set_option maxRecDepth 8192 in
theorem collectiveRightsByAllOrQualifiedRemainingHolders :
    (collectivelyOnlyAsWholeRule cooperative).supported = true ∧
    (repurchaseExerciseRule cooperative).supported = true ∧
    (repurchaseExerciseRule { cooperative with declaration := { cooperative.declaration with exercisedEntireRight := .no } }).guard.established false = true ∧
    (remainingHoldersPowerRule (surviving lapsedMember)).supported = true ∧
    (remainingHoldersExerciseRule (surviving declinedMember)).supported = true ∧
    isOpen (remainingHoldersPowerRule (surviving ⟨"V2", .unknown⟩)) = true ∧
    isOpen (collectivelyOnlyAsWholeRule incompleteRoster) = true ∧
    isOpen (remainingHoldersPowerRule incompleteRoster) = true ∧
    isOpen (remainingHoldersPowerRule { incompleteRoster with declaration := { action with byHolders := ["V3"] } }) = true ∧
    (collectivelyOnlyAsWholeRule ordinary).guard.established false = true ∧
    (remainingHoldersPowerRule (surviving ⟨"V2", .exercises .yes⟩)).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"WK-" ++ id, description, findings, some asOf, [], []⟩

private def exerciseCases : List PackageCase := [
    demo "AUSUEBUNG-DREIJAHRESFRIST-KEIN-GRUNDSTUECK" "Der Verkäufer übt den tatsächlich vorbehaltenen Wiederkauf eines anderen Gegenstands am ungeänderten Fristtag aus. Der ursprüngliche Kauf und die spätere Erklärung sind getrennt zugeordnet."
    [statutoryDeadlineRule reservation ordinary.deadline false, repurchaseExerciseRule ordinary],
    demo "WERKTAGSVERLAENGERUNG-BIS-MONTAG" "Das rechnerische Fristende ist ein Sonntag. § 193 ist nach Fallbeleg anwendbar, und der Montag ist am maßgeblichen Ort kein anerkannter Feiertag."
      [repurchaseExerciseRule { ordinary with declaration := { action with receipt := workingMonday } }],
    demo "WERKTAGSVERLAENGERUNG-FEIERTAG-OFFEN" "Die Ausübung erfolgt am Dienstag. § 193 ist nach Fallbeleg anwendbar. Ein Feiertagsbeleg für den Montag fehlt."
      [repurchaseExerciseRule { expired with deadline := .statutory .other .yes (.applySection193 "Beispielort" [] .yes) }],
  demo "AUSUEBUNG-TAG-NACH-DREIJAHRESFRIST" "Der Käufer empfängt die dem Wiederkaufsrecht zugeordnete Erklärung erst am ersten ausgeschlossenen Kalendertag der Dreijahresfrist."
    [repurchaseExerciseRule expired],
  demo "AUSUEBUNG-AM-LETZTTAG-GRUNDSTUECK" "Der ursprüngliche Kauf betrifft ein Grundstück. Die Ausübung geht noch am letzten zulässigen Tag der Dreißigjahresfrist zu."
    [statutoryDeadlineRule landReservation landExercise.deadline true, repurchaseExerciseRule landExercise,
      exerciseDoesNotRequireOriginalFormRule landExercise],
    demo "AUSUEBUNG-TAG-NACH-DREISSIGJAHRESFRIST" "Der ursprüngliche Kauf betrifft ein Grundstück. Die rechtlich zugeordnete Ausübung geht am ersten ausgeschlossenen Tag nach der Verschiebung auf den nächsten Werktag zu."
      [repurchaseExerciseRule { landExercise with declaration := { landExercise.declaration with receipt := dated "Zugang nach gesetzlicher Grundstücksfrist" 2056 8 8 } }],
  demo "BESTIMMTE-FRIST-ERSETZT-GESETZLICHE" "Bei der Vereinbarung des Vorbehalts wird eine längere wirksame Ausübungsfrist bestimmt. Sie ist bei Erklärung noch nicht abgelaufen."
    [determinedDeadlineRule reservation contractExtension.deadline,
      statutoryDeadlineRule reservation contractExtension.deadline false, repurchaseExerciseRule contractExtension],
  demo "FRISTBESTIMMUNG-ERST-NACH-AUSUEBUNG" "Die zusätzliche Fristbestimmung wird erst nach der zugeordneten Ausübungserklärung vorgenommen."
    [repurchaseExerciseRule extensionAgreedTooLate],
  demo "EMPFAENGER-ANDERE-PARTEI" "Die Ausübung ist einer unbeteiligten Person zugegangen, die für den ursprünglichen Käufer keine rechtlich geeignete Empfangsperson ist."
    [repurchaseExerciseRule { ordinary with declaration := { action with towardOriginalBuyer := "Andere Partei" } }],
  demo "PREIS-URSPRUENGLICHER-KAUF" "Nach Auslegung bleibt die Preisklausel zum Wiederkauf im Zweifel. Der rechtlich festgestellte ursprüngliche Preis beträgt 100.000 Cent."
    [originalPriceAppliesInDoubtRule ordinary ordinaryPrice],
  demo "PREIS-ABWEICHEND-VEREINBART" "Eine wirksame besondere Preisabrede zum Wiederverkauf steht fest."
    [originalPriceAppliesInDoubtRule ordinary valuePrice],
  demo "GEMEINSCHAFTLICH-IM-GANZEN" "Zwei Berechtigte üben das konkret gemeinschaftliche Wiederkaufsrecht zusammen für den gesamten Gegenstand aus."
    [collectivelyOnlyAsWholeRule cooperative, repurchaseExerciseRule cooperative],
  demo "GEMEINSCHAFTLICHE-TEILAUSUEBUNG" "Beide Berechtigte wollen eine bloße Teilausübung des gemeinschaftlichen Wiederkaufsrechts vornehmen."
    [collectivelyOnlyAsWholeRule cooperative,
      repurchaseExerciseRule { cooperative with declaration := { cooperative.declaration with exercisedEntireRight := .no } }],
  demo "GEMEINSCHAFTLICHER-BERECHTIGTER-ERLOSCHEN" "Das Recht einer ursprünglich gemeinschaftlich berechtigten Person ist erloschen. Die verbliebene Person wird für die Ausübung im Ganzen geprüft."
    [remainingHoldersPowerRule (surviving lapsedMember), remainingHoldersExerciseRule (surviving lapsedMember)],
  demo "GEMEINSCHAFTLICHE-NICHTAUSUEBUNG" "Eine Person übt ihr Recht rechtlich festgestellt nicht aus. Die verbliebene Person erklärt die Ausübung im Ganzen."
    [remainingHoldersExerciseRule (surviving declinedMember)],
  demo "GEMEINSCHAFTLICHE-MITWIRKUNG-OFFEN" "Die rechtlich maßgebliche Mitwirkung einer Person ist noch offen."
    [remainingHoldersPowerRule (surviving ⟨"V2", .unknown⟩)],
  demo "GEMEINSCHAFTLICHE-LISTE-UNVOLLSTAENDIG" "Eine bekannte Person ist ausgeschieden. Für das Recht ist nur eine Teilmenge möglicher Berechtigter erfasst. Gemeinschaftsregel und Berechtigung der übrigen Personen bleiben offen."
    [collectivelyOnlyAsWholeRule incompleteRoster, remainingHoldersPowerRule incompleteRoster, repurchaseExerciseRule incompleteRoster],
  demo "EINZELBERECHTIGUNG-AUSDRUECKLICH-BELEGT" "Für genau dieses Wiederkaufsrecht ist eine rechtlich geprüfte Einzelberechtigung positiv belegt."
    [collectivelyOnlyAsWholeRule ordinary, remainingHoldersPowerRule ordinary, repurchaseExerciseRule ordinary]]

private def returnAndDamageCases : List PackageCase := [
  demo "HERAUSGABE-EINSCHLIESSLICH-ZUBEHOER" "Wiederkauf ist wirksam geschlossen. Das genau bezeichnete tatsächliche Zubehör folgt der Herausgabepflicht."
    [returnItemAndAccessoriesRule ordinary, returnAccessoryRule ordinary accessory],
  demo "ZUBEHOEREIGENSCHAFT-OFFEN" "Die Herausgabepflicht ist ausgelöst. Ob das bezeichnete einzelne Stück rechtlich zu ihrem Umfang gehört, bleibt offen."
    [returnItemAndAccessoriesRule ordinary, returnAccessoryRule ordinary { accessory with legallyAccessoryAndIncluded := .unknown }],
  demo "VERSCHULDETER-VORSCHADEN-VOR-AUSUEBUNG" "Der Wiederverkäufer verschuldet vor der Ausübung die konkret bezeichnete Verschlechterung. Der nachgewiesene Schaden beruht darauf."
    [impairmentLiabilityGroundRule ordinary deterioration, impairmentLiabilityRule ordinary deterioration ordinaryPrice],
  demo "SCHADEN-ERST-NACH-AUSUEBUNG" "Die konkret behauptete Beeinträchtigung tritt erst nach Ausübung ein."
    [impairmentLiabilityRule ordinary { deterioration with event := (dated "Verschlechterung nach Ausübung" 2029 8 7).occurrence } ordinaryPrice],
  demo "SCHADEN-GLEICHE-ZEITMARKE-OFFEN" "Untergang und Ausübung tragen dieselbe Zeitmarke. Ein eigenständiger Nachweis der Reihenfolge fehlt."
    [impairmentLiabilityRule ordinary lossWithoutDefinedSameMark ordinaryPrice],
  demo "SCHULDLOSE-VERSCHLECHTERUNG" "Die konkret vor Ausübung eingetretene Verschlechterung trifft den Wiederverkäufer ohne Verschulden."
    [noPriceReductionForMinorOrFaultlessChangeRule ordinary { deterioration with resellerAtFault := .no }],
  demo "UNWESENTLICHE-VERAENDERUNG" "Die vor der Wiederkaufsausübung festgestellte Veränderung ist rechtlich unwesentlich."
    [noPriceReductionForMinorOrFaultlessChangeRule ordinary minorChange],
  demo "SCHAETZUNGSPREIS-VERDRAENGT-UNTERGANGSHAFTUNG" "Die Sache geht vor Ausübung schuldhaft unter. Der wirksam vereinbarte Wiederkaufspreis ist ihr Schätzungswert zur Zeit des Wiederkaufs."
    [impairmentLiabilityGroundRule ordinary loss, assessedPriceExcludesImpairmentRule ordinary loss valuePrice,
      impairmentLiabilityRule ordinary loss valuePrice],
  demo "WESENTLICHE-VERAENDERUNG-BEI-SCHAETZUNGSPREIS" "Der Wiederverkäufer verändert den Gegenstand wesentlich. Die Schätzungswertabrede erfasst die im Gesetz bezeichneten Beeinträchtigungen. Eine wesentliche Veränderung ist in ihrer gesonderten Tatbestandsgruppe geprüft."
    [impairmentLiabilityRule ordinary major valuePrice, assessedPriceExcludesImpairmentRule ordinary major valuePrice],
  demo "SCHAETZUNGSABREDE-FREMDER-KAUF" "Die vorhandene Zusage zum Schätzungswert gehört zu einem anderen Kauf und Vorbehalt. Die im geprüften Kauf maßgebliche Preisabrede bleibt für Haftung und Verwendungsersatz offen."
    [impairmentLiabilityRule ordinary loss foreignEstimate, assessedPriceExcludesImpairmentRule ordinary loss foreignEstimate,
      improvementCostRule ordinary expense foreignEstimate, assessedPriceExcludesExpenseRule ordinary expense foreignEstimate],
  demo "DRITTRECHT-DURCH-EIGENE-VERFUEGUNG" "Vor der maßgeblichen Ausübung begründet der Wiederverkäufer durch die bezeichnete Verfügung ein Recht der unbeteiligten dritten Person."
    [removeThirdRightRule ordinary knownDisposition],
  demo "DRITTRECHT-ZWANGSVOLLSTRECKUNG" "Die konkret zugeordnete Zwangsvollstreckungsverfügung begründet das bezeichnete Drittrecht vor Ausübung."
    [removeThirdRightRule ordinary executionDisposition],
  demo "DRITTRECHT-ARRESTVOLLZIEHUNG" "Die vor der Ausübung erfolgte Verfügung bei Arrestvollziehung begründet gerade das bezeichnete Drittrecht."
    [removeThirdRightRule ordinary arrestDisposition],
  demo "DRITTRECHT-INSOLVENZVERWALTUNG" "Die konkret zugeordnete Verfügung des Insolvenzverwalters begründet das bezeichnete Drittrecht vor Ausübung."
    [removeThirdRightRule ordinary insolvencyDisposition],
  demo "DRITTRECHT-VORHER-SCHON-BEGRUENDET" "Das bezeichnete Recht bestand bereits vor der geprüften Verfügung. Seine Begründung wird ihr ausdrücklich nicht zugeordnet."
    [removeThirdRightRule ordinary { knownDisposition with createdThisThirdRight := .no }],
  demo "DRITTRECHT-VERFUEGUNG-NACH-AUSUEBUNG" "Die geprüfte Verfügung wird erst nach der Wiederkaufsausübung vorgenommen."
    [removeThirdRightRule ordinary { knownDisposition with event := (dated "Verfügung nach Ausübung" 2029 8 6).occurrence }]]

private def expenseCases : List PackageCase := [
  demo "AUFWANDSERSATZ-BELEGTER-MEHRWERT" "Vor dem Wiederkauf werden 42.000 Cent für den Gegenstand verwendet. Die zugeordnete Wertsteigerung beträgt 30.000 Cent."
    [improvementCostRule ordinary expense ordinaryPrice],
  demo "AUFWAND-OHNE-MEHRWERT" "Der getätigte Aufwand hat den Wert der Sache ausdrücklich nicht erhöht."
    [improvementCostRule ordinary { expense with increasedValue := 0 } ordinaryPrice],
  demo "AUFWAND-SCHAETZUNGSPREIS" "Der vereinbarte Wiederkaufspreis ist der Schätzungswert im Zeitpunkt des konkret ausgeübten Wiederkaufs. Notwendigkeit und Höhe der Verwendung sind fallbezogen bestimmt."
    [improvementCostRule ordinary expense valuePrice, assessedPriceExcludesExpenseRule ordinary expense valuePrice],
  demo "AUFWAND-SCHAETZUNG-ANDERER-TAG" "Die Schätzungsabrede bezieht sich auf den ursprünglichen Vertragstag. Der besondere gesetzliche Zweig setzt den Zeitpunkt des Wiederkaufs voraus."
    [assessedPriceExcludesExpenseRule ordinary expense wrongEstimate],
  demo "EINRICHTUNG-WEGNEHMEN" "Der Wiederverkäufer hat die konkret herauszugebende Sache mit einer Einrichtung versehen. Die Wegnahmebefugnis betrifft diese Einrichtung."
    [removeEquipmentRule ordinary equipment],
  demo "EINRICHTUNG-ANDERER-GEGENSTAND" "Die Einrichtung wurde an einem anderen Gegenstand installiert."
    [removeEquipmentRule ordinary { equipment with matter := { matter with item := "Anderer Gegenstand" } }]]

def package : Package := {
  id := "repurchase-rights"
  title := "Wiederkauf, Ausübung und seine Rechtsfolgen (§§ 456–462 BGB)"
  cases := exerciseCases ++ returnAndDamageCases ++ expenseCases
}

end GermanLegalLean.BGB.RepurchaseRights
