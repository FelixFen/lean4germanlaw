import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAccretion
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.TestamentaryLegacyContinuation

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy Scope ScopeKey)
open Deadlines (Date)

private def survivesLossId := "bgb.2161.1.legacy-retained-when-original-bearer-does-not-acquire"
private def contraryId := "bgb.2161.1.testators-contrary-intent-excludes-preservation"
private def directGainId := "bgb.2161.2.immediate-beneficiary-of-bearers-loss-becomes-burdened"
private def conditionLimitId := "bgb.2162.1.1.thirty-year-limit-for-condition-or-initial-term"
private def personLimitId := "bgb.2162.2.1.thirty-year-limit-for-conception-or-identification"
private def exceptionEffectId := "bgb.2163.1.1.preserves-legacy-after-thirty-years"
private def personalId := "bgb.2163.1.1.1.event-in-a-person-living-at-original-opening"
private def siblingId := "bgb.2163.1.1.2.legacy-for-brother-or-sister-to-be-born"
private def entityId := "bgb.2163.2.1.juristic-person-event-carrier-remains-subject-to-limit"
private def burdenRef := "bgb.2147.1.eligible-legacy-burden"
private def legacyAccrualRef := "bgb.2158.1.1.proportional-legacy-accrual-on-legatees-loss"
private def personAccrualRef := "bgb.2178.1.later-person-accrual-reference"
private def conditionAccrualRef := "bgb.2177.1.contingent-legacy-accrual-reference"
private def dateRefs := [Deadlines.scopeSource, Deadlines.eventSource, Deadlines.monthsSource, Deadlines.clipSource]

private def fact (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) (value : Evidence := .unknown) : Guard :=
  fact label (if value == .disputed then .disputed else .unknown) refs

private def complete (label : String) (refs : List String) (e : Evidence) : Guard :=
  if e == .yes then fact label .yes refs else gap label refs e

private def emit (id subject message : String) (refs : List String) (g : Guard)
    (atTime : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, message, g, if g.established then atTime else none⟩

namespace BearerLoss

open TestamentaryLegacyAccretion

inductive Role where
  | heir | legatee | another | unknown | disputed
  deriving BEq, Repr

structure LossKey where
  legacy : ScopeKey
  intendedBearer : String
  originalAppointment : String
  event : String
  eventAt : Tick
  deriving BEq, Repr

inductive Status where
  | failedToAcquire (causedByThisEvent : Evidence)
  | effectiveOriginalAcquisition
  | endedOnlyAfterAcquisition
  | unknown | disputed
  deriving Repr

structure NominalBurden where
  legacy : Legacy
  target : LossKey
  intendedRole : Role := .unknown
  plannedBurdenInThisExtent : Evidence := .unknown
  actualEvent : Observed := {}
  acquisitionStatus : Status := .unknown
  deriving Repr

def NominalBurden.s (f : NominalBurden) : Scope := f.legacy.scope

def NominalBurden.assigned (f : NominalBurden) : Guard :=
  let refs := [survivesLossId, burdenRef]
  .all [f.legacy.guard refs,
    .check "Ursprünglich Beschwerter, seine vorgesehene Stellung und die konkrete Vermächtnisklausel sind bezeichnet"
      (f.target.legacy == f.s.key && !f.target.intendedBearer.isEmpty && !f.target.originalAppointment.isEmpty &&
        !f.target.event.isEmpty),
    fact "Die ausgelegte Erblasseranordnung belastet die vorgesehene Stellung dieses Erben oder Vermächtnisnehmers"
      f.plannedBurdenInThisExtent refs,
    match f.intendedRole with
    | .heir | .legatee => .top
    | .another => .bottom
    | .unknown => gap "Ursprünglich vorgesehene Erben- oder Vermächtnisnehmerstellung ist bestimmt" refs
    | .disputed => fact "Vorgesehene Rechtsstellung ist streitig" .disputed refs]

def NominalBurden.nonAcquisition (f : NominalBurden) : Guard :=
  let refs := [survivesLossId]
  .all [f.assigned,
    f.actualEvent.byTime s!"Rechtlich untersuchtes Ereignis {f.target.event} ist tatsächlich eingetreten" f.s.asOf refs,
    .check "Die fehlende Erwerbswirkung betrifft genau das bezeichnete Ereignis"
      (f.actualEvent.time == some f.target.eventAt),
    match f.acquisitionStatus with
    | .failedToAcquire proof =>
      fact "Das konkrete Ereignis bewirkt, dass die vorgesehene Erben- oder Vermächtnisnehmerstellung im geprüften Umfang nicht erworben wird"
        proof refs
    | .effectiveOriginalAcquisition => .check "Die zunächst vorgesehene Stellung wurde im geprüften Umfang wirksam erworben" false
    | .endedOnlyAfterAcquisition => .check "Die ursprünglich erworbene Stellung endet erst nach dem Erwerb ohne rückwirkenden Nichtanfall" false
    | .unknown => gap "Der Erwerb oder Nichtanfall der beabsichtigten Stellung ist rechtlich für diesen Umfang geklärt" refs
    | .disputed => fact "Ursprünglicher Erwerb oder Nichtanfall ist streitig" .disputed refs]

inductive Direction where
  | contrary (target : LossKey) (reviewedIntent : Evidence)
  | noneAfterCompleteReview (target : LossKey) (reviewedIntent : Evidence)
  | unknown | disputed
  deriving Repr

def Direction.contraryToRetention (direction : Direction) (n : NominalBurden) : Guard :=
  let refs := [survivesLossId, contraryId]
  let examined := fun (target : LossKey) (confirmed : Evidence) =>
    if target != n.target then gap "Auslegung betrifft denselben Wegfall des zunächst Beschwerten und denselben Ausschnitt" refs
    else complete "Der Wille des Erblassers wurde für genau die Fortgeltung dieses Vermächtnisses vollständig geprüft" refs confirmed
  match direction with
  | .contrary target proof => examined target proof
  | .noneAfterCompleteReview target proof =>
    let g := examined target proof
    if g.established then .deny g else g
  | .unknown => gap "Eine abweichende Anordnung zum Fortbestand dieses Vermächtnisses ist geprüft" refs
  | .disputed => fact "Abweichende Anordnung zum Fortbestand ist streitig" .disputed refs

structure DirectGain where
  key : LossKey
  immediateAcquirer : String
  acquiredPosition : String
  resultingRole : Role := .unknown
  occurred : Observed := {}
  effectiveFrom : Option Tick := none
  legalEffectiveTimeConfirmed : Evidence := .unknown
  directlyDueToThisNonAcquisition : Evidence := .unknown
  acquiredInThisPreciseExtent : Evidence := .unknown
  deriving Repr

def DirectGain.qualified (g : DirectGain) (n : NominalBurden) (person : String) : Guard :=
  let refs := [directGainId]
  if g.key != n.target || g.immediateAcquirer != person then
    gap "Erwerb betrifft denselben konkreten Begünstigten und die ausgefallene ursprüngliche Stellung" refs
  else .all [
    .check "Ein bestimmter neuer Berechtigter erwirbt die ihm zugeordnete Rechtsstellung"
      (!person.isEmpty && g.immediateAcquirer == person && g.immediateAcquirer != n.target.intendedBearer &&
        !g.acquiredPosition.isEmpty),
    match g.resultingRole with
    | .heir | .legatee => .top
    | .unknown => gap "Neue Erben- oder Vermächtnisnehmerstellung ist festgestellt" refs
    | .disputed => fact "Neue Erben- oder Vermächtnisnehmerstellung ist streitig" .disputed refs
    | .another => .bottom,
    g.occurred.byTime "Der konkret zugeordnete Rechtserwerb der anderen Person ist festgestellt" n.s.asOf refs,
    match g.occurred.time with
    | some t => .check "Tatsächlich festgestellter Erwerb folgt dem ursprünglichen Erbfall und dem verursachenden Ereignis"
        (max n.s.key.fall n.target.eventAt ≤ t)
    | none => gap "Rechtserwerb und Fallzeitpunkt sind zeitlich zugeordnet" refs,
    fact "Der Wegfall kommt gerade dieser Person unmittelbar und in dieser rechtlichen Rolle zugute"
      g.directlyDueToThisNonAcquisition refs,
    fact "Der neue Rechtserwerb entspricht dem betroffenen Umfang der weggefallenen Belastung"
      g.acquiredInThisPreciseExtent refs]

def DirectGain.legalTime (g : DirectGain) (n : NominalBurden) : Option Tick :=
  if g.legalEffectiveTimeConfirmed != .yes then none
  else g.effectiveFrom.filter (fun t => n.s.key.fall ≤ t && g.occurred.time.any (t ≤ ·))

structure LegacyGain where
  key : LossKey
  source : Accretion.Facts
  accrualRoute : Accretion.Route
  directBenefitOfExactPriorPosition : Evidence := .unknown
  acquiredInThisPreciseExtent : Evidence := .unknown
  deriving Repr

def LegacyGain.qualified (g : LegacyGain) (n : NominalBurden) (recipient : String) : Guard :=
  let orig := g.source.scope.key
  let target := n.s.key
  let vacancy := g.source.vacancy
  let refs := [directGainId, legacyAccrualRef]
  if g.key != n.target || orig.caseId != target.caseId || orig.estate != target.estate ||
      orig.testator != target.testator || orig.will != target.will || orig.fall != target.fall || g.source.scope.asOf != n.s.asOf ||
      vacancy.departed != n.target.intendedBearer || vacancy.appointment != n.target.originalAppointment ||
      vacancy.event != n.target.event || vacancy.observedAt != n.target.eventAt then
    gap "Anwachsungsbeleg gehört zum selben Erbfall und exakt zum Verlust der ursprünglich beschwerten Position" refs
  else .all [.check "Anwachsungsanschluss ist für eine ursprünglich als Vermächtnisnehmer bezeichnete Person geprüft"
      (n.intendedRole == .legatee),
    g.source.admitted g.accrualRoute,
    match g.source.additions g.accrualRoute with
    | some additions => .check "Die bezeichnete Person ist Empfänger eines genau bezifferten Anwachsungsanteils"
        (additions.any (·.recipient == recipient))
    | none => gap "Bezifferter Anwachsungszuwachs für den konkreten neuen Beschwerten liegt vor" refs,
    fact "Dieser Zuwachs stammt unmittelbar aus der ursprünglich beschwerten Vermächtnisposition"
      g.directBenefitOfExactPriorPosition refs,
    fact "Der Anwachsungsanteil erfasst genau den geprüften Umfang der Belastung"
      g.acquiredInThisPreciseExtent refs]

inductive Benefit where
  | verified (record : DirectGain)
  | fromLegacyAccretion (record : LegacyGain)
  | unknown | disputed
  deriving Repr

structure Facts where
  original : NominalBurden
  direction : Direction := .unknown
  candidate : String
  benefit : Benefit := .unknown
  deriving Repr

def Facts.preserved (f : Facts) : Guard :=
  .all [f.original.nonAcquisition, .deny (f.direction.contraryToRetention f.original)]

def Facts.intentBarsRetention (f : Facts) : Guard :=
  .all [f.original.nonAcquisition, f.direction.contraryToRetention f.original]

def Facts.newBearer (f : Facts) : Guard :=
  let refs := [directGainId]
  .all [f.preserved,
    match f.benefit with
    | .verified r => r.qualified f.original f.candidate
    | .fromLegacyAccretion r => r.qualified f.original f.candidate
    | .unknown => gap "Person, die unmittelbar aus dem rechtlich geprüften Wegfall profitiert, ist festgestellt" refs
    | .disputed => fact "Unmittelbarer Erwerber des Teilvermögens beim konkreten Wegfall ist streitig" .disputed refs]

def Facts.findings (f : Facts) : List (Branch String) :=
  let n := f.original
  let acquiredAt := match f.benefit with
    | .verified r => r.legalTime n
    | .fromLegacyAccretion r => r.source.reason.legalStart r.source.scope r.source.vacancy
    | _ => none
  [emit "2161-retained-legacy-despite-nonacquisition-of-original-bearer" n.s.subject
      "Die Zuwendung bleibt im geprüften Ausschnitt trotz Nichtanfalls der zunächst beschwerten Stellung wirksam."
      [survivesLossId, contraryId] f.preserved,
   emit "2161-contrary-testators-intent-excludes-statutory-retention" n.s.subject
      "Der Erblasser hat für den Nichtanfall der ursprünglich beschwerten Stellung einen abweichenden Willen festgelegt."
      [contraryId] f.intentBarsRetention,
   emit "2161-direct-acquirer-bears-legacy-in-exact-extent" (n.s.subject ++ " · " ++ f.candidate)
      "Wer durch das festgestellte Ereignis unmittelbar erwirbt, trägt die Beschwer in dem ausgewiesenen Umfang."
      ((if let .fromLegacyAccretion _ := f.benefit then [legacyAccrualRef] else []) ++ [directGainId])
      f.newBearer acquiredAt]

end BearerLoss

namespace Deferred

inductive TriggerKind where
  | suspensiveCondition | initialTerm | conception | laterIdentity
  deriving BEq, Repr

def TriggerKind.ref : TriggerKind → String
  | .suspensiveCondition | .initialTerm => conditionLimitId
  | .conception | .laterIdentity => personLimitId

def TriggerKind.description : TriggerKind → String
  | .suspensiveCondition => "Eintritt der aufschiebenden Bedingung"
  | .initialTerm => "Eintritt des Anfangstermins"
  | .conception => "Zeugung der beim Erbfall noch nicht gezeugten Person"
  | .laterIdentity => "Eintritt des Ereignisses, das die bedachte Person bestimmt"

structure Key where
  scope : ScopeKey
  kind : TriggerKind
  trigger : String
  affected : String
  burdened : String
  recipient : String
  deriving BEq, Repr

structure Clause where
  legacy : Legacy
  kind : TriggerKind
  trigger : String
  affected : String
  burdened : String
  recipient : String
  fittedToStatutoryType : Evidence := .unknown
  testatorActuallyMadeThisDependent : Evidence := .unknown
  deriving Repr

def Clause.s (c : Clause) : Scope := c.legacy.scope

def Clause.key (c : Clause) : Key := ⟨c.s.key, c.kind, c.trigger, c.affected, c.burdened, c.recipient⟩

def Clause.common (c : Clause) : Guard :=
  let refs := [c.kind.ref]
  .all [c.legacy.guard refs,
    .check "Zuwendung, aufschiebender Umstand, Ereignisträger, Beschwerter und bezeichnete begünstigte Position sind zugeordnet"
      (!c.trigger.isEmpty && !c.affected.isEmpty && !c.burdened.isEmpty && !c.recipient.isEmpty),
    fact "Erblasser hat den genau bezeichneten Umstand für diese Vermächtnisanordnung maßgeblich gemacht"
      c.testatorActuallyMadeThisDependent refs,
    fact c.kind.description c.fittedToStatutoryType refs,
    match c.kind with
    | .conception | .laterIdentity =>
      .check "Zeugung oder spätere Identifizierung betrifft genau die bedachte Person" (c.recipient == c.affected)
    | .suspensiveCondition | .initialTerm => .top]

structure Mark where
  tick : Tick
  day : Date
  timeCorrectlyDated : Evidence := .unknown
  deriving Repr

def Mark.noLater (a b : Mark) : Bool :=
  a.tick ≤ b.tick && (compare a.day b.day).isLE &&
    (a.tick != b.tick || compare a.day b.day == .eq)

/-- A proved start of a calendar day fixes the order of both time scales. -/
def Mark.consistentWithDayStart (m dayStart : Mark) : Bool :=
  if m.tick < dayStart.tick then compare m.day dayStart.day == .lt
  else if m.tick == dayStart.tick then compare m.day dayStart.day == .eq
  else (compare dayStart.day m.day).isLE

structure BoundaryMarker where
  when : Mark
  beginsComputedCalendarDay : Evidence := .unknown
  deriving Repr

structure Calendar where
  scope : ScopeKey
  opening : Mark
  assessment : Mark
  exclusiveBoundaryTick : Option BoundaryMarker := none
  deriving Repr

def Calendar.lastDay (c : Calendar) : Option Date :=
  match Deadlines.periodEnd c.opening.day .event (.years 30) with
  | .ok result => some result.lastDay
  | .error _ => none

def Calendar.firstExcluded (c : Calendar) : Option Date := c.lastDay.map (·.addDays 1)

def Calendar.boundaryMark (c : Calendar) : Option Mark := do
  let boundary ← c.firstExcluded
  let marker ← c.exclusiveBoundaryTick
  if marker.beginsComputedCalendarDay == .yes && marker.when.timeCorrectlyDated == .yes &&
      compare marker.when.day boundary == .eq then some marker.when
  else none

def Calendar.consistentWithBoundary (c : Calendar) (m : Mark) : Guard :=
  match c.boundaryMark with
  | none => .top
  | some b =>
    if m.consistentWithDayStart b then .top
    else fact "Belegter Kalendertag und Zeitmarke widersprechen dem festgestellten Beginn des ersten ausgeschlossenen Tages"
      .disputed dateRefs

def Calendar.common (c : Calendar) (clause : Clause) : Guard :=
  let s := clause.s
  let refs := clause.kind.ref :: dateRefs
  if c.scope != s.key || c.opening.tick != s.key.fall || c.assessment.tick != s.asOf then
    gap "Kalendernachweise müssen den ursprünglichen Erbfall derselben Zuwendung und genau den Bewertungszeitpunkt datieren" refs
  else .all [
    complete s!"Kalendertag {Deadlines.dateText c.opening.day} des tatsächlichen Erbfalls ist festgestellt"
      refs c.opening.timeCorrectlyDated,
    complete s!"Kalendertag {Deadlines.dateText c.assessment.day} der Bewertung ist festgestellt"
      refs c.assessment.timeCorrectlyDated,
    .check "Kalenderdatum und Zeitmarke liegen vom Erbfall bis zur Bewertung in einer belegten Reihenfolge"
      (c.opening.noLater c.assessment),
    c.consistentWithBoundary c.opening,
    c.consistentWithBoundary c.assessment,
    match c.firstExcluded with
    | some boundary => .check s!"Erster ausgeschlossener Kalendertag nach der Dreißigjahresgrenze ist {Deadlines.dateText boundary}" true
    | none => gap "Anwendbare Berechnung der gesetzlichen Dreißigjahresfrist ist durchgeführt" refs]

def Calendar.dayBeforeBoundary (c : Calendar) (clause : Clause) : Guard :=
  let refs := clause.kind.ref :: dateRefs
  match c.firstExcluded with
  | some b => .check "Bewertung liegt vor dem ersten ausgeschlossenen Kalendertag" (compare c.assessment.day b == .lt)
  | none => gap "Erster ausgeschlossener Kalendertag ist bekannt" refs

def Calendar.atOrBeyond (c : Calendar) (clause : Clause) : Guard :=
  .all [c.common clause, .deny (c.dayBeforeBoundary clause)]

def Calendar.stillBefore (c : Calendar) (clause : Clause) : Guard :=
  .all [c.common clause, c.dayBeforeBoundary clause]

def Calendar.consistentMark (c : Calendar) (m : Mark) : Guard :=
  .all [fact "Zeitlich und rechtlich erheblicher Vorgang ist auf diesem Kalendertag belegt" m.timeCorrectlyDated dateRefs,
    .check "Kalendertag und Zeitmarke des Vorgangs stimmen zur Akte des Erbfalls und der Bewertung"
      (m.noLater c.assessment && (if m.tick < c.opening.tick then m.noLater c.opening else c.opening.noLater m)),
    c.consistentWithBoundary m]

def Calendar.effectTick (c : Calendar) (clause : Clause) : Option Tick := do
  let marker ← c.boundaryMark
  if (c.common clause).established && c.opening.noLater marker && marker.noLater c.assessment then some marker.tick
  else none

structure Occurrence where
  key : Key
  time : Mark
  actuallyHappened : Evidence := .unknown
  legallyThisTrigger : Evidence := .unknown
  firstQualifyingOccurrence : Evidence := .unknown
  deriving Repr

def Occurrence.applies (o : Occurrence) (c : Clause) (calendar : Calendar) : Guard :=
  let refs := [c.kind.ref]
  if o.key != c.key then gap "Datierter Vorgang gehört genau zu diesem aufschiebenden Umstand und derselben Zuwendung" refs
  else .all [calendar.common c, calendar.consistentMark o.time,
    fact "Das bezeichnete Ereignis ist tatsächlich eingetreten" o.actuallyHappened refs,
    fact "Der Vorgang ist rechtlich gerade das beabsichtigte Ereignis dieser zugeordneten Klausel"
      o.legallyThisTrigger refs,
    match c.kind with
    | .conception | .laterIdentity =>
      .check "Die im Erbfall noch fehlende Zeugung oder Bestimmung liegt nach diesem Erbfall" (c.s.key.fall < o.time.tick)
    | .suspensiveCondition | .initialTerm => .top]

structure ReviewedAbsence where
  key : Key
  through : Mark
  noOccurrenceBeforeBoundary : Evidence := .unknown
  deriving Repr

inductive OccurrenceFile where
  | happened (event : Occurrence)
  | checkedAbsence (status : ReviewedAbsence)
  | unknown | disputed
  deriving Repr

def OccurrenceFile.beforeLimit (f : OccurrenceFile) (c : Clause) (cal : Calendar) : Guard :=
  let refs := [c.kind.ref]
  let g := cal.common c
  if !g.established then g
  else .all [g,
    match f, cal.firstExcluded with
    | .happened o, some limit =>
      let confirmed := o.applies c cal
      if !confirmed.established then gap "Tatsächlicher, rechtlich zugehöriger Ereigniseintritt ist festzustellen" refs
        (if confirmed.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
      else if compare o.time.day limit == .lt then .all [confirmed, .check "Bedingung, Termin, Zeugung oder Personenbestimmung trat vor Ablauf ein" true]
      else if o.firstQualifyingOccurrence == .yes then
        .deny (fact "Der erste relevante Eintritt liegt erst am oder nach dem ersten ausgeschlossenen Kalendertag" .yes refs)
      else gap "Ob das später belegte Ereignis bereits vor Ablauf der Frist stattgefunden hat, ist geprüft" refs
        o.firstQualifyingOccurrence
    | .checkedAbsence record, some b =>
      if record.key != c.key then gap "Vergleichsakte ohne Eintritt betrifft dieses Ereignis und dieselbe Zuwendung" refs
      else
        let span : Guard := .all [cal.consistentMark record.through,
          .check "Geprüfte Akte reicht mindestens bis zum ersten ausgeschlossenen Kalendertag"
            ((compare b record.through.day).isLE)]
        if span.established && record.noOccurrenceBeforeBoundary == .yes then
          .deny (fact "Vollständige Akte belegt bis zur Fristgrenze keinen rechtlich maßgeblichen Eintritt" .yes refs)
        else gap "Vollständige Ereignisakte ist bis zum Ablauf der gesetzlichen Frist geprüft" refs
          (if span.gaps.any (·.evidence == .disputed) then .disputed else record.noOccurrenceBeforeBoundary)
    | .disputed, _ => fact "Maßgeblicher Eintritt oder sein Zeitpunkt ist streitig" .disputed refs
    | _, _ => gap "Rechtlich maßgeblicher Eintritt innerhalb der Dreißigjahresgrenze ist geprüft" refs]

structure NegativeReview where
  key : Key
  assessedAt : Tick
  closed : Evidence := .unknown
  deriving Repr

inductive Dossier (α : Type) where
  | provided (proof : α)
  | noApplicableFacts (review : NegativeReview)
  | unknown | disputed
  deriving Repr

def Dossier.examine (d : Dossier α) (c : Clause) (label : String) (refs : List String)
    (check : α → Guard) : Guard :=
  match d with
  | .provided value => check value
  | .noApplicableFacts r =>
    if r.key == c.key && r.assessedAt == c.s.asOf && r.closed == .yes then
      .deny (fact "Vollständige Prüfung ergibt keine Tatsachen für diese Alternative der bezeichneten Klausel" .yes refs)
    else gap label refs r.closed
  | .unknown => gap label refs
  | .disputed => fact label .disputed refs

inductive EventRole where
  | bearer | beneficiary | someoneElse | unknown | disputed
  deriving Repr

inductive PersonNature where
  | natural (aliveAtOpening : Evidence)
  | juristic (legallyThisJuristicPerson : Evidence)
  | unknown | disputed
  deriving Repr

structure PersonalEvent where
  key : Key
  person : String
  role : EventRole
  atOpening : Tick
  nature : PersonNature := .unknown
  inPersonOfThisRole : Evidence := .unknown
  deriving Repr

def PersonalEvent.bound (r : PersonalEvent) (c : Clause) : Bool :=
  r.key == c.key && r.atOpening == c.s.key.fall && r.person == c.affected && !r.person.isEmpty

def PersonalEvent.roleGuard (r : PersonalEvent) (c : Clause) : Guard :=
  let refs := [personalId, entityId]
  match r.role with
  | .bearer =>
    if r.person == c.burdened then .top else gap "Vorgesehener Beschwerter ist für dieses Ereignis zugeordnet" refs
  | .beneficiary =>
    if r.person == c.recipient then .top else gap "Vorgesehener Bedachter ist für dieses Ereignis zugeordnet" refs
  | .someoneElse =>
    if r.person != c.burdened && r.person != c.recipient then .bottom
    else fact "Behauptete Drittrolle widerspricht der Personenrolle in der Klausel" .disputed refs
  | .unknown => gap "Eigenschaft als Beschwerter oder Bedachter beim konkreten Ereignis ist rechtlich zugeordnet" refs
  | .disputed => fact "Zugehörigkeit des Ereignisses zur Person eines Beteiligten ist streitig" .disputed refs

def PersonalEvent.matches (r : PersonalEvent) (c : Clause) : Guard :=
  let refs := [personalId, entityId]
  if !(r.bound c) then gap "Persönlicher Ereignisbezug und Rechtsform betreffen dieselbe Klausel beim wirklichen Erbfall" refs
  else
    let role := r.roleGuard c
    if !role.established then role
    else .all [role, fact "Gerade die ausgewählte Klausel knüpft an ein bestimmtes Ereignis in der Person dieses Beteiligten an"
      r.inPersonOfThisRole refs]

def PersonalEvent.alive (r : PersonalEvent) (c : Clause) : Guard :=
  let refs := [personalId]
  let attachment := r.matches c
  if !attachment.established then
    if r.bound c && attachment.established false then attachment
    else gap "Die Ausnahme setzt das rechtlich genau zugeordnete Personenereignis voraus" refs
      (if attachment.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  else .all [attachment,
    match r.nature with
    | .natural .yes =>
      if c.kind == .conception && r.person == c.recipient then
        fact "Der behauptete Lebensstatus beim Erbfall widerspricht der ausdrücklich vorausgesetzten fehlenden Zeugung" .disputed refs
      else fact "Die natürliche Person lebte beim tatsächlichen Erbfall" .yes refs
    | .natural e => fact "Die natürliche Person lebte beim tatsächlichen Erbfall" e refs
    | .juristic e => if e == .yes then .bottom
      else gap "Vorliegen einer lebenden natürlichen Person oder einer juristischen Person ist geprüft" refs e
    | .unknown => gap "Rechtsform und Lebensstatus der Ereignisperson beim Erbfall sind belegt" refs
    | .disputed => fact "Rechtsform oder Lebensstatus beim Erbfall sind streitig" .disputed refs]

def PersonalEvent.corporate (r : PersonalEvent) (c : Clause) : Guard :=
  .all [r.matches c,
    match r.nature with
    | .juristic e => fact "Genau die vom Ereignis betroffene Person ist eine juristische Person" e [entityId]
    | .natural _ => .bottom
    | .unknown => gap "Rechtsform der vom Ereignis betroffenen Person ist bestimmt" [entityId]
    | .disputed => fact "Rechtsform der vom Ereignis betroffenen Person ist streitig" .disputed [entityId]]

inductive SiblingBearerRole where
  | heir | successiveHeir | legatee | other | unknown | disputed
  deriving Repr

structure SiblingOrder where
  key : Key
  bearer : String
  qualifiedAs : SiblingBearerRole := .unknown
  birthEvent : String
  sibling : String
  intendedBeneficiary : String
  legalRoleOfBearerProved : Evidence := .unknown
  birthOfExactlyThisSiblingIsClauseCondition : Evidence := .unknown
  birthConditionCoversThisOtherTrigger : Evidence := .unknown
  deriving Repr

def SiblingOrder.qualifies (r : SiblingOrder) (c : Clause) : Guard :=
  let refs := [siblingId]
  let requiresSameTrigger := c.kind == .suspensiveCondition || c.kind == .laterIdentity
  if r.key != c.key || r.bearer != c.burdened || r.intendedBeneficiary != c.recipient ||
      (requiresSameTrigger && r.birthEvent != c.trigger) then
    gap "Geschwisterklausel meint dieselbe Zuwendung, dieselben Rollen und genau das beurteilte Ereignis" refs
  else .all [
    .check "Geburt eines bestimmten Geschwisters löst dieses Vermächtnis zugunsten genau derselben Person aus"
      (r.sibling == c.recipient && r.sibling != r.bearer && !r.birthEvent.isEmpty),
    match r.qualifiedAs with
    | .heir | .successiveHeir | .legatee => .top
    | .other => .bottom
    | .unknown => gap "Eigenschaft des beschwerten Geschwisters als Erbe, Nacherbe oder Vermächtnisnehmer ist bestimmt" refs
    | .disputed => fact "Qualifizierte Stellung des beschwerten Geschwisters ist streitig" .disputed refs,
    fact "Die konkrete Person ist in der genannten Rolle für diese Zuwendung tatsächlich beschwert"
      r.legalRoleOfBearerProved refs,
    fact "Erblasser hat den Fall der Geburt genau dieses Bruders oder dieser Schwester des Beschwerten geregelt"
      r.birthOfExactlyThisSiblingIsClauseCondition refs,
    if requiresSameTrigger then .top else
      fact "Die rechtlich ausgelegte Geburtsanordnung erfasst gerade den gesondert geprüften Anfangstermin oder die Zeugung"
        r.birthConditionCoversThisOtherTrigger refs]

structure Facts where
  clause : Clause
  calendar : Calendar
  history : OccurrenceFile := .unknown
  personal : Dossier PersonalEvent := .unknown
  sibling : Dossier SiblingOrder := .unknown
  deriving Repr

def Facts.personalException (f : Facts) : Guard :=
  .all [f.clause.common, f.personal.examine f.clause "Zuordnung des persönlichen Ereignisses zu einer beim Erbfall lebenden Person ist geprüft"
    [personalId] (·.alive f.clause)]

def Facts.juristicCarrier (f : Facts) : Guard :=
  .all [f.clause.common, f.personal.examine f.clause "Die Person des konkret angeordneten Ereignisses ist rechtlich eingeordnet"
    [entityId] (·.corporate f.clause)]

def Facts.siblingException (f : Facts) : Guard :=
  let witnessed := f.sibling.examine f.clause "Eine passende Anordnung zugunsten eines geborenen Geschwisters ist geprüft"
    [siblingId] (·.qualifies f.clause)
  .all [f.clause.common,
    if f.juristicCarrier.established then
      if witnessed.established then
        fact "Die behauptete Geschwisterzuordnung widerspricht der belegten juristischen Person in derselben Rolle"
          .disputed [entityId, siblingId]
      else .deny f.juristicCarrier
    else witnessed]

def Facts.exceptionApplies (f : Facts) : Guard := .any [f.personalException, f.siblingException]

def Facts.eventBeforeLimit (f : Facts) : Guard := f.history.beforeLimit f.clause f.calendar

def Facts.expired (f : Facts) : Guard := .all [
  f.clause.common, f.calendar.atOrBeyond f.clause, .deny f.eventBeforeLimit, .deny f.exceptionApplies]

def Facts.protectedByException (f : Facts) : Guard := .all [
  f.clause.common, f.calendar.atOrBeyond f.clause, f.exceptionApplies]

def Facts.notBarredByLimit (f : Facts) : Guard := .all [f.clause.common,
  .any [f.calendar.stillBefore f.clause, f.eventBeforeLimit, f.exceptionApplies]]

def Facts.findings (f : Facts) : List (Branch String) :=
  let mechanism := f.clause.kind.ref
  let subject := f.clause.s.subject ++ " · " ++ f.clause.trigger
  let timeline := f.calendar.effectTick f.clause
  [emit "2162-observed-trigger-is-within-thirty-years" subject
      "Der maßgebliche Vorgang ist vor Ablauf der gesetzlichen Dreißigjahresfrist eingetreten."
      (mechanism :: dateRefs) (.all [f.clause.common, f.eventBeforeLimit]),
   emit "2162-legacy-expires-after-thirty-years-without-qualified-trigger-or-exception" subject
      "Das bezeichnete Vermächtnis ist im geprüften Aufschubzweig wegen Ablaufs der Dreißigjahresfrist unwirksam."
      (mechanism :: dateRefs) f.expired timeline,
   emit "2163-personal-event-for-person-alive-at-opening" subject
      "Das angeordnete persönliche Ereignis betrifft einen beim Erbfall lebenden Beschwerten oder Bedachten."
      [personalId] f.personalException,
   emit "2163-sibling-birth-exception-for-designated-beneficiary" subject
      "Die Anordnung zugunsten des als Bruder oder Schwester bezeichneten Bedachten trägt die gesetzliche Ausnahme."
      [siblingId] f.siblingException,
   emit "2163-juristic-event-carrier-bound-by-thirty-years" subject
      "Die juristische Person als bezeichneter Ereignisträger begründet keine Verlängerung der Dreißigjahresgrenze."
      [entityId, mechanism] f.juristicCarrier,
   emit "2163-preserved-beyond-boundary-due-to-proved-exception" subject
      "Die gesetzliche Ausnahme erhält die Zuwendung im geprüften Aufschubzweig über die Grenze hinaus."
      [exceptionEffectId, mechanism] f.protectedByException timeline,
   emit "2162-thirty-year-limit-does-not-bar-in-tested-respect" subject
      "Die Dreißigjahresfrist sperrt die Zuwendung hinsichtlich des konkret untersuchten aufschiebenden Umstands nicht."
      (mechanism :: dateRefs) f.notBarredByLimit (some f.clause.s.asOf)] ++
  (match f.clause.kind with
   | .conception => [emit "2162-conception-and-birth-have-separate-legal-roles" subject
       "Der geprüfte Grenztatbestand knüpft an die Zeugung an. Für den Anfall des Vermächtnisses gilt der gesonderte Bezug auf die Geburt."
       [personLimitId, personAccrualRef] f.clause.common]
   | .suspensiveCondition | .initialTerm => [emit "2162-limit-and-later-accrual-are-distinct-questions" subject
       "Die Ausschlussgrenze ist eine eigene Rechtsfrage neben dem tatsächlichen Anfall beim späteren Eintritt der Bedingung oder des Anfangstermins."
       [mechanism, conditionAccrualRef] f.clause.common]
   | .laterIdentity => [emit "2162-later-personal-identification-and-actual-accrual" subject
       "Der mögliche Anfall bei Bestimmung der Person ist gesondert von der Entscheidung über die gesetzliche Ausschlussgrenze zu prüfen."
       [personLimitId, personAccrualRef] f.clause.common])

private theorem oppositeSigns (g : Guard) (positive : g.Holds true) (negative : g.Holds false) : False := by
  induction g with
  | atom p =>
    simp [Guard.Holds] at positive negative
    rw [positive] at negative
    contradiction
  | constant b =>
    simp [Guard.Holds] at positive negative
    rw [positive] at negative
    contradiction
  | neg g ih => exact ih negative positive
  | conj l r hl hr =>
    rcases negative with left | right
    · exact hl positive.1 left
    · exact hr positive.2 right
  | disj l r hl hr =>
    rcases positive with left | right
    · exact hl left negative.1
    · exact hr right negative.2

theorem Facts.expiryAndRetentionAreIncompatible (f : Facts)
    (lapse : f.expired.established = true) (preservation : f.notBarredByLimit.established = true) : False := by
  have lo := (Guard.established_iff _ _).mp lapse
  have kept := (Guard.established_iff _ _).mp preservation
  rcases kept.2 with earlier | timely | exceptional
  · exact oppositeSigns _ earlier.2 lo.2.1.2
  · exact oppositeSigns _ timely lo.2.2.1
  · exact oppositeSigns _ exceptional lo.2.2.2

end Deferred

namespace Examples

open TestamentaryLegacyAccretion.Examples (aLegacy flatBeforeLoss fromPredecease)

def original (id : String) : BearerLoss.NominalBurden :=
  let l := aLegacy id
  let key := ⟨l.scope.key, "Karla", "Berufung Karla zum Erbe", "Nichtanfall N2", 42⟩
  ⟨l, key, .heir, .yes, Observed.at 42, .failedToAcquire .yes⟩

def direct (n : BearerLoss.NominalBurden) (causation : Evidence := .yes) : BearerLoss.DirectGain :=
  ⟨n.target, "Mika", "Konkreter Erbteil S3", .heir, Observed.at 42, some n.s.key.fall, .yes, causation, .yes⟩

def retained (id : String) : BearerLoss.Facts :=
  let n := original id
  ⟨n, .noneAfterCompleteReview n.target .yes, "Mika", .verified (direct n)⟩

def accretionBridge (id : String) : BearerLoss.Facts :=
  let a := fromPredecease (flatBeforeLoss id)
  let primary := a.scope.gift
  let gift : TestamentaryDesignations.Gift :=
    ⟨primary.will, "Untervermächtnisklausel B03", primary.estate, primary.deathAt, .yes, .yes, .unknown, .yes⟩
  let scope : Scope := ⟨gift, "Restaurierung", "Teil der Beschwer aus der ersten Zuwendung", .yes⟩
  let lost := a.vacancy
  let key : BearerLoss.LossKey := ⟨scope.key, lost.departed, lost.appointment, lost.event, lost.observedAt⟩
  let n : BearerLoss.NominalBurden := ⟨⟨scope, .yes⟩, key, .legatee, .yes, Observed.at lost.observedAt, .failedToAcquire .yes⟩
  ⟨n, .noneAfterCompleteReview key .yes, "Mika",
    .fromLegacyAccretion ⟨key, a, .allRemaining, .yes, .yes⟩⟩

open Deferred (TriggerKind Clause Mark Calendar Occurrence OccurrenceFile PersonalEvent PersonNature SiblingOrder)

def day (year : Int) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day

def openingDate := day 2024 2 29
def lastDate := day 2054 2 28
def boundaryDate := day 2054 3 1

def rule (id : String) (kind : TriggerKind := .suspensiveCondition)
    (trigger : String := "Maßgeblicher Eintritt") (affected : String := "Karla") : Clause :=
  ⟨aLegacy id, kind, trigger, affected, "Karla", "Nora", .yes, .yes⟩

def legalCalendar (c : Clause) (review : Date := day 2054 3 3) : Calendar :=
  ⟨c.s.key, ⟨c.s.key.fall, openingDate, .yes⟩, ⟨c.s.asOf, review, .yes⟩,
    if compare review boundaryDate == .lt then none else some ⟨⟨80, boundaryDate, .yes⟩, .yes⟩⟩

def noInTime (c : Clause) : OccurrenceFile := .checkedAbsence ⟨c.key, ⟨80, boundaryDate, .yes⟩, .yes⟩

def delayed (c : Clause) (review : Date := day 2054 3 3) : Deferred.Facts :=
  ⟨c, legalCalendar c review, noInTime c, .noApplicableFacts ⟨c.key, c.s.asOf, .yes⟩,
    .noApplicableFacts ⟨c.key, c.s.asOf, .yes⟩⟩

def observed (c : Clause) (atTick : Tick) (asDate : Date) (first : Evidence := .yes) : Occurrence :=
  ⟨c.key, ⟨atTick, asDate, .yes⟩, .yes, .yes, first⟩

def personal (c : Clause) (status : PersonNature) : PersonalEvent :=
  ⟨c.key, c.affected, .bearer, c.s.key.fall, status, .yes⟩

def sibling (c : Clause) (birthEvent : String) (coversOtherTrigger : Evidence := .unknown) : SiblingOrder :=
  ⟨c.key, c.burdened, .successiveHeir, birthEvent, c.recipient, c.recipient, .yes, .yes, coversOtherTrigger⟩

private def report (s : Scope) (description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ({s.gift.will.review with description := description} : TestamentaryDesignations.Evaluation).toCase findings issues

private def reportLoss (f : BearerLoss.Facts) (description : String) : PackageCase :=
  report f.original.s description f.findings
    ["Geprüft sind Fortbestand nach Nichtanfall und der genau bezeichnete Umfang der Beschwer. Erfüllung und allgemeine Durchsetzbarkeit bleiben eigene Fragen."]

private def reportTime (f : Deferred.Facts) (description : String) : PackageCase :=
  report f.clause.s description f.findings
    ["Die Ergebnisse betreffen die gesetzliche Dreißigjahresgrenze für genau den bezeichneten aufschiebenden Umstand. Die Rechtswirksamkeit im Übrigen und der tatsächliche Anfall bleiben getrennte Fragen."]

def cases : List PackageCase := [
  reportLoss (retained "V2161-fortbestand-und-unmittelbare-neue-beschwer")
    "Karla erwirbt den zunächst beschwerten Erbteil rechtlich nicht. Mika erwirbt unmittelbar den frei gewordenen Teil. Der zugeordnete Wirkungsbeginn ist ab Erbfall bezeugt.",
  let f := retained "V2161-fortbestand-empfaenger-der-beschwer-offen"
  reportLoss {f with benefit := .unknown}
    "Karlas Stellung fällt rechtlich nicht an. Adas Wille zur Fortgeltung ist geklärt. Wer den weggefallenen Anteil unmittelbar erhält, bleibt offen.",
  let f := retained "V2161-erwerb-nur-mittelbare-folge"
  reportLoss {f with benefit := .verified (direct f.original .no)}
    "Karlas vorgesehener Erbteil fällt nicht an. Mikas festgestellter Erwerb kommt ihm nur aufgrund eines späteren Zwischenerwerbs zugute.",
  let f := retained "V2161-ausdruecklich-anderer-erblasserwille"
  reportLoss {f with direction := .contrary f.original.target .yes}
    "Für den Ausfall der ursprünglich Beschwerten sieht Ada ausdrücklich vor, dass das Vermächtnis entfallen soll.",
  let f := retained "V2161-frueher-erworben-danach-weggefallen"
  let n := {f.original with acquisitionStatus := .endedOnlyAfterAcquisition}
  reportLoss {f with original := n}
    "Karla hatte die Stellung bereits endgültig erworben und verlor sie erst später. Ihr Fall ist nicht als rückwirkender Nichtanfall festgestellt.",
  let f := retained "V2161-fremder-auslegungsbeleg"
  let key := {f.original.target with event := "Anderer Nichtanfall"}
  reportLoss {f with direction := .noneAfterCompleteReview key .yes}
    "Die Auslegungsakte ohne abweichenden Willen beschreibt eine andere Wegfallkonstellation. Der für Karlas konkreten Ausfall maßgebliche Wille bleibt offen.",
  reportLoss (accretionBridge "V2161-unmittelbare-anwachsung-eines-vermaechtnisanteils")
    "Lea verstirbt vor dem Erbfall. Auf ihrer ursprünglich vorgesehenen Gemäldeposition lag ein eigenes Untervermächtnis. Mika erhält unmittelbar den genau zugeordneten Teil durch Anwachsung.",
  let c := rule "V2162-aufschiebende-bedingung-fristablauf"
  reportTime (delayed c)
    "Der Erbfall trat am 29. Februar 2024 ein. Die Ereignisakte reicht bis zum 1. März 2054 und belegt weder rechtzeitigen Bedingungseintritt noch einschlägige Ausnahmen.",
  let c := rule "V2162-anfangstermin-am-letzten-tag" .initialTerm
  let f := delayed c
  reportTime {f with history := .happened (observed c 78 lastDate)}
    "Der maßgebliche Anfangstermin tritt am rechnerisch letzten Tag, dem 28. Februar 2054, ein. Ein späterer Fristablauf sperrt diesen rechtzeitig erfüllten Zweig nicht.",
  let c := rule "V2162-anfangstermin-am-ersten-ausgeschlossenen-tag" .initialTerm
  let f := delayed c
  reportTime {f with history := .happened (observed c 80 boundaryDate)}
    "Der Anfangstermin tritt erstmals am Sonntag, dem 1. März 2054, ein. Der tatsächliche Eintritt ist zu spät für die gesetzliche Dreißigjahresgrenze.",
  let c := rule "V2162-am-letzten-tag-noch-nicht-abgelaufen"
  let f := delayed c lastDate
  reportTime {f with history := .unknown}
    "Am 28. Februar 2054 ist die Bedingung noch ungeklärt. Der rechnerisch letzte Kalendertag ist bei der Prüfung noch nicht abgelaufen.",
  let c := rule "V2162-unbekanntes-frueheres-ereignis"
  let f := delayed c
  reportTime {f with history := .happened (observed c 80 boundaryDate .unknown)}
    "Ein Bedingungseintritt wird für den ersten ausgeschlossenen Tag angegeben. Die Akte kann einen früheren rechtlich maßgeblichen Eintritt nicht ausschließen.",
  let c := rule "V2162-unvollstaendige-akte-zur-frist"
  reportTime {delayed c with history := .unknown}
    "Die errechnete Dreißigjahresgrenze ist überschritten. Ob die Bedingung zuvor eingetreten war, bleibt wegen der offenen Ereignisakte ungeklärt.",
  let c := rule "V2162-rechtzeitige-zeugung-geburt-offen" .conception "Zeugung der bedachten Nora" "Nora"
  let f := delayed c
  reportTime {f with history := .happened (observed c 75 (day 2054 2 20))}
    "Nora war beim Erbfall noch nicht gezeugt. Die rechtzeitige Zeugung ist für Februar 2054 festgestellt. Ein Beleg über die Geburt liegt noch nicht vor.",
  let c := rule "V2162-verspaetete-zeugung" .conception "Zeugung der bedachten Nora" "Nora"
  let f := delayed c
  reportTime {f with history := .happened (observed c 80 boundaryDate)}
    "Nora war beim Erbfall noch nicht gezeugt. Ihre erste rechtlich festgestellte Zeugung liegt auf dem ersten ausgeschlossenen Kalendertag.",
  let c := rule "V2162-person-erst-nach-30-jahren-bestimmt" .laterIdentity "Wahlbestimmendes Ereignis" "Nora"
  let f := delayed c
  reportTime {f with history := .happened (observed c 81 (day 2054 3 2))}
    "Die Identität der Bedachten hängt von einem erst nach dem Erbfall eintretenden Ereignis ab. Der erste festgestellte maßgebliche Eintritt liegt nach der Dreißigjahresgrenze.",
  let c := rule "V2162-unbelegte-datierung-des-erbfalls"
  let f := delayed c
  let cal := f.calendar
  reportTime {f with calendar := {cal with opening := ⟨cal.opening.tick, cal.opening.day, .unknown⟩}}
    "Die Folge des nicht rechtzeitigen Eintritts ist geltend gemacht. Die zivile Datierung des Erbfalls im ausgewählten Zeitkalender ist noch nicht belegt.",
  let c := rule "V2162-vortag-nach-belegtem-tagesbeginn"
  let f := delayed c
  reportTime {f with history := .happened (observed c 81 lastDate)}
    "Der Bedingungseintritt ist auf den Vortag datiert. Seine Ereignismarke liegt aber nach der belegten Mitternacht des ersten ausgeschlossenen Tages.",
  let c := rule "V2162-negativakte-vor-belegtem-tagesbeginn"
  let f := delayed c
  reportTime {f with history := .checkedAbsence ⟨c.key, ⟨79, boundaryDate, .yes⟩, .yes⟩}
    "Der Abschluss der Ereignisakte ist auf den ersten ausgeschlossenen Tag datiert. Seine Ereignismarke liegt vor dem belegten Beginn dieses Tages.",
  let c := rule "V2163-lebende-beschwerte-persoenliche-bedingung"
  let f := delayed c
  reportTime {f with personal := .provided (personal c (.natural .yes)), history := .unknown}
    "Die Bedingung hängt vom bestimmten Ereignis in Karlas Person ab. Karla lebte beim Erbfall. Der spätere Bedingungseintritt selbst ist offen.",
  let c := rule "V2163-fremder-persoenlicher-ereignistraeger"
  let f := delayed c
  reportTime {f with personal := .provided ⟨c.key, "Fremde Person", .bearer, c.s.key.fall, .natural .no, .no⟩}
    "Die Auskunft über Lebensstatus und Ereignisbezug betrifft eine andere Person als die in der Klausel bezeichnete Karla.",
  let c := rule "V2163-juristische-person-als-ereignistraegerin"
  let f := delayed c
  reportTime {f with personal := .provided (personal c (.juristic .yes)), sibling := .unknown}
    "Die konkret beschwerte Ereignisträgerin ist laut bezeugter Rollen- und Rechtsformakte eine juristische Person. Der Eintritt war bei Ablauf nicht festgestellt.",
  let c := rule "V2163-geschwistergeburt-zugunsten-genau-der-schwester" .laterIdentity "Geburt der Schwester" "Nora"
  let f := delayed c
  reportTime {f with sibling := .provided (sibling c c.trigger), history := .unknown}
    "Karla ist als Nacherbin mit einem Vermächtnis für den Fall der Geburt ihrer Schwester beschwert. Die Klausel bestimmt gerade diese Schwester als Bedachte.",
  let c := rule "V2163-geschwistergeburt-auch-wenn-zeugung-offen" .conception "Zeugung der Schwester" "Nora"
  let f := delayed c
  reportTime {f with sibling := .provided (sibling c "Geburt der Schwester" .yes), history := .unknown}
    "Nora war beim Erbfall noch nicht gezeugt. Die nach dem Ausfalltatbestand berücksichtigte Klausel ist zugunsten genau dieser später geborenen Schwester angeordnet.",
  let c := rule "V2163-geschwistergeburt-selbstaendiger-anfangstermin-offen" .initialTerm "Fester Anfangstermin" "Nora"
  let f := delayed c
  reportTime {f with sibling := .provided (sibling c "Geburt der Schwester"), history := .unknown}
    "Die Klausel begünstigt eine später geborene Schwester. Für ihren gesonderten festen Anfangstermin fehlt ein Nachweis, dass die Geburtsanordnung die Fristfrage auch für diesen Termin rechtlich erfasst.",
  let c := rule "V2163-geschwistergeburt-fremdes-ereignis" .laterIdentity "Geburt der Schwester" "Nora"
  let f := delayed c
  reportTime {f with sibling := .provided (sibling c "Geburt einer anderen Person")}
    "Ein Beleg zur Geburt betrifft ein anderes Ereignis. Ob die für Noras Zuwendung angedachte Geschwistergeburt dieselbe Bedingung erfüllt, bleibt ungeklärt.",
  let c := rule "V2163-geschwistergeburt-und-juristische-person-streitig"
  let f := delayed c
  reportTime {f with personal := .provided (personal c (.juristic .yes)), sibling := .provided (sibling c c.trigger)}
    "Dieselbe Belastete ist als juristische Person nachgewiesen. Die Akte behauptet daneben eine Geschwisterzuordnung zu genau dieser Person innerhalb derselben Klausel."]

theorem bearer_loss_preservation_and_immediate_liability_have_distinct_requirements :
    let f := retained "Beweis §2161 unmittelbare Wirkung"
    let uncertain := {f with benefit := .unknown}
    let indirect := {f with benefit := .verified (direct f.original .no)}
    let later := {f with original := {f.original with acquisitionStatus := .endedOnlyAfterAcquisition}}
    let conflict := {f with direction := .contrary f.original.target .yes}
    f.preserved.established = true ∧ f.newBearer.established = true ∧
    uncertain.preserved.established = true ∧ uncertain.newBearer.established = false ∧ uncertain.newBearer.established false = false ∧
    indirect.preserved.established = true ∧ indirect.newBearer.established false = true ∧
    later.preserved.established false = true ∧ conflict.preserved.established false = true := by decide

theorem directly_acquired_burden_uses_precise_inherited_legacy_accretion :
    let f := accretionBridge "Beweis §2161 unmittelbare Anwachsung"
    let unfounded := {f with candidate := "Nicht Begünstigte"}
    let foreign := {f.original.target with event := "Fremder Auslöser"}
    let unsettled := {f with direction := .noneAfterCompleteReview foreign .yes}
    f.newBearer.established = true ∧ unfounded.newBearer.established false = true ∧
    unsettled.preserved.established = false ∧ unsettled.preserved.established false = false := by decide

theorem anchored_calendar_expiry_uses_the_last_calendar_day_and_no_weekday_substitution :
    let c := rule "Beweis Kalendertag §2162"
    let base := delayed c
    let datedLate := {base with history := .happened (observed c 80 boundaryDate)}
    let before := delayed c lastDate
    let last := {base with history := .happened (observed c 75 lastDate)}
    base.calendar.lastDay = some lastDate ∧ base.calendar.firstExcluded = some boundaryDate ∧
    base.calendar.effectTick c = some 80 ∧ base.expired.established = true ∧
    datedLate.expired.established = true ∧ (before.calendar.stillBefore c).established = true ∧
    last.eventBeforeLimit.established = true ∧ last.expired.established false = true := by decide

theorem calendar_mark_prevents_inconsistent_event_and_absence_evidence :
    let c := rule "Beweis Konsistenz des Fristbeginns"
    let f := delayed c
    let previousDayAfterMidnight := {f with history := .happened (observed c 81 lastDate)}
    let allegedClosedOnFirstDay := {f with history := .checkedAbsence ⟨c.key, ⟨79, boundaryDate, .yes⟩, .yes⟩}
    let eventAtMidnight := {f with history := .happened (observed c 80 boundaryDate)}
    previousDayAfterMidnight.eventBeforeLimit.gaps.any (·.evidence == .disputed) = true ∧
    previousDayAfterMidnight.notBarredByLimit.established = false ∧
    allegedClosedOnFirstDay.eventBeforeLimit.gaps.any (·.evidence == .disputed) = true ∧
    allegedClosedOnFirstDay.expired.established = false ∧
    eventAtMidnight.expired.established = true := by decide

theorem delayed_person_triggers_and_unproved_earlier_occurrence_remain_separate :
    let c := rule "Beweis rechtzeitige Zeugung" .conception "Zeugung" "Nora"
    let base := delayed c
    let early := {base with history := .happened (observed c 76 lastDate)}
    let after := {base with history := .happened (observed c 82 (day 2054 3 2))}
    let unresolved := {base with history := .happened (observed c 82 (day 2054 3 2) .unknown)}
    early.eventBeforeLimit.established = true ∧ early.expired.established false = true ∧
    after.expired.established = true ∧ unresolved.expired.established = false ∧ unresolved.expired.established false = false := by decide

theorem event_carrier_identity_and_corporate_bar_are_tied_to_the_same_trigger :
    let c := rule "Beweis persönlicher Ereignisträger"
    let base := delayed c
    let living := {base with personal := .provided (personal c (.natural .yes)), history := .unknown}
    let corporate := {base with personal := .provided (personal c (.juristic .yes)), sibling := .unknown}
    let wrong := {base with personal := .provided ⟨c.key, "Fremder", .bearer, c.s.key.fall, .natural .no, .no⟩}
    living.protectedByException.established = true ∧ living.expired.established false = true ∧
    corporate.juristicCarrier.established = true ∧ corporate.expired.established = true ∧
    wrong.expired.established = false ∧ wrong.expired.established false = false := by decide

theorem sibling_exception_covers_only_designated_birth_and_exact_sibling_scope :
    let a := rule "Beweis Geschwister" .laterIdentity "Geburt Nora" "Nora"
    let b := rule "Beweis Geschwister trotz Zeugung" .conception "Zeugung" "Nora"
    let z := delayed a
    let y := delayed b
    let good := {z with sibling := .provided (sibling a a.trigger)}
    let coveringConception := {y with sibling := .provided (sibling b "Geburt Nora" .yes)}
    let unbound := {z with sibling := .provided (sibling a "Andere Geburt")}
    let s := sibling a a.trigger
    let unrelated := {z with sibling := .provided {s with sibling := "Fremdes Geschwister"}}
    good.protectedByException.established = true ∧ coveringConception.protectedByException.established = true ∧
    unbound.expired.established = false ∧ unbound.expired.established false = false ∧
    unrelated.siblingException.established false = true := by decide

theorem sibling_clause_alone_does_not_link_an_independent_initial_term :
    let c := rule "Beweis Selbständigkeit des Anfangstermins" .initialTerm "Fester Anfangstermin" "Nora"
    let f := delayed c
    let bareBirth := {f with sibling := .provided (sibling c "Geburt Nora")}
    let provedScope := {f with sibling := .provided (sibling c "Geburt Nora" .yes)}
    let excludedScope := {f with sibling := .provided (sibling c "Geburt Nora" .no)}
    bareBirth.siblingException.established = false ∧ bareBirth.siblingException.established false = false ∧
    provedScope.protectedByException.established = true ∧ excludedScope.expired.established = true := by decide

end Examples

def package : Package :=
  ⟨"testamentary-legacy-continuation", "BGB §§ 2161–2163 · Wegfall des Beschwerten und Dreißigjahresgrenze", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyContinuation
