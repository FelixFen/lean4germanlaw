import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.InheritanceAcceptance

private def devolutionId := "bgb.1942.1.1.devolution-and-renunciation"
private def treasuryId := "bgb.1942.2.1.treasury-cannot-renounce"
private def acceptanceId := "bgb.1943.1.renunciation-bar"
private def deemedId := "bgb.1943.1.deemed-acceptance"
private def weeksId := "bgb.1944.1.1.six-weeks"
private def knowledgeId := "bgb.1944.2.1.knowledge-and-start"
private def notificationId := "bgb.1944.2.2.probate-notification"
private def protectionId := "bgb.1944.2.3.suspension-and-protection"
private def monthsId := "bgb.1944.3.1.six-months-abroad"
private def courtId := "bgb.1945.1.1.declaration-to-probate-court"
private def formId := "bgb.1945.1.1.declaration-form"
private def recordingId := "bgb.1945.2.1.recording-procedure"
private def proxyPowerId := "bgb.1945.3.1.certified-power"
private def proxyEvidenceId := "bgb.1945.3.2.production-of-power"
private def certificateId := "bgb.1945.3.3.notarial-certificate"
private def afterDeathId := "bgb.1946.1.after-death"
private def unconditionalId := "bgb.1947.1.no-condition-or-fixed-time"
private def splitStatutoryId := "bgb.1948.1.1.appointed-and-statutory"
private def splitVoluntaryId := "bgb.1948.2.1.will-and-inheritance-contract"
private def mistakeId := "bgb.1949.1.1.mistake-as-to-basis"
private def knownScopeId := "bgb.1949.2.1.default-known-grounds"

private def calendarRefs := ["bgb.186.1.scope", "bgb.187.1.1.event-day", "bgb.188.2.1.weeks-and-months", "bgb.193.1.next-working-day"]
private def protectiveRefs := [protectionId, "bgb.206.1.force-majeure", "bgb.210.1.1.capacity-minimum",
  "bgb.210.1.2.shorter-period", "bgb.210.2.1.procedural-capacity"]
private def timingRefs := [acceptanceId, weeksId, knowledgeId, notificationId, monthsId]
private def formRefs := [courtId, formId, recordingId, proxyPowerId, proxyEvidenceId, certificateId]

structure Context where
  id : String
  description : String
  decedent : String
  estate : String
  heir : String
  fallAt : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  deathEstablished : Evidence := .unknown
  deriving Repr

def Context.normGuard (c : Context) : Guard := .all [
  .check "Erblasser, Erbe und Nachlass sind eindeutig bezeichnet"
    (!c.decedent.isEmpty && !c.heir.isEmpty && !c.estate.isEmpty && c.decedent != c.heir),
  .fact "Zeitliche Anwendbarkeit der ausgewerteten BGB-Fassung" c.applicableText]

def Context.death (c : Context) : Guard := .all [c.normGuard,
  .fact s!"Erbfall durch Tod von {c.decedent} bei t={c.fallAt} belegt" c.deathEstablished [devolutionId, afterDeathId],
  .check s!"Erbfall t={c.fallAt} bis Bewertungszeitpunkt {c.asOf}" (c.fallAt ≤ c.asOf)]

def Context.branch (c : Context) (id subject outcome : String) (refs : List String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs, subject, outcome, .all [c.normGuard, guard], time⟩

structure Observed where
  time : Option Tick := none
  occurred : Evidence := .unknown
  deriving Repr

def Observed.at (time : Tick) : Observed := ⟨some time, .yes⟩
def Observed.absent : Observed := ⟨none, .no⟩

def Observed.byTime (e : Observed) (label : String) (t : Tick) (refs : List String) : Guard := .all [
  .fact label e.occurred refs,
  match e.time with
  | some atTime => .check s!"{label} bei t={atTime} bis t={t}" (atTime ≤ t)
  | none => .fact (label ++ " zeitlich festgestellt") .unknown refs]

inductive BasisKind where
  | statutory | testament | inheritanceContract
  deriving BEq, DecidableEq, Repr

inductive NominalPeriod where
  | sixWeeks | sixMonths
  deriving BEq, DecidableEq, Repr

def NominalPeriod.label : NominalPeriod → String
  | .sixWeeks => "sechs Wochen"
  | .sixMonths => "sechs Monate"

/-- Erste Zeitmarke nach dem jeweils rechtlich berechneten Ablauf. Die
    Kalenderdaten werden durch einen zum ermittelten Fristbeginn und zur
    nominalen Dauer passenden Beleg geliefert. -/
structure DeadlineInput where
  appliesFrom : Option Tick := none
  period : Option NominalPeriod := none
  firstAfterRegularEnd : Option Tick := none
  regularBoundaryEstablished : Evidence := .unknown
  forceMajeureProtection : Evidence := .unknown
  incapacityProtection : Evidence := .unknown
  firstAfterProtectedEnd : Option Tick := none
  finalBoundaryEstablished : Evidence := .unknown
  deriving Repr

structure Ground where
  id : String
  kind : BasisKind
  directlyCalled : Evidence := .unknown
  calledWithoutDispositions : Evidence := .unknown
  followsRefusalOf : List String := []
  knewDevolution : Observed := {}
  knewBasis : Observed := {}
  courtNotificationOfThisDisposition : Observed := {}
  decedentLastDomicileOnlyAbroad : Evidence := .unknown
  heirAbroadAtStart : Evidence := .unknown
  stayAssessedAt : Option Tick := none
  deadline : DeadlineInput := {}
  deriving Repr

def Ground.voluntary (g : Ground) : Bool := g.kind != .statutory

def Ground.notification (g : Ground) (t : Tick) : Guard :=
  if g.voluntary then g.courtNotificationOfThisDisposition.byTime
    s!"Nachlassgericht hat die für {g.id} maßgebliche Verfügung von Todes wegen bekannt gegeben" t [notificationId]
  else .top

def Ground.startedBy (g : Ground) (c : Context) (t : Tick) : Guard := .all [c.death,
  .check "Bezugszeit liegt frühestens beim Erbfall" (c.fallAt ≤ t),
  g.knewDevolution.byTime s!"Erbe kennt Anfall zu Berufungsgrund {g.id}" t [knowledgeId],
  .check "Kenntnis vom Erbanfall zeitlich frühestens beim Erbfall eingetreten"
    (g.knewDevolution.time.all (c.fallAt ≤ ·)),
  g.knewBasis.byTime s!"Erbe kennt Berufungsgrund {g.id}" t [knowledgeId],
  g.notification t]

def Ground.start (g : Ground) (c : Context) : Option Tick :=
  if (g.startedBy c c.asOf).established then do
    let devolution ← g.knewDevolution.time
    let knowledge ← g.knewBasis.time
    let knownFrom := max c.fallAt (max devolution knowledge)
    if g.voluntary then g.courtNotificationOfThisDisposition.time.map (max knownFrom)
    else some knownFrom
  else none

theorem Ground.voluntary_start_not_before_notice (g : Ground) (c : Context) (notice time : Tick)
    (voluntary : g.voluntary = true) (notified : g.courtNotificationOfThisDisposition.time = some notice)
    (actual : g.start c = some time) : notice ≤ time := by
  unfold start at actual
  split at actual
  · cases hDevolution : g.knewDevolution.time with
    | none => simp [hDevolution] at actual
    | some devolution =>
      cases hBasis : g.knewBasis.time with
      | none => simp [hDevolution, hBasis] at actual
      | some basis =>
        simp [hDevolution, hBasis, voluntary, notified] at actual
        rw [← actual]
        exact Nat.le_trans (Nat.le_max_right basis notice)
          (Nat.le_trans (Nat.le_max_right devolution (max basis notice))
            (Nat.le_max_right c.fallAt (max devolution (max basis notice))))
  · contradiction

def Ground.inForeignCountry (g : Ground) (c : Context) : Guard := .any [
  .fact "Erblasser hatte seinen letzten Wohnsitz ausschließlich im Ausland" g.decedentLastDomicileOnlyAbroad [monthsId],
  match g.start c, g.stayAssessedAt with
  | some t, some locationTime =>
    if t == locationTime then .fact s!"Erbe hält sich bei Fristbeginn t={t} im Ausland auf" g.heirAbroadAtStart [monthsId]
    else .fact s!"Aufenthalt des Erben beim maßgeblichen Fristbeginn t={t} festgestellt" .unknown [monthsId]
  | _, _ => .fact "Aufenthalt des Erben beim Fristbeginn festgestellt" .unknown [monthsId]]

def Ground.duration (g : Ground) (c : Context) : Option NominalPeriod :=
  let abroad := g.inForeignCountry c
  if abroad.established then some .sixMonths
  else if abroad.established false then some .sixWeeks
  else none

def Ground.regularBoundaryGuard (g : Ground) (c : Context) : Guard :=
  let d := g.deadline
  .all [.fact "Reguläre Kalendergrenze rechtlich ermittelt" d.regularBoundaryEstablished (weeksId :: monthsId :: calendarRefs),
    match g.start c, g.duration c, d.appliesFrom, d.period, d.firstAfterRegularEnd with
    | some start, some period, some suppliedStart, some suppliedPeriod, some boundary =>
      .check s!"Kalenderbeleg zu Fristbeginn t={start}, Dauer {period.label} und erster Marke nach Ablauf t={boundary}"
        (start == suppliedStart && period == suppliedPeriod && start < boundary)
    | _, _, _, _, _ => .fact "Kalenderbeleg zum ermittelten Fristbeginn und zur Dauer vollständig" .unknown
        (weeksId :: monthsId :: calendarRefs)]

def Ground.regularBoundary (g : Ground) (c : Context) : Option Tick :=
  if (g.regularBoundaryGuard c).established then g.deadline.firstAfterRegularEnd else none

def Ground.protection (g : Ground) : Guard := .any [
  .fact "Entsprechende Hemmung wegen höherer Gewalt nach § 206 wirkt sich auf diese Frist aus"
    g.deadline.forceMajeureProtection protectiveRefs,
  .fact "Entsprechender Ablauf- oder Vertretungsschutz nach § 210 wirkt sich auf diese Frist aus"
    g.deadline.incapacityProtection protectiveRefs]

def Ground.finalBoundary (g : Ground) (c : Context) : Option Tick := do
  let nominal ← g.regularBoundary c
  let protection := g.protection
  if protection.established false then some nominal
  else if protection.established && g.deadline.finalBoundaryEstablished == .yes then
    g.deadline.firstAfterProtectedEnd.filter (nominal ≤ ·)
  else none

def Ground.expiredBy (g : Ground) (c : Context) (t : Tick) : Guard := .all [g.startedBy c t,
  match g.finalBoundary c with
  | some endTime => .check s!"Rechtlich ermittelter Fristablauf t={endTime} bis t={t}" (endTime ≤ t)
  | none => match g.regularBoundary c with
    | some endTime =>
      if t < endTime then .check s!"Vor regulärem Fristablauf t={endTime}, auch bei ausstehendem Schutzbefund" false
      else .fact "Endgültiger Fristablauf unter Einschluss der §§ 206 und 210 festgestellt" .unknown protectiveRefs
    | none => .fact "Rechtlich ermittelter Fristablauf festgestellt" .unknown timingRefs]

def Ground.timingRules (g : Ground) (c : Context) (actuallyCalled : Guard) : List (Branch String) :=
  let suffix := "-" ++ g.id
  let start := g.start c
  let nominal := g.regularBoundary c
  let endTime := g.finalBoundary c
  let out := fun id text refs guard time => c.branch (id ++ suffix) g.id text refs (.all [actuallyCalled, guard]) time
  [out "six-week-period" "Reguläre Ausschlagungsfrist beträgt sechs Wochen." [weeksId, monthsId]
    (.deny (g.inForeignCountry c)) none,
   out "six-month-period" "Die Ausschlagungsfrist beträgt wegen des maßgeblichen Auslandsbezugs sechs Monate." [monthsId]
    (g.inForeignCountry c) none,
   out "knowledge-start" "Fristbeginn nach Kenntnis vom Anfall und vom Berufungsgrund einschließlich erforderlicher Bekanntgabe festgestellt."
    [knowledgeId, notificationId] (g.startedBy c c.asOf) start,
   out "notice-floor" "Bei Berufung durch Verfügung von Todes wegen begrenzt die gerichtliche Bekanntgabe den frühesten Fristbeginn."
    [notificationId] (.all [.check "Gewillkürte Berufung" g.voluntary, g.notification c.asOf])
    g.courtNotificationOfThisDisposition.time,
   out "nominal-calendar-end" "Regulärer Ablauf ist als zu Fristbeginn und Regeldauer passender Kalenderbefund belegt."
    (timingRefs ++ calendarRefs) (g.regularBoundaryGuard c) nominal,
   out "fristen-protection-interface" "Die Schutzwirkung aus der entsprechenden Anwendung von §§ 206 oder 210 ist als Fristbefund berücksichtigt."
    protectiveRefs (.all [g.protection,
      match endTime with
      | some boundary => .check s!"Endgültiger Ablauf nach Fristschutz t={boundary} bestimmt" true
      | none => .fact "Endgültiger Ablauf nach Fristschutz bestimmt" .unknown protectiveRefs]) endTime]

inductive Action where
  | accept | disclaim
  deriving BEq, DecidableEq, Repr

inductive Scope where
  | specified (grounds : List String) | defaultKnown | unknown | disputed
  deriving Repr

inductive InstrumentForm where
  | probateRecord | publiclyCertified | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Actor where
  | heir | authorizedAgent | legalRepresentative | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive ProofKind where
  | powerDocument | notarialCertificate | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure ProxyProof where
  authorityPubliclyCertified : Evidence := .unknown
  kind : ProofKind := .unknown
  acceptableProof : Evidence := .unknown
  attached : Evidence := .unknown
  produced : Observed := {}
  deriving Repr

structure ActionEvent where
  id : String
  estate : String
  heir : String
  kind : Action
  declaredAt : Tick
  time : Tick
  scope : Scope
  happened : Evidence := .unknown
  actor : Actor := .unknown
  actorAuthorized : Evidence := .unknown
  conditioned : Evidence := .unknown
  fixedToTime : Evidence := .unknown
  mistakeAsToGround : Evidence := .unknown
  toProbateCourt : Evidence := .unknown
  form : InstrumentForm := .unknown
  courtRecordUnderBeurkG : Evidence := .unknown
  publicCertificationEstablished : Evidence := .unknown
  proxy : ProxyProof := {}
  deriving Repr

def ActionEvent.address (e : ActionEvent) (c : Context) : Guard := .all [
  .check "Erklärung betrifft genau den bezeichneten Nachlass und Erben"
    (!e.id.isEmpty && e.estate == c.estate && e.heir == c.heir),
  .check "Abgabe und rechtlicher Ereigniszeitpunkt bis zum Bezugspunkt"
    (e.declaredAt ≤ e.time ∧ e.time ≤ c.asOf),
  .fact "Bezeichnete Handlung mit Rechtsbedeutung für Annahme oder Ausschlagung festgestellt"
    e.happened [devolutionId, acceptanceId],
  .fact "Handelnde Person kann die konkrete Erklärung erbrechtlich wirksam abgeben"
    e.actorAuthorized [afterDeathId]]

def ActionEvent.afterDeath (e : ActionEvent) (c : Context) : Guard := .all [c.death,
  .check s!"Erklärung bei t={e.declaredAt} ab dem Erbfall bei t={c.fallAt}" (c.fallAt ≤ e.declaredAt)]

def ActionEvent.qualifications (e : ActionEvent) : Guard := .any [
  .fact "Erklärung enthält eine Bedingung" e.conditioned [unconditionalId],
  .fact "Erklärung enthält eine Zeitbestimmung" e.fixedToTime [unconditionalId]]

def ActionEvent.scopeFor (e : ActionEvent) (g : Ground) : Guard :=
  match e.scope with
  | .specified ids => .check s!"Erklärung ist nach Auslegung ausdrücklich auf {g.id} bezogen" (ids.contains g.id)
  | .defaultKnown =>
    if e.kind == .disclaim then g.knewBasis.byTime
      s!"Berufungsgrund {g.id} bei Erklärung der Ausschlagung bekannt" e.declaredAt [knownScopeId]
    else .fact "Berufungsgrund, für den Annahme erklärt ist, konkret beurteilt" .unknown [mistakeId]
  | .unknown => .fact s!"Erklärung betrifft Berufungsgrund {g.id}" .unknown [knownScopeId, mistakeId]
  | .disputed => .fact s!"Erklärung betrifft Berufungsgrund {g.id}" .disputed [knownScopeId, mistakeId]

def ActionEvent.probateForm (e : ActionEvent) : Guard :=
  match e.form with
  | .probateRecord => .fact "Nachlassgericht hat Niederschrift nach Beurkundungsgesetz errichtet"
      e.courtRecordUnderBeurkG [formId, recordingId]
  | .publiclyCertified => .fact "Ausschlagungserklärung liegt in öffentlich beglaubigter Form vor"
      e.publicCertificationEstablished [formId]
  | .other => .fact "Vorgeschriebene Form der Ausschlagung eingehalten" .no [formId]
  | .unknown => .fact "Vorgeschriebene Form der Ausschlagung eingehalten" .unknown [formId]
  | .disputed => .fact "Vorgeschriebene Form der Ausschlagung eingehalten" .disputed [formId]

def ActionEvent.proxyDocument (e : ActionEvent) (c : Context) (g : Ground) : Guard :=
  let p := e.proxy
  let refs := [proxyPowerId, proxyEvidenceId, certificateId]
  let proofKind := match p.kind with
    | .powerDocument | .notarialCertificate => .yes
    | .unknown => .unknown
    | .disputed => .disputed
  let production := match p.produced.time with
    | some t =>
      if c.asOf < t then .fact "Vollmachtsnachweis bis zum Bezugspunkt eingereicht" .unknown refs
      else .all [p.produced.byTime "Vollmachtsnachweis beim Nachlassgericht eingereicht" c.asOf refs,
        .any [.all [.fact "Nachweis der Ausschlagungserklärung beigefügt" p.attached refs,
            .check "Beifügung beim maßgeblichen Eingang der Erklärung" (e.time == t)],
          .all [.check "Nachweis nach dem maßgeblichen Eingang nachgebracht" (e.time < t),
            .deny (g.expiredBy c t)]]]
    | none => .fact "Zeit der Beifügung oder Nachreichung des Vollmachtsnachweises belegt" .unknown refs
  .all [.fact "Bevollmächtigter besitzt die öffentlich beglaubigte Vollmacht" p.authorityPubliclyCertified refs,
    .fact "Vollmachtsurkunde oder notarielle Vollmachtsbescheinigung vorgelegt" proofKind refs,
    .fact "Nachweis betrifft gerade diese Vollmacht und ist im Übrigen geeignet" p.acceptableProof refs,
    production]

def ActionEvent.actorDocument (e : ActionEvent) (c : Context) (g : Ground) : Guard :=
  match e.actor with
  | .heir | .legalRepresentative => .top
  | .authorizedAgent => e.proxyDocument c g
  | .unknown => .fact "Rolle der handelnden Person und erforderlicher Vollmachtsnachweis belegt" .unknown [proxyPowerId]
  | .disputed => .fact "Rolle der handelnden Person und erforderlicher Vollmachtsnachweis belegt" .disputed [proxyPowerId]

def ActionEvent.disclaimerForm (e : ActionEvent) (c : Context) (g : Ground) : Guard := .all [
  .fact "Ausschlagung ist beim rechtlich zuständigen Nachlassgericht eingegangen" e.toProbateCourt [courtId],
  e.probateForm, e.actorDocument c g]

structure Facts where
  context : Context
  grounds : List Ground
  groundsClosed : Evidence := .unknown
  treasuryAsRecipient : Evidence := .unknown
  events : List ActionEvent := []
  eventsClosed : Evidence := .unknown
  deriving Repr

structure Terminal where
  event : ActionEvent
  ground : String
  enabled : Guard

private def eventOrder : List ActionEvent → Bool
  | [] | [_] => true
  | first :: second :: rest => first.time < second.time && eventOrder (second :: rest)

private def distinct {α : Type} [BEq α] (xs : List α) : Bool := xs.eraseDups.length == xs.length

def Facts.chronology (f : Facts) : Bool := eventOrder f.events && distinct (f.events.map (·.id))

def Facts.groundsIdentified (f : Facts) : Bool :=
  distinct (f.grounds.map (·.id)) && distinct (f.grounds.map (·.kind)) && f.grounds.all (fun g =>
    !g.id.isEmpty && distinct g.followsRefusalOf && g.followsRefusalOf.all (fun ref =>
      f.grounds.any (fun other => other.id == ref && other.voluntary)))

def Facts.common (f : Facts) : Guard := .all [f.context.death,
  .check "Berufungsgründe sind eindeutig bezeichnet und sachlich zugeordnet" f.groundsIdentified,
  .check "Entscheidungen haben eindeutig geordnete Ereigniszeiten" f.chronology]

def Facts.eventScopeClosed (f : Facts) : Guard :=
  .fact "Relevante Annahme- und Ausschlagungserklärungen bis zur Bezugnahme vollständig erfasst"
    (if f.eventsClosed == .no then .unknown else f.eventsClosed) [acceptanceId, knownScopeId]

private def triggeredBy (prior : List Terminal) (ground : String) (t : Tick) : Guard :=
  .any (prior.filterMap fun term =>
    if term.ground == ground && term.event.kind == .disclaim && term.event.time ≤ t then some term.enabled else none)

def Facts.fallback (f : Facts) (g : Ground) (prior : List Terminal) (t : Tick) : Guard := .all [
  .check "Nachfolgender Berufungsgrund ist gesetzlich und bezieht sich auf bezeichnete ausgeschlagene Verfügungen"
    (g.kind == .statutory && !g.followsRefusalOf.isEmpty),
  .fact "Erbe wäre ohne die Verfügungen von Todes wegen gesetzlich berufen" g.calledWithoutDispositions [splitStatutoryId],
  .fact "Für die gesetzliche Nachrückprüfung maßgebliche Verfügungen vollständig geprüft"
    f.groundsClosed [splitStatutoryId],
  .all (g.followsRefusalOf.map (fun basis => triggeredBy prior basis t))]

def Facts.directCall (f : Facts) (g : Ground) : Guard := .all [f.common,
  .fact s!"Erbe ist im betrachteten Erbfall unmittelbar aus {g.id} berufen" g.directlyCalled [devolutionId]]

def Facts.called (f : Facts) (g : Ground) (prior : List Terminal) (t : Tick) : Guard := .all [f.common,
  .any [f.directCall g, f.fallback g prior t]]

def Facts.treasuryBan (f : Facts) (g : Ground) : Guard := .all [
  .check "Berufungsgrund ist gesetzliches Erbrecht" (g.kind == .statutory),
  .fact "Berufener ist der Fiskus" f.treasuryAsRecipient [treasuryId]]

def Facts.noPriorDecision (f : Facts) (g : Ground) (terms : List Terminal) (t : Tick) : Guard :=
  .all [f.eventScopeClosed,
    .deny (.any (terms.filterMap fun term =>
      if term.ground == g.id && term.event.time ≤ t then some term.enabled else none))]

def Facts.noConcurrentProofIssue (f : Facts) (e : ActionEvent) (g : Ground) : Guard :=
  match e.proxy.produced.time with
  | some proofAt =>
    if e.kind == .disclaim && e.actor == .authorizedAgent &&
      f.events.any (fun next => e.time < next.time && next.time ≤ proofAt && next.time ≤ f.context.asOf &&
        !(next.scopeFor g).established false && !(next.address f.context).established false) then
      .fact "Wirkung der Nachreichung gegenüber konkurrierender Erklärung zeitlich geklärt" .unknown [proxyEvidenceId, acceptanceId]
    else .top
  | none => .top

def Facts.actionConditions (f : Facts) (e : ActionEvent) (g : Ground) : Guard :=
  let c := f.context
  .all [e.address c, e.afterDeath c, .deny e.qualifications, e.scopeFor g,
    match e.kind with
    | .accept => .deny (.fact "Erbe war bei Annahme über diesen Berufungsgrund im Irrtum" e.mistakeAsToGround [mistakeId])
    | .disclaim => .all [.deny (f.treasuryBan g), e.disclaimerForm c g,
      .deny (g.expiredBy c e.time), f.noConcurrentProofIssue e g]]

def Facts.record (f : Facts) (prior : List Terminal) (e : ActionEvent) : List Terminal :=
  let primary := f.grounds.map fun g => ⟨e, g.id, .all [f.called g prior e.time,
    f.noPriorDecision g prior e.time, f.actionConditions e g]⟩
  if e.kind != .disclaim then primary
  else
    let conditional := (f.grounds.filter (fun g => g.kind == .statutory && !g.followsRefusalOf.isEmpty)).map fun g =>
      ⟨e, g.id, Guard.all [f.common, .deny (f.called g prior e.time),
        f.fallback g (prior ++ primary) e.time, f.noPriorDecision g prior e.time, f.actionConditions e g]⟩
    primary ++ conditional

def Facts.replay (f : Facts) : List Terminal :=
  f.events.foldl (fun prior e => prior ++ f.record prior e) []

def Facts.deemed (f : Facts) (g : Ground) (terms : List Terminal) : Guard :=
  let c := f.context
  .all [f.called g terms c.asOf, g.expiredBy c c.asOf,
    match g.finalBoundary c with
    | some endTime => .all [f.called g terms endTime, f.noPriorDecision g terms (endTime - 1)]
    | none => .fact "Maßgeblicher Zeitabschnitt bis Fristablauf bestimmt" .unknown [deemedId]]

def Facts.groundOutcome (f : Facts) (active : List Terminal) (g : Ground) : List (Branch String) :=
  let c := f.context
  let called := f.called g active c.asOf
  let deemed := f.deemed g active
  let terminal := active.filter (·.ground == g.id)
  [c.branch ("devolution-" ++ g.id) g.id
      "Die Erbschaft fällt dem aus diesem Grund unmittelbar Berufenen zu. Sein Ausschlagungsrecht wird gesondert beurteilt."
      [devolutionId] (f.directCall g) (some c.fallAt),
   c.branch ("treasury-bar-" ++ g.id) g.id
      "Der Fiskus kann aus diesem gesetzlichen Berufungsgrund nicht ausschlagen."
      [treasuryId] (.all [called, f.treasuryBan g]) (some c.asOf),
   c.branch ("deemed-acceptance-" ++ g.id) g.id
      "Erbschaft gilt für diesen Berufungsgrund mit Ablauf der Ausschlagungsfrist als angenommen."
      [deemedId, weeksId, monthsId, protectionId] deemed (g.finalBoundary c),
   c.branch ("renunciation-barred-after-acceptance-" ++ g.id) g.id
      "Bereits erfolgte Annahme oder Fristablauf sperrt die Ausschlagung zu diesem Berufungsgrund."
      [acceptanceId] (.all [called, .any (deemed :: (terminal.filter (·.event.kind == .accept)).map (·.enabled))]) (some c.asOf)] ++
  g.timingRules c called ++ terminal.zipIdx.map (fun (item, i) =>
    let action := item.event.kind
    let (label, text, refs) := if action == .accept then
      ("accepted-", "Annahme für diesen Berufungsgrund wirksam festgestellt.", [acceptanceId, afterDeathId, unconditionalId, mistakeId])
      else ("disclaimed-", "Ausschlagung für diesen Berufungsgrund wirksam festgestellt.",
        timingRefs ++ formRefs ++ [afterDeathId, unconditionalId, knownScopeId, treasuryId])
    c.branch (label ++ item.event.id ++ "-" ++ g.id ++ s!"-{i}") g.id text refs item.enabled (some item.event.time))

def Facts.formAndScopeRules (f : Facts) (e : ActionEvent) (g : Ground) : List (Branch String) :=
  let c := f.context
  let entry := Guard.all [e.address c, e.afterDeath c, e.scopeFor g]
  let ending := "-" ++ e.id ++ "-" ++ g.id
  let rules := [c.branch ("condition-or-time-invalid" ++ ending) g.id
    "Bedingung oder Zeitbestimmung schließt die Erklärung in dieser Form aus."
    [unconditionalId] (.all [entry, e.qualifications]) (some e.time)]
  if e.kind == .accept then rules ++ [c.branch ("acceptance-basis-error" ++ ending) g.id
    "Annahme gilt wegen Irrtums über diesen Berufungsgrund als nicht erfolgt."
    [mistakeId] (.all [entry, .deny e.qualifications,
      .fact "Irrtum des Erben über den Berufungsgrund" e.mistakeAsToGround [mistakeId]]) (some e.time)]
  else
    let withCourt := Guard.all [entry,
      .fact "Erklärung dem zuständigen Nachlassgericht wirksam zugegangen" e.toProbateCourt [courtId]]
    let proxy := Guard.all [withCourt, .check "Bevollmächtigter handelt" (e.actor == .authorizedAgent),
      e.proxyDocument c g]
    let assessment := [
      c.branch ("probate-form" ++ ending) g.id
        "Ausschlagung gegenüber dem Nachlassgericht in der vorgeschriebenen Form nachgewiesen."
        [courtId, formId] (.all [withCourt, e.probateForm]) (some e.time),
      c.branch ("beurkg-court-record" ++ ending) g.id
        "Niederschrift nach den Vorschriften des Beurkundungsgesetzes errichtet."
        [recordingId] (.all [withCourt, .check "Probe der Niederschrift" (e.form == .probateRecord), e.probateForm]) (some e.time),
      c.branch ("authenticated-power-proof" ++ ending) g.id
        "Öffentlich beglaubigte Vollmacht und fristgerechter Vollmachtsnachweis für diese Ausschlagung festgestellt."
        [proxyPowerId, proxyEvidenceId] proxy e.proxy.produced.time,
      c.branch ("notarial-certificate" ++ ending) g.id
        "Notarielle Bescheinigung dient als fristgerechter Nachweis der Vollmacht."
        [certificateId] (.all [proxy, .check "Notarielle Bescheinigung vorgelegt" (e.proxy.kind == .notarialCertificate)])
        e.proxy.produced.time]
    let defaultScope := match e.scope with
      | .defaultKnown => [c.branch ("default-to-known-ground" ++ ending) g.id
          "Dieser Berufungsgrund wird von der nach der Zweifelsregel ausgelegten Ausschlagung erfasst."
          [knownScopeId] entry (some e.declaredAt)]
      | _ => []
    rules ++ assessment ++ defaultScope

def Facts.splitRules (f : Facts) : List (Branch String) :=
  let c := f.context
  let bases := f.grounds
  let statutory := bases.find? (·.kind == .statutory)
  let directlyVoluntary := .any (bases.filter (·.voluntary) |>.map (f.directCall ·))
  let directAt := fun kind => .any (bases.filter (·.kind == kind) |>.map (f.directCall ·))
  [c.branch "split-appointed-and-statutory" c.heir
    "Der eingesetzte Erbe kann aus der Verfügung ausschlagen und aus seiner ohne die Verfügung bestehenden gesetzlichen Berufung annehmen."
    [splitStatutoryId] (.all [f.common, directlyVoluntary,
      statutory.elim (.fact "Ersatzweise gesetzliche Berufung belegt" .unknown [splitStatutoryId]) (fun g =>
        .fact "Ohne die Verfügung wäre der Erbe gesetzlich berufen" g.calledWithoutDispositions [splitStatutoryId])]),
   c.branch "split-will-and-contract" c.heir
    "Bei Berufung durch Testament und Erbvertrag ist Annahme aus einem und Ausschlagung aus dem anderen Berufungsgrund möglich."
    [splitVoluntaryId] (.all [f.common, directAt .testament, directAt .inheritanceContract])]

def Facts.findings (f : Facts) : List (Branch String) :=
  let c := f.context
  let terms := f.replay
  let phases := f.events.map fun e => c.branch ("after-fall-" ++ e.id) c.heir
    "Annahme oder Ausschlagung ist nach dem Erbfall zeitlich möglich, wenn die weiteren Voraussetzungen vorliegen."
    [afterDeathId] (.all [e.address c, e.afterDeath c]) (some e.declaredAt)
  let mistakes := f.events.filterMap fun e =>
    if e.kind == .accept then some (c.branch ("mistaken-acceptance-" ++ e.id) c.heir
      "Bewertete Annahme gilt wegen Irrtums über den Berufungsgrund als nicht erfolgt."
      [mistakeId] (.all [e.address c, e.afterDeath c, .deny e.qualifications,
        .fact "Irrtum des Erben über den Berufungsgrund" e.mistakeAsToGround [mistakeId]]) (some e.time))
    else none
  phases ++ mistakes ++ f.splitRules ++ f.grounds.flatMap (f.groundOutcome terms) ++
  f.events.flatMap fun e => f.grounds.flatMap (f.formAndScopeRules e)

def Facts.toPackageCase (f : Facts) : PackageCase :=
  let findings := f.findings
  let premises := (findings.flatMap fun b => b.guard.premises).eraseDups
  let issues := (if f.chronology && f.groundsIdentified then [] else
      ["Eingabeproblem: Uneindeutige Berufungsgründe oder nicht eindeutig geordnete Erklärungsgeschichte."]) ++
    (if premises.any (·.evidence == .disputed) then ["Mindestens eine Fallprämisse ist widersprüchlich belegt."] else [])
  ⟨f.context.id, f.context.description, findings, some f.context.asOf, premises, issues⟩

namespace Examples

private def ctx (id description : String) (asOf : Tick) : Context :=
  ⟨id, description, "E", "Nachlass N", "H", 2, asOf, .yes, .yes⟩

private def knownDeadline (start : Tick) (period : NominalPeriod) (endTime : Tick) : DeadlineInput := {
  appliesFrom := some start
  period := some period
  firstAfterRegularEnd := some endTime
  regularBoundaryEstablished := .yes
  forceMajeureProtection := .no
  incapacityProtection := .no }

private def statutory : Ground := {
  id := "S"
  kind := .statutory
  directlyCalled := .yes
  knewDevolution := .at 4
  knewBasis := .at 6
  decedentLastDomicileOnlyAbroad := .no
  stayAssessedAt := some 6
  heirAbroadAtStart := .no
  deadline := knownDeadline 6 .sixWeeks 14 }

private def testament : Ground := { statutory with
  id := "T"
  kind := .testament
  knewBasis := .at 5
  courtNotificationOfThisDisposition := .at 9
  stayAssessedAt := some 9
  deadline := knownDeadline 9 .sixWeeks 20 }

private def contract : Ground := { testament with
  id := "V"
  kind := .inheritanceContract
  knewBasis := .at 7
  courtNotificationOfThisDisposition := .at 10
  stayAssessedAt := some 10
  deadline := knownDeadline 10 .sixWeeks 24 }

private def action (id : String) (kind : Action) (time : Tick) (grounds : List String) : ActionEvent := {
  id
  estate := "Nachlass N"
  heir := "H"
  kind
  declaredAt := time
  time
  scope := .specified grounds
  happened := .yes
  actor := .heir
  actorAuthorized := .yes
  conditioned := .no
  fixedToTime := .no
  mistakeAsToGround := .no
  toProbateCourt := .yes
  form := .probateRecord
  courtRecordUnderBeurkG := .yes }

private def direct : Facts := {
  context := ctx "E1942-devolution" "Gesetzlicher Erbe ist beim Erbfall berufen. An diesem Bewertungszeitpunkt ist keine Annahme oder Ausschlagung erklärt." 8
  grounds := [statutory]
  groundsClosed := .yes
  treasuryAsRecipient := .no
  eventsClosed := .yes }

private def treasury : Facts := { direct with
  context := { (ctx "E1942-treasury" "Der Fiskus ist als gesetzlicher Erbe berufen und versucht auszuschlagen." 10) with heir := "Fiskus" }
  treasuryAsRecipient := .yes
  events := [{ (action "A" .disclaim 8 ["S"]) with heir := "Fiskus" }] }

private def treasuryAppointed : Facts := { treasury with
  context := { (ctx "E1942-treasury-appointed" "Fiskus ist durch Testament eingesetzt und erklärt formgerecht die Ausschlagung. Der gesetzliche Fiskusausschluss greift hier nicht." 12) with heir := "Fiskus" }
  grounds := [testament]
  events := [{ (action "A" .disclaim 11 ["T"]) with heir := "Fiskus" }] }

private def priorAcceptance : Facts := { direct with
  context := ctx "E1943-after-acceptance" "Auf eine wirksame Annahme bei t=7 folgt bei t=8 eine ansonsten formgerechte Ausschlagung desselben Grundes." 12
  events := [{ (action "N" .accept 7 ["S"]) with form := .other, toProbateCourt := .no },
    action "A" .disclaim 8 ["S"]] }

private def expiry : Facts := { direct with
  context := ctx "E1943-lapse" "Die rechtlich vorgegebene erste Zeitmarke nach Fristablauf ist t=14. Keine Ausschlagung bis dahin." 15 }

private def atExpiry : Facts := { expiry with
  context := ctx "E1943-first-after-deadline" "Ausschlagung geht genau auf der ersten Marke nach Fristablauf ein." 15
  events := [action "A" .disclaim 14 ["S"]] }

private def writtenBeforeDeath : Facts := { direct with
  context := ctx "E1946-prior-death" "Annahmeerklärung wurde vor dem Erbfall abgegeben und erst nachher als Ereignis erfasst." 8
  events := [{ (action "N" .accept 5 ["S"]) with declaredAt := 1 }] }

private def conditional : Facts := { direct with
  context := ctx "E1947-conditional" "Annahme unter Bedingung, Ausschlagung unter einer Zeitbestimmung." 12
  events := [{(action "N" .accept 7 ["S"]) with conditioned := .yes}, {(action "A" .disclaim 8 ["S"]) with fixedToTime := .yes}] }

private def durationOrdinary : Facts := { direct with
  context := ctx "E1944-six-weeks" "Kenntnis vom Erbanfall bei t=4 und vom Berufungsgrund bei t=6. Kein gesetzlicher Auslandsbezug." 12 }

private def willAnnouncement : Facts := { direct with
  context := ctx "E1944-announcement" "Kenntnis vom Anfall und Testament schon vor der gerichtlichen Bekanntgabe bei t=9." 14
  grounds := [testament] }

private def willNoticeBeforeKnowledge : Facts := { willAnnouncement with
  context := ctx "E1944-knowledge-later" "Gerichtliche Bekanntgabe t=9. Die erste für den Fristbeginn nötige Kenntnis vom Berufungsgrund ist erst bei t=12 belegt." 14
  grounds := [{ testament with
    knewBasis := .at 12
    stayAssessedAt := some 12
    deadline := knownDeadline 12 .sixWeeks 23 }] }

private def willAnnouncementOpen : Facts := { willAnnouncement with
  context := ctx "E1944-announcement-open" "Anfall und Berufungsgrund sind bekannt. Gerichtliche Bekanntgabe ist weder belegt noch ausgeschlossen." 22
  grounds := [{ testament with courtNotificationOfThisDisposition := {} }] }

private def actualNoKnowledge : Facts := { direct with
  context := ctx "E1944-no-knowledge" "Kenntnis vom Anfall ist bis zur Betrachtung ausdrücklich ausgeschlossen, die Ausschlagung ist als Erklärung erfasst." 12
  grounds := [{ statutory with knewDevolution := .absent }]
  events := [action "A" .disclaim 8 ["S"]] }

private def decedentAbroad : Facts := { direct with
  context := ctx "E1944-decedent-abroad" "Letzter Wohnsitz des Erblassers lag nur im Ausland. Aufenthalt des Erben ist nicht festgestellt." 20
  grounds := [{ statutory with
    decedentLastDomicileOnlyAbroad := .yes
    heirAbroadAtStart := .unknown
    stayAssessedAt := none
    deadline := knownDeadline 6 .sixMonths 35 }] }

private def heirAbroad : Facts := { decedentAbroad with
  context := ctx "E1944-heir-abroad" "Letzter Wohnsitz des Erblassers liegt nicht ausschließlich im Ausland. Der Erbe befindet sich beim Fristbeginn im Ausland." 20
  grounds := [{ statutory with heirAbroadAtStart := .yes, deadline := knownDeadline 6 .sixMonths 35 }] }

private def heirStayWrongTime : Facts := { heirAbroad with
  context := ctx "E1944-wrong-stay-time" "Aufenthalt des Erben im Ausland ist für t=7 belegt. Der Fristbeginn liegt bei t=6. Sein Aufenthalt zu t=6 bleibt offen." 20
  grounds := [{ statutory with
    heirAbroadAtStart := .yes
    stayAssessedAt := some 7
    deadline := knownDeadline 6 .sixMonths 35 }] }

private def forceProtection : Facts := { expiry with
  context := ctx "E1944-force-majeure" "Hemmung nach § 206 ist gesondert beurteilt, maßgeblicher Fristablauf erst bei t=18. Eingang der Ausschlagung bei t=16." 19
  grounds := [{ statutory with deadline := { statutory.deadline with
    forceMajeureProtection := .yes
    firstAfterProtectedEnd := some 18
    finalBoundaryEstablished := .yes } }]
  events := [action "A" .disclaim 16 ["S"]] }

private def incapacityProtection : Facts := { expiry with
  context := ctx "E1944-representation-protection" "Der rechtlich festgestellte Ablauf- oder Vertretungsschutz nach § 210 verschiebt den Ablauf auf t=21." 22
  grounds := [{ statutory with deadline := { statutory.deadline with
    incapacityProtection := .yes
    firstAfterProtectedEnd := some 21
    finalBoundaryEstablished := .yes } }] }

private def unknownProtection : Facts := { expiry with
  context := ctx "E1944-protection-open" "Die reguläre Frist ist abgelaufen. Ob entsprechender Fristschutz die endgültige Grenze verschiebt, ist offen." 18
  grounds := [{ statutory with deadline := { statutory.deadline with forceMajeureProtection := .unknown } }] }

private def beforeRegularWithOpenProtection : Facts := { unknownProtection with
  context := ctx "E1944-early-despite-open-protection" "Formgerechte Ausschlagung liegt vor regulärem Fristablauf. Über mögliche Schutzwirkungen muss dafür nicht entschieden werden." 13
  events := [action "A" .disclaim 12 ["S"]] }

private def probateRecord : Facts := { direct with
  context := ctx "E1945-record" "Formgerechte Ausschlagung zur Niederschrift des Nachlassgerichts. Gericht hat nach Beurkundungsgesetz protokolliert." 12
  events := [action "A" .disclaim 8 ["S"]] }

private def publicCertification : Facts := { probateRecord with
  context := ctx "E1945-certified" "Öffentlich beglaubigte Ausschlagungserklärung rechtzeitig beim Nachlassgericht eingegangen." 12
  events := [{ (action "A" .disclaim 8 ["S"]) with form := .publiclyCertified, publicCertificationEstablished := .yes }] }

private def wrongCourt : Facts := { publicCertification with
  context := ctx "E1945-wrong-court" "Die öffentlich beglaubigte Erklärung ist ausdrücklich nicht beim zuständigen Nachlassgericht eingegangen." 12
  events := [{ (action "A" .disclaim 8 ["S"]) with
    form := .publiclyCertified
    publicCertificationEstablished := .yes
    toProbateCourt := .no }] }

private def simpleLetter : Facts := { probateRecord with
  context := ctx "E1945-wrong-form" "Einfacher Brief beim Nachlassgericht. Gerichtliche Niederschrift oder öffentliche Beglaubigung liegt nicht vor." 12
  events := [{ (action "A" .disclaim 8 ["S"]) with form := .other }] }

private def proxyEvent : ActionEvent := { (action "A" .disclaim 8 ["S"]) with
  actor := .authorizedAgent
  form := .publiclyCertified
  publicCertificationEstablished := .yes
  proxy := {
    authorityPubliclyCertified := .yes
    kind := .powerDocument
    acceptableProof := .yes
    attached := .yes
    produced := .at 8 } }

private def attachedPower : Facts := { probateRecord with
  context := ctx "E1945-power-attached" "Bevollmächtigter legt öffentlich beglaubigte Vollmacht seiner formgerechten Erklärung bei." 12
  events := [proxyEvent] }

private def notarialProof : Facts := { attachedPower with
  context := ctx "E1945-certificate-later" "Öffentlich beglaubigte Vollmacht besteht. Der Bevollmächtigte reicht ihre notarielle Bescheinigung bei t=11 vor Fristablauf nach." 12
  events := [{ proxyEvent with proxy := { proxyEvent.proxy with
    kind := .notarialCertificate
    attached := .no
    produced := .at 11 } }] }

private def notarizedProofPending : Facts := { notarialProof with
  context := ctx "E1945-certificate-pending" "Bewertungszeitpunkt vor der in der Chronologie erst später belegten Nachreichung." 10 }

private def notarizedProofLate : Facts := { notarialProof with
  context := ctx "E1945-certificate-expired" "Notarielle Bescheinigung geht dem Gericht erst auf der ersten Marke nach Fristablauf zu." 15
  events := [{ proxyEvent with proxy := { proxyEvent.proxy with
    kind := .notarialCertificate
    attached := .no
    produced := .at 14 } }] }

private def unqualifiedPower : Facts := { notarialProof with
  context := ctx "E1945-uncertified-power" "Notarielle Bescheinigung wurde rechtzeitig eingereicht. Eine öffentlich beglaubigte Vollmacht fehlt ausdrücklich." 12
  events := [{ proxyEvent with proxy := { proxyEvent.proxy with
    authorityPubliclyCertified := .no
    kind := .notarialCertificate
    attached := .no
    produced := .at 11 } }] }

private def mistakenAcceptance : Facts := { priorAcceptance with
  context := ctx "E1949-mistaken-ground" "Erbe war bei erklärter Annahme über den Berufungsgrund im Irrtum. Danach erklärt er die formgerechte Ausschlagung." 12
  events := [{ (action "N" .accept 7 ["S"]) with mistakeAsToGround := .yes }, action "A" .disclaim 8 ["S"]] }

private def pendingMistake : Facts := { mistakenAcceptance with
  context := ctx "E1949-mistake-open" "Es steht nicht fest, ob der Erbe bei Annahme über seinen Berufungsgrund irrte." 12
  events := [{ (action "N" .accept 7 ["S"]) with mistakeAsToGround := .unknown }, action "A" .disclaim 8 ["S"]] }

private def misidentifiedTitle : Facts := { mistakenAcceptance with
  context := ctx "E1949-misidentified-title" "Die erklärte Annahme beruft sich irrtümlich auf einen in diesem Erbfall tatsächlich nicht bestehenden Grund." 12
  events := [{ (action "N" .accept 7 ["vermeintlicher Titel"]) with mistakeAsToGround := .yes },
    action "A" .disclaim 8 ["S"]] }

private def statutoryFallback : Ground := { statutory with
  directlyCalled := .no
  calledWithoutDispositions := .yes
  followsRefusalOf := ["T"]
  knewDevolution := .at 13
  stayAssessedAt := some 13
  deadline := knownDeadline 13 .sixWeeks 27 }

private def appointedAndStatutory : Facts := { direct with
  context := ctx "E1948-appointed-statutory" "Der testamentarisch Eingesetzte wäre ohne Testament gesetzlicher Erbe. Er schlägt bei t=11 ausdrücklich nur als eingesetzter Erbe aus und nimmt bei t=14 als gesetzlicher Erbe an." 17
  grounds := [testament, statutoryFallback]
  events := [action "A" .disclaim 11 ["T"], action "N" .accept 14 ["S"]] }

private def unqualifiedFallback : Facts := { appointedAndStatutory with
  context := ctx "E1948-fallback-fails" "Ohne das Testament wäre der Ausschlagende ausdrücklich nicht gesetzlicher Erbe." 17
  grounds := [testament, { statutoryFallback with calledWithoutDispositions := .no }] }

private def bothScopeByDoubt : Facts := { appointedAndStatutory with
  context := ctx "E1949-known-fallback" "Testamentarischer und ergänzend gesetzlicher Berufungsgrund sind bei Erklärung bereits bekannt. Die Ausschlagung ist im Zweifel grundübergreifend ausgelegt." 17
  events := [{ (action "A" .disclaim 11 ["T"]) with scope := .defaultKnown }, action "N" .accept 14 ["S"]] }

private def willAndContract : Facts := { direct with
  context := ctx "E1948-will-contract" "Erbe ist testamentarisch und erbvertraglich berufen. Er nimmt aus Testament an und schlägt ausdrücklich nur aus Erbvertrag aus." 17
  grounds := [testament, contract]
  events := [action "N" .accept 11 ["T"], action "A" .disclaim 12 ["V"]] }

private def knownWillAndContract : Facts := { willAndContract with
  context := ctx "E1949-both-known" "Beide gewillkürten Berufungsgründe waren bei Erklärung der im Zweifel weit ausgelegten Ausschlagung bekannt." 17
  events := [{ (action "A" .disclaim 11 ["T", "V"]) with scope := .defaultKnown }] }

private def basisLearnedBeforeReceipt : Facts := { willAndContract with
  context := ctx "E1949-later-knowledge" "Ausschlagung bei t=11 erklärt und bei t=13 empfangen. Erbvertraglicher Berufungsgrund wurde erst bei t=12 bekannt." 17
  grounds := [testament, { contract with
    knewBasis := .at 12
    stayAssessedAt := some 12
    deadline := knownDeadline 12 .sixWeeks 25 }]
  events := [{ (action "A" .disclaim 13 ["T"]) with declaredAt := 11, scope := .defaultKnown },
    action "N" .accept 16 ["V"]] }

private def scopeOpen : Facts := { willAndContract with
  context := ctx "E1949-scope-open" "Die Reichweite der Ausschlagung ist streitig. Die Auslegung nach der Zweifelsregel ist nicht abschließend festgestellt." 17
  events := [{ (action "A" .disclaim 11 ["T"]) with scope := .disputed }] }

def cases : List Facts := [direct, treasury, treasuryAppointed, priorAcceptance, expiry, atExpiry,
  writtenBeforeDeath, conditional, durationOrdinary, willAnnouncement, willNoticeBeforeKnowledge,
  willAnnouncementOpen, actualNoKnowledge, decedentAbroad, heirAbroad, heirStayWrongTime, forceProtection,
  incapacityProtection, unknownProtection, beforeRegularWithOpenProtection, probateRecord, publicCertification,
  wrongCourt, simpleLetter, attachedPower, notarialProof, notarizedProofPending, notarizedProofLate,
  unqualifiedPower, mistakenAcceptance, pendingMistake, misidentifiedTitle, appointedAndStatutory, unqualifiedFallback,
  bothScopeByDoubt, willAndContract, knownWillAndContract, basisLearnedBeforeReceipt, scopeOpen]

end Examples

private def supported (f : Facts) (id : String) : Bool :=
  f.findings.any (fun b => b.id == id && b.guard.established)

private def refuted (f : Facts) (id : String) : Bool :=
  f.findings.any (fun b => b.id == id && b.guard.established false)

private def unresolved (f : Facts) (id : String) : Bool :=
  f.findings.any (fun b => b.id == id && !b.guard.established && !b.guard.established false)

private def Facts.actionSupported (f : Facts) (kind : Action) (event ground : String) : Bool :=
  f.replay.any (fun term => term.event.kind == kind && term.event.id == event && term.ground == ground &&
    term.enabled.established)

private def eventTime (f : Facts) (id : String) : Option Tick :=
  (f.findings.find? (fun b => b.id == id && b.supported)).bind (·.eventAt)

open Examples in
theorem devolutionAndFiscusChecked :
    supported direct "devolution-S" = true ∧ supported treasury "treasury-bar-S" = true ∧
    treasury.actionSupported .disclaim "A" "S" = false ∧
    refuted treasuryAppointed "treasury-bar-T" = true ∧ treasuryAppointed.actionSupported .disclaim "A" "T" = true := by decide

open Examples in
theorem acceptanceAndExpiryChecked :
    priorAcceptance.actionSupported .accept "N" "S" = true ∧
    priorAcceptance.actionSupported .disclaim "A" "S" = false ∧
    supported priorAcceptance "renunciation-barred-after-acceptance-S" = true ∧
    eventTime expiry "deemed-acceptance-S" = some 14 ∧
    atExpiry.actionSupported .disclaim "A" "S" = false ∧
    eventTime atExpiry "deemed-acceptance-S" = some 14 := by decide

open Examples in
theorem commencementAndDurationChecked :
    statutory.start durationOrdinary.context = some 6 ∧
    supported durationOrdinary "six-week-period-S" = true ∧
    testament.start willAnnouncement.context = some 9 ∧
    eventTime willNoticeBeforeKnowledge "knowledge-start-T" = some 12 ∧
    unresolved willAnnouncementOpen "deemed-acceptance-T" = true ∧
    actualNoKnowledge.actionSupported .disclaim "A" "S" = true ∧
    supported decedentAbroad "six-month-period-S" = true ∧
    supported heirAbroad "six-month-period-S" = true ∧
    unresolved heirStayWrongTime "six-month-period-S" = true := by decide

open Examples in
theorem timeProtectionChecked :
    forceProtection.actionSupported .disclaim "A" "S" = true ∧
    eventTime forceProtection "fristen-protection-interface-S" = some 18 ∧
    eventTime incapacityProtection "deemed-acceptance-S" = some 21 ∧
    unresolved unknownProtection "deemed-acceptance-S" = true ∧
    beforeRegularWithOpenProtection.actionSupported .disclaim "A" "S" = true := by decide

open Examples in
theorem declarationAndPowerChecked :
    probateRecord.actionSupported .disclaim "A" "S" = true ∧
    supported probateRecord "beurkg-court-record-A-S" = true ∧
    publicCertification.actionSupported .disclaim "A" "S" = true ∧
    wrongCourt.actionSupported .disclaim "A" "S" = false ∧
    simpleLetter.actionSupported .disclaim "A" "S" = false ∧
    attachedPower.actionSupported .disclaim "A" "S" = true ∧
    eventTime notarialProof "notarial-certificate-A-S" = some 11 ∧
    notarialProof.actionSupported .disclaim "A" "S" = true ∧
    unresolved notarizedProofPending "notarial-certificate-A-S" = true ∧
    notarizedProofLate.actionSupported .disclaim "A" "S" = false ∧
    unqualifiedPower.actionSupported .disclaim "A" "S" = false := by decide

open Examples in
theorem afterDeathAndUnqualifiedChecked :
    refuted writtenBeforeDeath "after-fall-N" = true ∧ writtenBeforeDeath.actionSupported .accept "N" "S" = false ∧
    supported conditional "condition-or-time-invalid-N-S" = true ∧
    supported conditional "condition-or-time-invalid-A-S" = true ∧
    conditional.actionSupported .accept "N" "S" = false ∧ conditional.actionSupported .disclaim "A" "S" = false := by decide

open Examples in
theorem separatedGroundsChecked :
    supported appointedAndStatutory "split-appointed-and-statutory" = true ∧
    appointedAndStatutory.actionSupported .disclaim "A" "T" = true ∧
    appointedAndStatutory.actionSupported .accept "N" "S" = true ∧
    unqualifiedFallback.actionSupported .accept "N" "S" = false ∧
    supported willAndContract "split-will-and-contract" = true ∧
    willAndContract.actionSupported .accept "N" "T" = true ∧
    willAndContract.actionSupported .disclaim "A" "V" = true := by decide

open Examples in
theorem mistakeAndKnownScopeChecked :
    supported mistakenAcceptance "acceptance-basis-error-N-S" = true ∧
    mistakenAcceptance.actionSupported .accept "N" "S" = false ∧
    mistakenAcceptance.actionSupported .disclaim "A" "S" = true ∧
    unresolved pendingMistake "acceptance-basis-error-N-S" = true ∧
    supported misidentifiedTitle "mistaken-acceptance-N" = true ∧
    misidentifiedTitle.actionSupported .disclaim "A" "S" = true ∧
    knownWillAndContract.actionSupported .disclaim "A" "T" = true ∧
    knownWillAndContract.actionSupported .disclaim "A" "V" = true ∧
    basisLearnedBeforeReceipt.actionSupported .disclaim "A" "T" = true ∧
    basisLearnedBeforeReceipt.actionSupported .disclaim "A" "V" = false ∧
    basisLearnedBeforeReceipt.actionSupported .accept "N" "V" = true ∧
    bothScopeByDoubt.actionSupported .disclaim "A" "S" = true ∧
    bothScopeByDoubt.actionSupported .accept "N" "S" = false := by decide

def package : Package := ⟨"inheritance-acceptance", "Anfall, Annahme und Ausschlagung der Erbschaft",
  Examples.cases.map Facts.toPackageCase⟩

end GermanLegalLean.BGB.InheritanceAcceptance
