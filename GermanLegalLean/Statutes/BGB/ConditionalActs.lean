import GermanLegalLean.Statutes.BGB.Package
import GermanLegalLean.Statutes.BGB.Capacity

namespace GermanLegalLean.BGB.ConditionalActs

def startsSource := "bgb.158.1.1.suspensive"
def endsSource := "bgb.158.2.1.resolutive"
def relationSource := "bgb.159.1.restoration-duty"
def harmSuspensiveSource := "bgb.160.1.1.suspensive-harm"
def harmResolutiveSource := "bgb.160.2.1.resolutive-harm"
def dispositionSource := "bgb.161.1.1.interim-disposition"
def enforcementSource := "bgb.161.1.2.equivalent-dispositions"
def resolutiveDispositionSource := "bgb.161.2.1.resolutive-disposition"
def acquisitionSource := "bgb.161.3.1.protected-acquisition"
def preventedSource := "bgb.162.1.1.prevented-condition"
def procuredSource := "bgb.162.2.1.procured-condition"
def termSource := "bgb.163.1.term"

inductive Direction where
  | suspensive | resolutive
  deriving BEq, Repr

inductive Trigger where
  | condition
  | term (time : Tick)
  deriving BEq, Repr

inductive InterferenceKind where
  | prevention | procurement
  deriving BEq, Repr

structure Interference where
  kind : InterferenceKind
  time : Tick
  relevantPartyPosition : Evidence := .unknown
  contraryToGoodFaith : Evidence := .unknown
  broughtAboutResult : Evidence := .unknown
  /-- Festgestellter hypothetischer Eintrittszeitpunkt im Fall der Verhinderung. -/
  attributedAt : Option Tick := none
  deriving Repr

structure Harm where
  claimant : String
  time : Tick
  claimantIsProtected : Evidence := .unknown
  byOtherParty : Evidence := .unknown
  defeatedOrImpairedRight : Evidence := .unknown
  atFault : Evidence := .unknown
  deriving Repr

inductive DispositionMode where
  | ordinary | enforcement | arrest | insolvencyAdministrator
  deriving BEq, Repr

structure InterimDisposition where
  id : String
  object : String
  affectedScope : String
  time : Tick
  mode : DispositionMode
  relevantDisposingRight : Evidence := .unknown
  defeatsOrImpairs : Evidence := .unknown
  protectedAsAcquisitionFromUnauthorized : Evidence := .unknown
  deriving Repr

structure Facts where
  act : String := "Rechtsgeschäft R"
  effect : String := "bezeichnete Rechtswirkung"
  madeAt : Tick := 2
  asOf : Tick := 8
  otherwiseMade : Evidence := .unknown
  direction : Direction := .suspensive
  trigger : Trigger := .condition
  agreedAtMaking : Evidence := .unknown
  actualOccurrenceByAssessment : Evidence := .unknown
  actualAt : Option Tick := none
  interference : Option Interference := none
  interferenceClosed : Evidence := .unknown
  retroactiveArrangement : Evidence := .unknown
  retroactiveReference : Option Tick := none
  harm : Option Harm := none
  initialObject : Option String := none
  conditionalDisposition : Evidence := .unknown
  interimDisposition : Option InterimDisposition := none
  deriving Repr

def Facts.base (facts : Facts) : Guard := .all [
  .fact "Das bezeichnete Rechtsgeschäft wurde im Übrigen vorgenommen" facts.otherwiseMade,
  .fact "Bedingung oder Termin galt für die bezeichnete Wirkung schon bei Vornahme"
    facts.agreedAtMaking,
  .check "Vornahme liegt bis zum Bezugspunkt" (facts.madeAt ≤ facts.asOf)]

def Facts.observedOccurrence (facts : Facts) : Guard := .all [
  .fact "Die ausgewählte Bedingung ist tatsächlich bis zum Bezugspunkt eingetreten"
    facts.actualOccurrenceByAssessment [startsSource, endsSource],
  facts.actualAt.elim .top fun time => .check "Bedingungseintritt ab Vornahme und bis zum Bezugspunkt"
    (facts.madeAt ≤ time ∧ time ≤ facts.asOf)]

def Facts.interferenceResultTime (facts : Facts) (intervention : Interference) : Option Tick :=
  match intervention.kind with
  | .prevention => intervention.attributedAt
  | .procurement => facts.actualAt

def Facts.impossibleCausality (facts : Facts) : Bool :=
  facts.interference.any fun action => action.broughtAboutResult == .yes &&
    (facts.interferenceResultTime action).any (· < action.time)

def Facts.interferenceGuard (facts : Facts) (kind : InterferenceKind) : Guard :=
  let cite := if kind == .prevention then preventedSource else procuredSource
  let act := match facts.interference with
    | none => Guard.fact "Einwirkung auf gerade diese Bedingung" (absentEvidence facts.interferenceClosed) [cite]
    | some intervention => .all [
        .check "Einwirkung in der gesetzlich bezeichneten Richtung" (intervention.kind == kind),
        .check "Einwirkung auf den Eintritt liegt ab Vornahme und bis zum Bezugspunkt"
          (facts.madeAt ≤ intervention.time ∧ intervention.time ≤ facts.asOf),
        .check "Die zeitliche Reihenfolge widerspricht der behaupteten Verursachung nicht"
          ((facts.interferenceResultTime intervention).all (intervention.time ≤ ·)),
        .fact (if kind == .prevention then "Eintritt zum Nachteil der verhindernden Partei"
          else "Eintritt zugunsten der herbeiführenden Partei") intervention.relevantPartyPosition [cite],
        .fact "Einwirkung auf den Eintritt verstößt gegen Treu und Glauben" intervention.contraryToGoodFaith [cite],
        .fact "Einwirkung war für die bezeichnete Verhinderung oder Herbeiführung ursächlich"
          intervention.broughtAboutResult [cite]]
  .all [facts.base, .check "Rechtswirkung hängt von einer Bedingung ab" (facts.trigger == .condition), act]

def Facts.deemedEntry (facts : Facts) : Guard := .all [
  facts.interferenceGuard .prevention,
  .deny facts.observedOccurrence,
  (facts.interference.bind (·.attributedAt)).elim .top fun time =>
    .check "Festgestellter fiktiver Eintritt liegt ab Vornahme und bis zum Bezugspunkt"
      (facts.madeAt ≤ time ∧ time ≤ facts.asOf)]

def Facts.deemedNonEntry (facts : Facts) : Guard := .all [
  facts.interferenceGuard .procurement, facts.observedOccurrence]

def Facts.conflictingOccurrence (facts : Facts) : Bool :=
  facts.observedOccurrence.established && (facts.interferenceGuard .prevention).established

structure Ground where
  key : String
  sources : List String
  time : Option Tick
  guard : Guard
  deriving Repr

inductive Effect where
  | takesEffect
  | endsAndRestoresPriorState
  | mutualGrant (reference : Option Tick)
  | damagesBasis
  | interimDispositionIneffective (scope : String)
  | interimAcquisitionProtected
  | deemedEntry
  | deemedNonEntry
  deriving BEq, Repr

def Effect.text : Effect → String
  | .takesEffect => "Die aufgeschobene Rechtswirkung tritt ein."
  | .endsAndRestoresPriorState => "Die Rechtswirkung endet und der frühere Rechtszustand tritt wieder ein."
  | .mutualGrant reference =>
    let detail := reference.elim "zum vereinbarten früheren Zeitpunkt"
      (fun time => s!"zum vereinbarten früheren Zeitpunkt t={time}")
    s!"Die Beteiligten müssen einander gewähren, was sie bei Eintritt der Folgen {detail} hätten."
  | .damagesBasis =>
    "Haftungsgrund nach § 160 wegen schuldhafter Beeinträchtigung während der Schwebezeit."
  | .interimDispositionIneffective scope => s!"Zwischenverfügung unwirksam im beeinträchtigenden Umfang {scope}."
  | .interimAcquisitionProtected => "Der Erwerbsschutz sperrt diese Unwirksamkeitsfolge im bezeichneten Umfang."
  | .deemedEntry => "Die Bedingung gilt als eingetreten."
  | .deemedNonEntry => "Der Eintritt gilt als nicht erfolgt."

/-- Betroffene Wirkung und Zeitpunkt bleiben an den einzelnen Pfad gebunden. -/
def Facts.entryGrounds (facts : Facts) : List Ground :=
  match facts.trigger with
  | .condition =>
    [⟨"actual", [procuredSource], facts.actualAt,
       .all [facts.base, facts.observedOccurrence, .deny facts.deemedNonEntry,
         .check "Die Fallbelege zum Eintritt dieses Ereignisses sind vereinbar"
           (!facts.conflictingOccurrence && !facts.impossibleCausality)]⟩,
     ⟨"deemed", [preventedSource], facts.interference.bind (·.attributedAt), facts.deemedEntry⟩]
  | .term time => [⟨"term", [termSource], some time, .all [facts.base,
      .check "Bestimmter Termin liegt ab Vornahme und bis zum Bezugspunkt"
        (facts.madeAt ≤ time ∧ time ≤ facts.asOf)]⟩]

def entryRule (facts : Facts) (ground : Ground) : Branch Effect :=
  let (ref, effect) : String × Effect := match facts.direction with
    | .suspensive => (startsSource, .takesEffect)
    | .resolutive => (endsSource, .endsAndRestoresPriorState)
  ⟨"entry-" ++ ground.key, ref :: ground.sources, facts.effect, effect, ground.guard, ground.time⟩

def retroactiveDuty (facts : Facts) (ground : Ground) : Branch Effect :=
  ⟨"restoration-duty-" ++ ground.key, relationSource :: ground.sources, facts.act,
    .mutualGrant facts.retroactiveReference,
    .all [ground.guard, .check "Rückbeziehung betrifft einen Bedingungseintritt" (facts.trigger == .condition),
      .fact "Das Geschäft sieht eine Rückbeziehung der Bedingungsfolgen vor"
        facts.retroactiveArrangement [relationSource],
      match facts.retroactiveReference, ground.time with
      | some earlier, some entry => .check "Bezugszeitpunkt liegt vor Eintritt" (earlier < entry)
      | _, _ => .top], ground.time⟩

private def beforeEntry (facts : Facts) (time : Tick) (ground : Ground) : Guard := .all [
  .check "Vorgang liegt nach Vornahme und bis zum Bezugspunkt" (facts.madeAt < time ∧ time ≤ facts.asOf),
  match ground.time with
  | some ending => .check "Vorgang liegt vor dem Ende der Schwebezeit" (time < ending)
  | none => .fact "Zeitlicher Vorrang des Vorgangs vor dem maßgeblichen Eintritt" .unknown ground.sources]

def harmRule (facts : Facts) (ground : Ground) (harm : Harm) : Branch Effect :=
  let ref := if facts.direction == .suspensive then harmSuspensiveSource else harmResolutiveSource
  ⟨"interim-harm-" ++ ground.key, ref :: ground.sources, harm.claimant,
    .damagesBasis,
    .all [ground.guard, beforeEntry facts harm.time ground,
      .fact (if facts.direction == .suspensive then "Anspruchsteller ist aufschiebend bedingt berechtigt"
        else "Der frühere Rechtszustand tritt zugunsten des Anspruchstellers wieder ein")
        harm.claimantIsProtected [ref],
      .fact "Verhalten des anderen Teils" harm.byOtherParty [ref],
      .fact "Vereitelung oder Beeinträchtigung des bedingten Rechts" harm.defeatedOrImpairedRight [ref],
      .fact "Verschulden des anderen Teils" harm.atFault [ref]], ground.time⟩

def dispositionRules (facts : Facts) (ground : Ground) (later : InterimDisposition) : List (Branch Effect) :=
  let refs := (if facts.direction == .suspensive then [dispositionSource]
      else [resolutiveDispositionSource]) ++
    (if later.mode == .ordinary then [] else [enforcementSource]) ++ ground.sources
  let base := Guard.all [ground.guard, beforeEntry facts later.time ground,
    .check "Zwischenverfügung und beeinträchtigter Umfang sind bezeichnet"
      (!later.id.isEmpty && !later.affectedScope.isEmpty),
    .fact "Erstverfügung über den bezeichneten Gegenstand unter der gewählten Bedingung oder Befristung"
      facts.conditionalDisposition refs,
    facts.initialObject.elim (.fact "Gegenstand der Erstverfügung bekannt" .unknown refs)
      (fun object => .check "Gleicher Gegenstand wie bei der Erstverfügung" (object == later.object)),
    .fact "Weitere Verfügung betrifft das nach § 161 maßgebliche Verfügungsrecht"
      later.relevantDisposingRight refs,
    .fact s!"Weitere Verfügung vereitelt oder beeinträchtigt die bedingte Wirkung im Umfang {later.affectedScope}"
      later.defeatsOrImpairs refs]
  let protection := Guard.fact "Einschlägige Erwerbsschutzvorschriften schützen diesen Erwerber im bezeichneten Umfang"
    later.protectedAsAcquisitionFromUnauthorized [acquisitionSource]
  [⟨"interim-disposition-ineffective-" ++ ground.key, refs ++ [acquisitionSource], later.id,
     .interimDispositionIneffective later.affectedScope,
     .all [base, .deny protection], ground.time⟩,
   ⟨"interim-disposition-acquisition-protected-" ++ ground.key, acquisitionSource :: refs, later.id,
     .interimAcquisitionProtected,
     .all [base, protection], ground.time⟩]

def branches (facts : Facts) : List (Branch Effect) :=
  [⟨"condition-deemed-entered", [preventedSource], facts.effect, .deemedEntry,
     facts.deemedEntry, facts.interference.bind (·.attributedAt)⟩,
   ⟨"condition-deemed-not-entered", [procuredSource], facts.effect, .deemedNonEntry,
     facts.deemedNonEntry, facts.actualAt⟩] ++
  facts.entryGrounds.flatMap fun ground =>
    [entryRule facts ground, retroactiveDuty facts ground] ++
    facts.harm.toList.map (harmRule facts ground) ++
    facts.interimDisposition.toList.flatMap (dispositionRules facts ground)

private def supportedId (facts : Facts) (id : String) : Bool :=
  (branches facts).any (fun branch => branch.id == id && branch.supported)

private def openId (facts : Facts) (id : String) : Bool :=
  (branches facts).any (fun branch => branch.id == id &&
    !branch.supported && !branch.guard.established false)

private def base : Facts := {
  otherwiseMade := .yes
  agreedAtMaking := .yes
  actualOccurrenceByAssessment := .yes
  actualAt := some 6
  retroactiveArrangement := .no
  interferenceClosed := .yes }

private def damaged : Harm := ⟨"Berechtigte Person P", 4, .yes, .yes, .yes, .yes⟩

private def later (mode : DispositionMode) (protection : Evidence := .no) : InterimDisposition :=
  ⟨"Zwischenverfügung V", "Sache S", "bezeichneter Teil der Wirkung", 4, mode, .yes, .yes, protection⟩

private def withDisposition (facts : Facts) (disposition : InterimDisposition) : Facts := {
  facts with
  initialObject := some "Sache S"
  conditionalDisposition := .yes
  interimDisposition := some disposition }

private def prevention : Facts := {
  base with
  actualOccurrenceByAssessment := .no
  actualAt := none
  interference := some ⟨.prevention, 3, .yes, .yes, .yes, some 6⟩ }

private def procurement : Facts := {
  base with interference := some ⟨.procurement, 3, .yes, .yes, .yes, none⟩ }

private def lateProcurement : Facts := {
  procurement with interference := some ⟨.procurement, 7, .yes, .yes, .yes, none⟩ }

private def startTerm : Facts := { base with trigger := .term 6 }

theorem entryTimeCases :
    (supportedBranches (branches base)).any
      (fun branch => branch.outcome == .takesEffect && branch.eventAt == some 6) = true ∧
    (supportedBranches (branches { base with direction := .resolutive })).any
      (fun branch => branch.outcome == .endsAndRestoresPriorState && branch.eventAt == some 6) = true ∧
    supportedId { base with asOf := 5 } "entry-actual" = false ∧
    openId { base with actualOccurrenceByAssessment := .unknown } "entry-actual" = true := by decide

theorem retroactiveDutyCases :
    supportedId { base with retroactiveArrangement := .yes, retroactiveReference := some 3 }
      "restoration-duty-actual" = true ∧
    supportedId base "restoration-duty-actual" = false ∧
    supportedId { startTerm with retroactiveArrangement := .yes } "restoration-duty-term" = false := by decide

theorem harmCases :
    supportedId { base with harm := some damaged } "interim-harm-actual" = true ∧
    supportedId { base with direction := .resolutive, harm := some damaged } "interim-harm-actual" = true ∧
    supportedId { base with harm := some { damaged with atFault := .no } } "interim-harm-actual" = false ∧
    openId { base with actualAt := none, harm := some damaged } "interim-harm-actual" = true := by decide

theorem dispositionCases :
    [DispositionMode.ordinary, .enforcement, .arrest, .insolvencyAdministrator].all
      (fun mode => supportedId (withDisposition base (later mode)) "interim-disposition-ineffective-actual") = true ∧
    supportedId (withDisposition { base with direction := .resolutive } (later .ordinary))
      "interim-disposition-ineffective-actual" = true ∧
    supportedId (withDisposition base (later .ordinary .yes))
      "interim-disposition-acquisition-protected-actual" = true ∧
    supportedId (withDisposition base (later .ordinary .yes))
      "interim-disposition-ineffective-actual" = false ∧
    openId (withDisposition base (later .ordinary .unknown)) "interim-disposition-ineffective-actual" = true := by decide

theorem interferenceCases :
    supportedId prevention "condition-deemed-entered" = true ∧
    supportedId prevention "entry-deemed" = true ∧
    supportedId procurement "condition-deemed-not-entered" = true ∧
    supportedId procurement "entry-actual" = false ∧
    supportedId { startTerm with interference := procurement.interference }
      "condition-deemed-not-entered" = false := by decide

theorem lateInterferenceCannotTriggerFiction :
    supportedId lateProcurement "condition-deemed-not-entered" = false ∧
    supportedId lateProcurement "entry-actual" = false ∧
    supportedId { prevention with interference := some ⟨.prevention, 7, .yes, .yes, .yes, some 6⟩ }
      "condition-deemed-entered" = false := by decide

theorem termCases :
    supportedId startTerm "entry-term" = true ∧
    supportedId { startTerm with direction := .resolutive } "entry-term" = true ∧
    supportedId (withDisposition { startTerm with harm := some damaged } (later .ordinary))
      "interim-disposition-ineffective-term" = true ∧
    supportedId { startTerm with harm := some damaged } "interim-harm-term" = true := by decide

private def demo (id description : String) (facts : Facts) : PackageCase :=
  let issues := (if facts.conflictingOccurrence then
    ["Eintritt und Verhinderung desselben Ereignisses sind beide belegt. Die Fallakte braucht eine Klärung."] else []) ++
    (if facts.impossibleCausality then ["Die als ursächlich bezeichnete Einwirkung liegt nach ihrem behaupteten Ergebnis."] else [])
  { id, description, findings := (branches facts).map (Branch.map Effect.text), asOf := some facts.asOf, issues }

def package : Package := {
  id := "conditional-acts"
  title := "Bedingung und Zeitbestimmung (§§ 158–163 BGB)"
  cases := [
    demo "D-aufschiebend" "Die vereinbarte aufschiebende Bedingung tritt bei t=6 ein." base,
    demo "D-aufloesend" "Die vereinbarte auflösende Bedingung tritt bei t=6 ein."
      { base with direction := .resolutive },
    demo "D-eintritt-offen" "Ob die aufschiebende Bedingung eingetreten ist, bleibt offen."
      { base with actualOccurrenceByAssessment := .unknown },
    demo "D-rueckbezug" "Die Beteiligten vereinbaren Ausgleich wie bei Eintritt der bedingten Wirkung bei t=3. Die Bedingung tritt bei t=6 ein."
      { base with retroactiveArrangement := .yes, retroactiveReference := some 3 },
    demo "D-schaden-aufschiebend" "Der andere Teil beeinträchtigt bei t=4 schuldhaft das aufschiebend bedingte Recht. Die Bedingung tritt später ein."
      { base with harm := some damaged },
    demo "D-schaden-aufloesend" "Der andere Teil beeinträchtigt bei t=4 schuldhaft das Recht der durch Wiederherstellung des früheren Rechtszustands begünstigten Person."
      { base with direction := .resolutive, harm := some damaged },
    demo "D-kein-verschulden" "Die Beeinträchtigung während der Schwebe ist belegt. Ein Verschulden des anderen Teils fehlt."
      { base with harm := some { damaged with atFault := .no } },
    demo "D-verfuegung" "Eine spätere Verfügung über denselben Gegenstand beeinträchtigt die aufgeschobene Rechtswirkung."
      (withDisposition base (later .ordinary)),
    demo "D-vollstreckung" "Die Zwischenverfügung erfolgt im Wege der Zwangsvollstreckung."
      (withDisposition base (later .enforcement)),
    demo "D-arrest" "Die Zwischenverfügung erfolgt im Wege der Arrestvollziehung."
      (withDisposition base (later .arrest)),
    demo "D-insolvenz" "Der Insolvenzverwalter nimmt die beeinträchtigende Zwischenverfügung vor."
      (withDisposition base (later .insolvencyAdministrator)),
    demo "D-verfuegung-aufloesend" "Es verfügt derjenige, dessen Recht mit Eintritt der auflösenden Bedingung endet."
      (withDisposition { base with direction := .resolutive } (later .ordinary)),
    demo "D-erwerb-geschuetzt" "Die einschlägigen Erwerbsschutzvorschriften schützen den benannten Erwerber im betroffenen Umfang."
      (withDisposition base (later .ordinary .yes)),
    demo "D-erwerb-offen" "Der Schutz des Erwerbers im betroffenen Umfang ist noch ungeklärt."
      (withDisposition base (later .ordinary .unknown)),
    demo "D-verhindert" "Die benachteiligte Partei verhindert treuwidrig den Eintritt. Der hypothetische Eintritt bei t=6 ist festgestellt."
      prevention,
    demo "D-herbeigefuehrt" "Die begünstigte Partei führt den tatsächlichen Eintritt treuwidrig herbei." procurement,
    demo "D-einwirkung-zu-spaet" "Die Akte setzt die behauptete Ursache bei t=7 an. Das angeblich verursachte Ereignis liegt schon bei t=6." lateProcurement,
    demo "D-anfangstermin" "Das Geschäft bestimmt seinen Anfangstermin bei t=6. Ein geschütztes Recht wird während der Zwischenzeit schuldhaft beeinträchtigt."
      (withDisposition { startTerm with harm := some damaged } (later .ordinary)),
    demo "D-endtermin" "Bei Vornahme ist ein Endtermin bei t=6 für die ausgewählte Rechtswirkung festgelegt."
      { startTerm with direction := .resolutive }] }

end GermanLegalLean.BGB.ConditionalActs
