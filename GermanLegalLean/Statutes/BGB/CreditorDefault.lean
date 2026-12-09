import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.CreditorDefault

open PerformanceBreach (Occurrence Record)

abbrev entrySource := "bgb.293.1.nonacceptance-of-offered-performance"
abbrev actualOfferSource := "bgb.294.1.actual-proper-offer"
abbrev refusedOfferSource := "bgb.295.1.1.prior-refusal-allows-verbal-offer"
abbrev cooperationOfferSource := "bgb.295.1.2.required-cooperation-allows-verbal-offer"
abbrev invitationSource := "bgb.295.2.invitation-equivalent-to-offer"
abbrev fixedCalendarSource := "bgb.296.1.calendar-fixed-cooperation"
abbrev followingEventSource := "bgb.296.2.calendar-interval-after-event"
abbrev inabilitySource := "bgb.297.1.debtor-must-be-able-to-perform"
abbrev reciprocalSource := "bgb.298.1.missing-demanded-counterperformance"
abbrev temporarySource := "bgb.299.1.temporary-impediment"
abbrev noticeSource := "bgb.299.1.adequate-advance-notice-exception"

private def premise (label : String) (value : Evidence) (source : String) : Guard := .fact label value [source]
private def after (first later : Tick) (label : String) : Guard := .check label (first < later)
private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, guard, eventAt⟩

structure Performance where
  obligation : String
  item : String
  subject : String
  debtor : String
  creditor : String
  deriving Repr, BEq

def Performance.scope (f : Performance) : Guard :=
  .check "Schuldverhältnis, Leistung, Gegenstand und verschiedene Beteiligte sind bestimmt"
    (!f.obligation.isEmpty && !f.item.isEmpty && !f.subject.isEmpty && !f.debtor.isEmpty &&
      !f.creditor.isEmpty && f.debtor != f.creditor)

structure PerformanceEvent where
  key : Performance
  event : Occurrence
  legallyQualified : Evidence := .unknown
  deriving Repr

def PerformanceEvent.bound (e : PerformanceEvent) (key : Performance) (asOf : Tick) (label source : String) : Guard :=
  .all [.check "Der Vorgang betrifft genau dieses Schuldverhältnis, dieselbe Leistung und dieselben Beteiligten"
      (e.key == key && !e.event.name.isEmpty),
    e.event.observed asOf label [source], premise label e.legallyQualified source]

inductive Acceptance where
  | notAccepted | accepted | readyToAccept | unknown | disputed
  deriving Repr, BEq

def Acceptance.nonAcceptance : Acceptance → Evidence
  | .notAccepted => .yes | .accepted | .readyToAccept => .no | .unknown => .unknown | .disputed => .disputed

def Acceptance.ready : Acceptance → Evidence
  | .readyToAccept => .yes | .accepted | .notAccepted => .no | .unknown => .unknown | .disputed => .disputed

inductive TenderTime where
  | unspecified | permittedEarlyTender | fixedTimeReached | otherwise | unknown | disputed
  deriving Repr

def TenderTime.isProtected : TenderTime → Evidence
  | .unspecified | .permittedEarlyTender => .yes
  | .fixedTimeReached | .otherwise => .no
  | .unknown => .unknown | .disputed => .disputed

inductive CooperationTiming where
  | fixedByCalendar (atTime : Tick)
  | fixedAfterEvent (event : PerformanceEvent) (atTime : Tick) (periodAdequateAndCalendarDefined : Evidence)
  | notFixed | unknown | disputed
  deriving Repr

structure CooperationRecord where
  action : String := ""
  actionNeededForThisPerformance : Evidence := .unknown
  timing : CooperationTiming := .unknown
  performed : Record PerformanceEvent := {}
  invoked : Record PerformanceEvent := {}
  deriving Repr

def CooperationRecord.needed (f : CooperationRecord) (source : String) : Guard :=
  .all [premise "Eine konkrete erforderliche Gläubigerhandlung ist bezeichnet"
      (if f.action.isEmpty then .unknown else .yes) source,
    premise "Gerade diese Handlung des Gläubigers ist zur Bewirkung der Leistung erforderlich"
      f.actionNeededForThisPerformance source]

structure AbilityRecord where
  key : Performance
  time : Tick
  ability : Evidence := .unknown
  deriving Repr

structure Counterperformance where
  counterItem : String
  onlyAgainstThisCounterperformance : Evidence := .unknown
  demandedAtOffer : Evidence := .unknown
  counterOffered : Evidence := .unknown
  deriving Repr

structure Facts where
  key : Performance
  asOf : Tick
  time : Tick
  obligationExamined : Evidence := .unknown
  actualOffer : Record PerformanceEvent := {}
  verbalOffer : Record PerformanceEvent := {}
  priorRefusal : Record PerformanceEvent := {}
  cooperation : CooperationRecord := {}
  ability : Option AbilityRecord := none
  acceptance : Acceptance := .unknown
  counterperformance : Option Counterperformance := none
  tenderTime : TenderTime := .unknown
  temporaryPrevention : Evidence := .unknown
  announced : Record PerformanceEvent := {}
  ended : Record PerformanceEvent := {}
  deriving Repr

def Facts.scope (f : Facts) : Guard := .all [f.key.scope,
  .check "Der geprüfte Eintrittszeitpunkt liegt spätestens bei der Bewertung" (f.time ≤ f.asOf),
  premise "Das Leistungs- und Annahmeverhältnis ist für den bezeichneten Zeitraum rechtlich zugeordnet"
    f.obligationExamined entrySource]

def Facts.eventAt (f : Facts) (events : Record PerformanceEvent) (label source : String) : Guard :=
  events.guard label [source] fun e => .all [e.bound f.key f.time label source,
    .check "Vorgang und geprüfter Zeitpunkt stimmen überein" (e.event.atTime == f.time)]

def Facts.earlierRefusal (f : Facts) : Guard :=
  f.priorRefusal.guard "Vorherige Erklärung des Gläubigers, die Leistung nicht anzunehmen" [refusedOfferSource] fun e =>
    .all [e.bound f.key f.time "Entsprechende Erklärung ist dem Schuldner rechtlich wirksam mitgeteilt" refusedOfferSource,
      after e.event.atTime f.time "Ablehnung ging dem Angebot voraus"]

def Facts.actual (f : Facts) : Guard :=
  f.eventAt f.actualOffer "Leistung wird tatsächlich so angeboten, wie sie rechtlich zu bewirken ist" actualOfferSource

def Facts.verbal (f : Facts) : Guard :=
  f.eventAt f.verbalOffer "Leistung wird am maßgeblichen Zeitpunkt wörtlich und gehörig angeboten" cooperationOfferSource

def Facts.invitation (f : Facts) : Guard := .all [f.cooperation.needed invitationSource,
  f.eventAt f.cooperation.invoked s!"Gläubiger ist wirksam aufgefordert, die erforderliche Handlung vorzunehmen ({f.cooperation.action})"
    invitationSource]

def Facts.offered (f : Facts) : Guard := .any [f.actual,
  .all [f.verbal, .any [f.earlierRefusal, f.cooperation.needed cooperationOfferSource]], f.invitation]

def CooperationTiming.qualifies (mode : CooperationTiming) (f : Facts) (afterEvent : Bool) : Guard :=
  match mode with
  | .fixedByCalendar appointed =>
    .check "Für die Gläubigerhandlung ist der geprüfte Zeitpunkt kalendermäßig bestimmt" (!afterEvent && appointed == f.time)
  | .fixedAfterEvent event appointed qualified =>
    .all [.check "Die kalendermäßig bestimmte Zeit liegt beim geprüften Zeitpunkt" (afterEvent && appointed == f.time),
      after event.event.atTime appointed "Das gesetzlich vorausgesetzte Ereignis geht dem Handlungszeitpunkt voraus",
      event.bound f.key f.time "Das fristauslösende Ereignis ist für diese Gläubigerhandlung rechtlich belegt" followingEventSource,
      premise "Die angemessene Handlungszeit ist von diesem Ereignis an kalendermäßig bestimmbar" qualified followingEventSource]
  | .notFixed => .bottom
  | .unknown => premise "Gesetzlich erforderliche kalendermäßige Zeitbestimmung ist ungeklärt" .unknown fixedCalendarSource
  | .disputed => premise "Zeitbestimmung der Handlung ist streitig" .disputed fixedCalendarSource

def Facts.cooperationMissed (f : Facts) (afterEvent : Bool) : Guard :=
  let source := if afterEvent then followingEventSource else fixedCalendarSource
  let performed := f.cooperation.performed.guard "Rechtzeitige Vornahme der erforderlichen Gläubigerhandlung" [source] fun e =>
    e.bound f.key f.time s!"Rechtzeitige Erfüllung der bezeichneten Mitwirkung ({f.cooperation.action})" source
  .all [f.cooperation.needed source, f.cooperation.timing.qualifies f afterEvent, .deny performed]

def Facts.able (f : Facts) : Guard := match f.ability with
  | some ability =>
    if ability.key == f.key && ability.time == f.time then
      premise "Schuldner ist zu genau diesem Angebots- oder Mitwirkungszeitpunkt zur Leistung fähig" ability.ability inabilitySource
    else premise "Leistungsfähigkeit für gerade diese Leistung und den maßgeblichen Zeitpunkt ist ungeklärt" .unknown inabilitySource
  | none => premise "Leistungsfähigkeit für gerade diese Leistung und den maßgeblichen Zeitpunkt ist ungeklärt" .unknown inabilitySource

def Facts.advanceNotice (f : Facts) : Guard :=
  f.announced.guard "Ankündigung der gehörigen Leistung angemessene Zeit zuvor" [noticeSource] fun e => .all [
    e.bound f.key f.time "Leistung wurde dem Gläubiger angemessene Zeit zuvor angekündigt" noticeSource,
    after e.event.atTime f.time "Ankündigung liegt wirklich vor dem Angebot"]

def Facts.temporaryObstacle (f : Facts) : Guard := .all [
  premise "Leistungszeit ist unbestimmt oder vorzeitige Leistung ist erlaubt" f.tenderTime.isProtected temporarySource,
  premise "Gläubiger ist bei diesem Angebot vorübergehend an der Annahme verhindert" f.temporaryPrevention temporarySource]

def Facts.reciprocalNonOffer (f : Facts) : Guard := match f.counterperformance with
  | some counter => .all [premise "Gläubiger ist zur Annahme der angebotenen Leistung bereit" f.acceptance.ready reciprocalSource,
      .check "Die verlangte Gegenleistung ist gesondert bezeichnet" (!counter.counterItem.isEmpty && counter.counterItem != f.key.item),
      premise "Schuldner ist zur eigenen Leistung nur gegen diese Gegenleistung verpflichtet"
        counter.onlyAgainstThisCounterperformance reciprocalSource,
      premise "Schuldner verlangt die geschuldete Gegenleistung zu genau diesem Angebot" counter.demandedAtOffer reciprocalSource,
      .deny (premise "Gläubiger hat diese Gegenleistung angeboten" counter.counterOffered reciprocalSource)]
  | none => .all [premise "Gläubiger ist zur Annahme der angebotenen Leistung bereit" f.acceptance.ready reciprocalSource,
      premise "Geschuldete Gegenleistung und wirksames Verlangen sind gesondert festgestellt" .unknown reciprocalSource]

def Facts.competingEvidence (f : Facts) : Guard :=
  let omitted := Guard.any [f.cooperationMissed false, f.cooperationMissed true]
  let fulfilled := f.acceptance == .accepted
  if omitted.established && fulfilled then
    premise "Gleichzeitige bejahte Annahme und unterbliebene erforderliche Mitwirkung passen nicht in dieselbe Akte" .disputed entrySource
  else .top

def Facts.entryPrerequisites (f : Facts) : Guard := .all [f.scope, f.able, f.competingEvidence]

def Facts.qualifyingNonacceptance (f : Facts) : Guard :=
  let impeded := Guard.all [f.temporaryObstacle, .deny f.advanceNotice]
  .all [f.offered,
    premise "Angebotene Leistung wird tatsächlich nicht angenommen" f.acceptance.nonAcceptance entrySource,
    .deny impeded]

def Facts.nonacceptanceDefault (f : Facts) : Guard :=
  .all [f.entryPrerequisites, f.qualifyingNonacceptance]

def Facts.entryGuard (f : Facts) : Guard :=
  let withoutOffer := Guard.any [f.cooperationMissed false, f.cooperationMissed true]
  let reciprocal := Guard.all [f.offered, f.reciprocalNonOffer]
  .all [f.entryPrerequisites, .any [f.qualifyingNonacceptance, withoutOffer, reciprocal]]

def Facts.entryRule (f : Facts) : Branch String :=
  branch "creditor-default-enters" [entrySource, inabilitySource] f.key.item
    "Der Gläubiger gerät zu diesem Zeitpunkt bezüglich der bezeichneten Leistung in Annahmeverzug."
    f.entryGuard (some f.time)

structure Entry where
  key : Performance
  event : Occurrence
  deriving Repr

def Facts.entry (f : Facts) : Option Entry :=
  if f.entryRule.supported then some ⟨f.key, ⟨"Eintritt Annahmeverzug für " ++ f.key.item, f.time, .yes⟩⟩ else none

def Facts.activeGuard (f : Facts) (atTime : Tick) : Guard :=
  let ended := f.ended.guard "Beendigung gerade dieses Annahmeverzugs" [entrySource] fun event => .all [
    event.bound f.key atTime "Rechtlich erhebliche Beendigung dieses Verzugs" entrySource,
    .check "Beendigung gehört zur gerade geprüften Verzugsperiode" (f.time ≤ event.event.atTime)]
  .all [f.entryGuard, .check "Bewertungszeit gehört zum geprüften Verlauf" (f.time ≤ atTime && atTime ≤ f.asOf), .deny ended]

def Facts.atTime (f : Facts) (time : Tick) : Branch String :=
  branch "creditor-default-active" [entrySource] f.key.item
    "Der konkret festgestellte Annahmeverzug besteht am bezeichneten Zeitpunkt fort."
    (f.activeGuard time) (some time)

def Facts.rules (f : Facts) : List (Branch String) :=
  let observe (id source text : String) (condition : Guard) :=
    branch id [source] f.key.item text (.all [f.scope, condition]) (some f.time)
  [observe "actual-proper-tender" actualOfferSource "Der Schuldner hat die konkrete Leistung tatsächlich gehörig angeboten." f.actual,
   observe "verbal-tender-after-prior-refusal" refusedOfferSource
    "Das wörtliche Angebot genügt nach der zuvor erklärten Nichtannahme." (.all [f.verbal, f.earlierRefusal]),
   observe "verbal-tender-for-required-cooperation" cooperationOfferSource
    "Das wörtliche Angebot genügt wegen der zur Leistung erforderlichen Gläubigerhandlung."
    (.all [f.verbal, f.cooperation.needed cooperationOfferSource]),
   observe "cooperation-invitation-equivalent-to-tender" invitationSource
    "Die wirksame Aufforderung zur erforderlichen Gläubigerhandlung steht dem Angebot gleich." f.invitation,
   observe "no-tender-needed-for-missed-fixed-calendar-cooperation" fixedCalendarSource
    "Die erforderliche kalendermäßig bestimmte Mitwirkung blieb aus. Das Leistungsangebot ist entbehrlich."
    (f.cooperationMissed false),
   observe "no-tender-needed-for-missed-calendar-interval" followingEventSource
    "Die nach dem Ereignis kalendermäßig bestimmte Mitwirkungszeit wurde versäumt. Das Leistungsangebot ist entbehrlich."
    (f.cooperationMissed true),
   observe "debtor-inability-precludes-default" inabilitySource
    "Der Schuldner kann zum maßgeblichen Zeitpunkt nicht leisten. Annahmeverzug tritt insoweit nicht ein."
    (.all [.any [f.offered, f.cooperationMissed false, f.cooperationMissed true], .deny f.able]),
   observe "counterperformance-default" reciprocalSource
    "Bereitschaft zur Annahme und Ausbleiben der verlangten Gegenleistung tragen den Annahmeverzug." (.all [f.offered, f.able, f.reciprocalNonOffer]),
   observe "temporary-prevention-precludes-default" temporarySource
    "Die vorübergehende Annahmeverhinderung ist wegen der besonderen Leistungszeit und fehlenden Ankündigung entschuldigt."
    (.all [f.offered, f.temporaryObstacle, .deny f.advanceNotice]),
   observe "prior-announcement-removes-temporary-protection" noticeSource
    "Rechtzeitige Ankündigung führt zur Anwendung der allgemeinen Annahmeverzugsregeln trotz vorübergehender Verhinderung."
    (.all [f.offered, f.temporaryObstacle, f.advanceNotice]),
   f.entryRule, f.atTime f.asOf]

theorem projectedEntryHasSupportedRule (facts : Facts) (result : Entry)
    (obtained : facts.entry = some result) : facts.entryRule.supported = true := by
  unfold Facts.entry at obtained
  split at obtained
  next support => exact support
  next _ => contradiction

theorem projectedEntryKeepsIdentityAndTime (facts : Facts) (result : Entry)
    (obtained : facts.entry = some result) :
    result.key = facts.key ∧ result.event.atTime = facts.time ∧ result.event.established = .yes := by
  unfold Facts.entry at obtained
  split at obtained
  next _ =>
    injection obtained with identifies
    cases identifies
    exact ⟨rfl, rfl, rfl⟩
  next _ => contradiction

namespace Examples

private def work : Performance := ⟨"Schuldverhältnis H", "Leistung L", "Sache S", "Schuldner D", "Gläubiger G"⟩
private def event (name : String) (time : Tick) (proof : Evidence := .yes) : PerformanceEvent :=
  ⟨work, ⟨name, time, .yes⟩, proof⟩
private def only (event : α) : Record α := ⟨some event, .yes⟩
private def noneRecorded : Record α := ⟨none, .yes⟩

private def actual : Facts := {
  key := work, time := 30, asOf := 60, obligationExamined := .yes,
  actualOffer := only (event "Tatsächliches gehöriges Angebot" 30),
  verbalOffer := noneRecorded, priorRefusal := noneRecorded,
  cooperation := { actionNeededForThisPerformance := .no, timing := .notFixed, invoked := noneRecorded },
  ability := some ⟨work, 30, .yes⟩, acceptance := .notAccepted, tenderTime := .fixedTimeReached,
  temporaryPrevention := .no, announced := noneRecorded, ended := noneRecorded }

private def oral : Facts := { actual with
  actualOffer := noneRecorded
  verbalOffer := only (event "Gehöriges wörtliches Angebot" 30)
  priorRefusal := only (event "Erklärung der Nichtannahme erreicht Schuldner" 25) }
private def needCooperation : CooperationRecord := {
  action := "Abholung der Sache", actionNeededForThisPerformance := .yes,
  timing := .notFixed, performed := noneRecorded, invoked := noneRecorded }
private def oralForCooperation : Facts := { oral with
  priorRefusal := noneRecorded
  cooperation := needCooperation }
private def invitation : Facts := { oralForCooperation with
  verbalOffer := noneRecorded
  cooperation := { needCooperation with invoked := only (event "Aufforderung an G abzuholen" 30) } }
private def fixed : Facts := { invitation with
  cooperation := { needCooperation with timing := .fixedByCalendar 30 }
  acceptance := .unknown }
private def fixedAfterEvent : Facts := { fixed with
  cooperation := { needCooperation with timing := .fixedAfterEvent (event "Vorausgehendes Ereignis" 18) 30 .yes } }
private def counter : Counterperformance := ⟨"Gegenleistung K", .yes, .yes, .no⟩
private def exchange : Facts := { actual with acceptance := .readyToAccept, counterperformance := some counter }
private def temporarilyPrevented : Facts := { actual with tenderTime := .unspecified, temporaryPrevention := .yes }
private def announced : Facts := { temporarilyPrevented with announced := only (event "Angemessene Ankündigung" 20) }
private def ended : Facts := { actual with ended := only (event "Rechtlich erhebliche Beendigung" 45) }

private def unknown (branch : Branch String) : Bool := !branch.supported && !branch.guard.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem actualOfferAndReceiptAreIndependent :
    actual.entryRule.supported = true ∧
    ({ actual with acceptance := .accepted : Facts }).entryRule.guard.established false = true ∧
    ({ actual with actualOffer := only (event "Angebot unzutreffender Leistung" 30 .no) : Facts }).entryRule.guard.established false = true ∧
    unknown ({ actual with acceptance := .unknown : Facts }).entryRule = true := by decide

theorem verbalTenderAndInvitationRequireDistinctLegalGrounds :
    oral.entryRule.supported = true ∧
    ({ oral with priorRefusal := noneRecorded : Facts }).entryRule.guard.established false = true ∧
    ({ oral with priorRefusal := only (event "Erklärung erst nach dem Angebot" 31) : Facts }).entryRule.guard.established false = true ∧
    oralForCooperation.entryRule.supported = true ∧
    invitation.entryRule.supported = true ∧
    ({ invitation with cooperation := { invitation.cooperation with actionNeededForThisPerformance := .no } : Facts }).entryRule.guard.established false = true := by decide

theorem qualifiedCalendarOmissionDispensesWithTender :
    fixed.entryRule.supported = true ∧
    fixedAfterEvent.entryRule.supported = true ∧
    ({ fixed with cooperation := { fixed.cooperation with performed := only (event "Rechtzeitige Handlung" 29) } : Facts }).entryRule.guard.established false = true ∧
    ({ fixed with cooperation := { fixed.cooperation with performed := only (event "Verspätete Handlung" 31) } : Facts }).entryRule.supported = true ∧
    unknown ({ fixed with cooperation := { fixed.cooperation with performed := {} } : Facts }).entryRule = true ∧
    unknown ({ fixed with acceptance := .accepted : Facts }).entryRule = true := by decide

theorem inabilityAndProofAtAnotherTimeRemainDistinct :
    ({ actual with ability := some ⟨work, 30, .no⟩ : Facts }).entryRule.guard.established false = true ∧
    unknown ({ actual with ability := some ⟨work, 29, .yes⟩ : Facts }).entryRule = true ∧
    ({ fixed with ability := some ⟨work, 30, .no⟩ : Facts }).entryRule.guard.established false = true ∧
    unknown ({ fixed with ability := some ⟨{ work with item := "Andere Leistung" }, 30, .yes⟩ : Facts }).entryRule = true := by decide

theorem countertenderAndTemporaryPreventionUseDifferentConditions :
    exchange.entryRule.supported = true ∧
    ({ exchange with counterperformance := some { counter with counterOffered := .yes } : Facts }).entryRule.guard.established false = true ∧
    ({ exchange with counterperformance := some { counter with demandedAtOffer := .no } : Facts }).entryRule.guard.established false = true ∧
    temporarilyPrevented.entryRule.guard.established false = true ∧
    announced.entryRule.supported = true ∧
    unknown ({ temporarilyPrevented with announced := {} : Facts }).entryRule = true ∧
    ({ temporarilyPrevented with tenderTime := .fixedTimeReached : Facts }).entryRule.supported = true := by decide

theorem anEndToTheEpisodeDoesNotChangeTheEntryTime :
    (ended.entry.map (·.event.atTime)) = some 30 ∧
    (ended.atTime 44).supported = true ∧
    (ended.atTime 45).guard.established false = true ∧
    unknown (({ actual with ended := {} : Facts }).atTime 44) = true := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨id, description, f.rules, some f.asOf, [], []⟩

def cases : List PackageCase := [
  demo "cd-actual" "Ein gehöriges tatsächliches Angebot zur Zeit t30 trifft auf belegte Nichtannahme." actual,
  demo "cd-actual-accepted" "Der Gläubiger nimmt die angebotene Leistung an." { actual with acceptance := .accepted },
  demo "cd-actual-wrong" "Das tatsächliche Angebot entspricht ausdrücklich nicht der geschuldeten Leistung."
    { actual with actualOffer := only (event "Ungehöriges tatsächliches Angebot" 30 .no) },
  demo "cd-verbal-after-refusal" "Die Erklärung der Nichtannahme erreicht den Schuldner vor dem wörtlichen Angebot." oral,
  demo "cd-verbal-refusal-later" "Die Erklärung der Nichtannahme erreicht den Schuldner erst später."
    { oral with priorRefusal := only (event "Spätere Erklärung der Nichtannahme" 32) },
  demo "cd-verbal-needed-action" "Zur Leistung muss der Gläubiger die Sache abholen. Der Schuldner bietet sie wörtlich an." oralForCooperation,
  demo "cd-invitation" "Eine wirksame Aufforderung bezieht sich auf die zur Leistung erforderliche Abholung." invitation,
  demo "cd-fixed-omission" "Die kalendermäßig angesetzte Abholung bleibt bei nachgewiesener Leistungsfähigkeit aus." fixed,
  demo "cd-fixed-timely" "Die kalendermäßig angesetzte Abholung wird rechtzeitig vorgenommen."
    { fixed with cooperation := { fixed.cooperation with performed := only (event "Rechtzeitige Abholung" 29) } },
  demo "cd-fixed-late" "Der Gläubiger nimmt die angesetzte Handlung verspätet vor."
    { fixed with cooperation := { fixed.cooperation with performed := only (event "Verspätete Abholung" 31) } },
  demo "cd-fixed-open" "Die Akte lässt die rechtzeitige Mitwirkung offen."
    { fixed with cooperation := { fixed.cooperation with performed := {} } },
  demo "cd-fixed-after-event" "Das vorausgehende Ereignis und die angemessene kalendermäßig festgelegte Zeit sind belegt." fixedAfterEvent,
  demo "cd-fixed-inability" "Im Zeitpunkt der versäumten erforderlichen Handlung war der Schuldner zur Leistung außerstande."
    { fixed with ability := some ⟨work, 30, .no⟩ },
  demo "cd-inability-at-tender" "Der Schuldner ist im Zeitpunkt seines Angebots zur Bewirkung der Leistung außerstande."
    { actual with ability := some ⟨work, 30, .no⟩ },
  demo "cd-ability-other-time" "Der Leistungsfähigkeitsbeleg bezieht sich auf einen früheren Zeitpunkt."
    { actual with ability := some ⟨work, 29, .yes⟩ },
  demo "cd-reciprocal-without-tender" "Der Gläubiger ist zur Annahme bereit. Er bietet die verlangte geschuldete Gegenleistung nicht an." exchange,
  demo "cd-reciprocal-tendered" "Der Gläubiger bietet die verlangte geschuldete Gegenleistung an."
    { exchange with counterperformance := some { counter with counterOffered := .yes } },
  demo "cd-temporary-exclusion" "Die Leistungszeit ist unbestimmt. Die kurzfristige Annahmeverhinderung traf auf ein unangekündigtes Angebot." temporarilyPrevented,
  demo "cd-announced" "Die bei unbestimmter Leistungszeit angebotene Leistung war angemessene Zeit zuvor angekündigt." announced,
  demo "cd-announcement-open" "Offen bleibt, ob die Leistung angemessene Zeit zuvor angekündigt worden ist."
    { temporarilyPrevented with announced := {} },
  demo "cd-fixed-time-temporary" "Die bestimmte Leistungszeit ist erreicht, der Gläubiger ist vorübergehend verhindert."
    { temporarilyPrevented with tenderTime := .fixedTimeReached },
  demo "cd-contradictory-acceptance" "Behauptete Annahme und zugleich belegte unterbliebene erforderliche Mitwirkung zur gleichen Leistungszeit."
    { fixed with acceptance := .accepted },
  demo "cd-ended" "Der Verzugsbeginn und die spätere Beendigung bei t45 sind eigenständig belegt." ended]

end Examples

def package : Package := ⟨"creditor-default", "Annahmeverzug (§§ 293–299 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.CreditorDefault
