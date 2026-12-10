import GermanLegalLean.Statutes.BGB.InheritanceContractChallenge
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.LimitationSuspension
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.InheritanceContractChallengePeriod

open InheritanceContractChallenge (Attempt Ground strictlyAfter challengeApproval)
open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open PerformanceBreach (Occurrence)
open InheritanceContractFormation (CapacityAt)

abbrev yearSource := "bgb.2283.1.1.testator-challenge-within-one-calendar-year"
abbrev threatSource := "bgb.2283.2.1.coercion-ceasing-starts-period-for-threat"
abbrev knowledgeSource := "bgb.2283.2.1.knowledge-of-ground-starts-period-in-other-cases"
abbrev protectionSource := "bgb.2283.2.2.corresponding-operation-of-sections-206-and-210"
abbrev recoverySource := "bgb.2283.3.1.testator-can-challenge-after-capacity-returns-as-if-unrepresented"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id subject outcome source : String) (g : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id,[source],subject,outcome,g,if g.established then t else none⟩

inductive TriggerMode where
  | coercionCeased | relevantKnowledge
  | unknown | disputed
  deriving BEq, Repr

def triggerMode : Ground → TriggerMode
  | .threat _ => .coercionCeased
  | .error _ | .motive _ | .omission _ => .relevantKnowledge
  | .unknown => .unknown
  | .disputed => .disputed

structure Trigger where
  attempt : String
  groundId : String
  eventId : String
  mode : TriggerMode
  observation : Observation
  pertainsToThisGroundAndLegallyRelevantPerson : Evidence := .unknown
  deriving Repr

def Trigger.beforeAssessment (t : Trigger) (a : Attempt) (asOf : Moment) (wanted : TriggerMode) : Guard :=
  let source := if wanted == .coercionCeased then threatSource else knowledgeSource
  .all [a.matter.bound source,
    .check "Kenntnis oder Ende der Zwangslage ist demselben Erbvertrag, dem bezeichneten Anfechtungsgrund und dem geprüften Stichtag zugeordnet"
      (t.attempt == a.id && t.groundId == a.matter.groundId && !t.eventId.isEmpty &&
        t.eventId != a.issued.name && t.eventId != a.receipt.name && asOf.tick? == some a.matter.asOf),
    match t.mode with
    | .unknown => gap source "Ob die Frist durch Ende der Zwangslage oder Kenntnis des Grundes ausgelöst wird"
    | .disputed => fact source "Art des maßgeblichen Fristauslösers ist streitig" .disputed
    | _ => .check "Die Fristakte verzeichnet den gesetzlich einschlägigen Auslöser" (t.mode == wanted),
    t.observation.seen asOf (if wanted == .coercionCeased then "Beendigung der konkreten Zwangslage" else
      "Erste rechtlich maßgebliche Kenntnis gerade dieses Anfechtungsgrundes") [source],
    fact source "Fristauslöser und die rechtlich maßgebliche Person oder Zwangslage sind für diesen Grund bewertet"
      t.pertainsToThisGroundAndLegallyRelevantPerson,
    match t.observation.when?.bind (·.tick?) with
    | some tick => .check "Das als Fristauslöser bewertete Ereignis liegt beim oder nach dem Abschluss des Erbvertrags"
        (a.matter.agreement.document.concluded.atTime ≤ tick)
    | none => gap source "Auslöser und Errichtung sind derselben unterstützten Zeitachse zugeordnet"]

structure ForceEpisode where
  id : String
  begins : LimitationSuspension.DayFact
  untilExclusive : LimitationSuspension.DayFact
  lastSixMonthsStart : LimitationSuspension.DayFact
  preventsThisChallengeByHigherForce : Evidence := .unknown
  occupiesLegallyRelevantLastSixMonths : Evidence := .unknown
  deriving Repr

def ForceEpisode.ongoingSuspension (f : ForceEpisode) (a : Attempt) (asOf earliestHalfYear : Date) : LimitationSuspension.Episode :=
  let scope : LimitationSuspension.Scope := ⟨a.id,a.id,.yes,a.matter.agreement.document.appliesInThisEdition⟩
  let limited (d : LimitationSuspension.DayFact) (endDay : Date) : LimitationSuspension.DayFact := match d with
    | .known date => if (compare date endDay).isLE then .known date else .unknown
    | other => other
  let result := LimitationSuspension.forceMajeure scope (limited f.begins asOf)
      (limited f.untilExclusive (asOf.addDays 1)) f.lastSixMonthsStart f.preventsThisChallengeByHigherForce
      f.occupiesLegallyRelevantLastSixMonths
  {result with start := {
    result.start with
    id := "2283-higher-force-" ++ f.id
    guard := .all [result.start.guard,.check "Das genau zugeordnete Ereignis höherer Gewalt ist bezeichnet" !f.id.isEmpty,
      match f.lastSixMonthsStart with
      | .known beginning => if (compare beginning earliestHalfYear).isLT && f.occupiesLegallyRelevantLastSixMonths == .yes then
          fact protectionSource "Der positiv angegebene Beginn des letzten Halbjahrs liegt vor der frühestmöglichen Grenze aus dem ungekürzten Kalenderjahr" .disputed
        else .top
      | _ => .top]}}

structure Protection where
  appearedInTime : Evidence := .unknown
  state : LimitationEffects.CapacityState
  withoutLegalRepresentative : Evidence := .unknown
  proceduralCapacity : Evidence := .unknown
  becameFullyCapable : LimitationEffects.DayFact
  legalRepresentationCured : LimitationEffects.DayFact
  deriving Repr

def Protection.minimum (f : Protection) (a : Attempt) (asOf : Date) : Branch LimitationEffects.Effect :=
  let cause : LimitationEffects.MinimumCause := .capacity f.state f.withoutLegalRepresentative f.proceduralCapacity
    f.becameFullyCapable f.legalRepresentationCured
  let m := LimitationEffects.minimumRule ⟨a.id,asOf,cause,.sixMonths .yes,.yes,.yes⟩
  {m with guard := .all [m.guard,fact protectionSource
    "Die rechtliche Schutzlage nach § 210 bestand für den Erblasser vor dem konkret maßgeblichen Fristablauf" f.appearedInTime]}

inductive RepresentationHistory where
  | noProtection (completeReview : Evidence)
  | statutoryProtection (protectivePeriod : Protection)
  | unknown | disputed
  deriving Repr

structure Recovery where
  formerCaretaker : String
  formerCapacity : CapacityAt
  regained : Occurrence
  moment : Moment
  restoredCapacity : CapacityAt
  formerlyAuthorizedForThisExactChallenge : Evidence := .unknown
  earlierGuardianChallengeWasTimely : Evidence := .unknown
  reconstructsTriggerAndPeriodAsIfThereWereNoRepresentative : Evidence := .unknown
  deriving Repr

def Recovery.authorizesPersonalEvaluation (r : Recovery) (a : Attempt) : Guard :=
  let source := recoverySource
  let m := a.matter
  .all [a.personalDeclaration,
    .check "Die bisherige Vertretung, der Erblasser und die Wiedererlangung sind als getrennte Vorgänge bezeichnet"
      (!r.formerCaretaker.isEmpty && r.formerCaretaker != m.testator && !r.regained.name.isEmpty &&
       r.regained.name != a.issued.name && r.regained.name != a.receipt.name && r.moment.tick? == some r.regained.atTime),
    r.formerCapacity.bound m.testator r.formerCapacity.atConclusion recoverySource,
    r.formerCapacity.findings.incapable r.formerCapacity.atConclusion,
    .check "Die belegte frühere Geschäftsunfähigkeit fällt in die Zeit des bereits geschlossenen Erbvertrags"
      (m.agreement.document.concluded.atTime ≤ r.formerCapacity.atConclusion),
    fact source "Der frühere Betreuer war für eine Anfechtung genau dieses Verfügungsteils zuständig"
      r.formerlyAuthorizedForThisExactChallenge,
    r.regained.observed m.asOf "Die unbeschränkte Geschäftsfähigkeit wurde tatsächlich wiedererlangt" [source],
    strictlyAfter r.regained.atTime r.formerCapacity.atConclusion source,
    r.restoredCapacity.full m.testator r.regained.atTime,
    strictlyAfter a.issued.atTime r.regained.atTime source,
    .deny (fact source "Der für diesen Vorgang zuständige Betreuer hat rechtzeitig angefochten"
      r.earlierGuardianChallengeWasTimely),
    fact source "Auslöser und Frist werden für dieselbe Anfechtung in der Lage ohne gesetzlichen Vertreter beurteilt"
      r.reconstructsTriggerAndPeriodAsIfThereWereNoRepresentative]

inductive Route where
  | regular
  | afterRegaining (recovery : Recovery)
  deriving Repr

structure ApprovalLink where
  declaration : String
  proceeding : String
  order : String
  associationEstablished : Evidence := .unknown
  deriving Repr

structure Window where
  attempt : Attempt
  ground : Ground
  trigger : Trigger
  assessment : Moment
  route : Route := .regular
  forceEpisodes : List ForceEpisode := []
  capacityProtection : RepresentationHistory := .unknown
  completeHistoryThroughAssessment : Evidence := .unknown
  legallyNormalizedWholeDays : Evidence := .unknown
  interactionHasBeenReviewed : Evidence := .unknown
  place : Option String := none
  reviewOfApplicablePlace : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  maxCalendarDays : Nat := 900
  maxWorkingDayShift : Nat := 7
  approvalLink : Option ApprovalLink := none
  deriving Repr

def Window.start (w : Window) : Guard :=
  match triggerMode w.ground with
  | .coercionCeased => w.trigger.beforeAssessment w.attempt w.assessment .coercionCeased
  | .relevantKnowledge => w.trigger.beforeAssessment w.attempt w.assessment .relevantKnowledge
  | .unknown => gap yearSource "Der einschlägige gesetzliche Grund und damit der passende Fristauslöser sind ungeklärt"
  | .disputed => fact yearSource "Der gesetzliche Anfechtungsgrund ist streitig" .disputed

def Window.recoveryBound (w : Window) : Guard :=
  match w.route with
  | .regular => .top
  | .afterRegaining r => .all [r.authorizesPersonalEvaluation w.attempt,
      match w.capacityProtection with
      | .statutoryProtection h => .all [
          fact recoverySource "Das für die Wiedererlangung einschlägige Schutzkonto betrachtet die Lage ohne gesetzliche Vertretung"
            h.withoutLegalRepresentative,
          (match h.state with
           | .incapable => .top
           | .full | .limited => fact recoverySource
               "Die hypothetische Schutzakte widerspricht der belegten früheren Geschäftsunfähigkeit" .disputed
           | .unknown => gap recoverySource "Die frühere Geschäftsunfähigkeit ist der hypothetischen Schutzakte zugeordnet"
           | .disputed => fact recoverySource "Die hypothetische Grundlage der früheren Geschäftsunfähigkeit ist streitig" .disputed),
          match h.becameFullyCapable,h.legalRepresentationCured with
          | .known day,.absentThroughAssessment => .check "Die hypothetische Schutzlage endet an demselben Kalendertag der Wiedererlangung"
              (compare day r.moment.day == .eq)
          | _,_ => gap recoverySource "Die hypothetische Schutzlage ist mit der konkreten Wiedererlangung verbunden"]
      | _ => gap recoverySource "Die entsprechende Fristprüfung ohne gesetzlichen Vertreter ist vollständig dokumentiert"]

inductive LastDay where
  | calculated (initial counted minimum adjusted : Date)
  | openResult (reason : String) (support : Evidence := .unknown)
  deriving Repr

private def exceptionReason (issue : LimitationSuspension.ClockIssue) : String :=
  match issue with
  | .baseline => "Die Ausgangsgrenzen bilden kein prüfbares Kalenderintervall."
  | .historyUnknown => "Das Fristkonto ist für die geprüfte Zeit noch nicht vollständig belegt."
  | .historyDisputed => "Zur Vollständigkeit des Fristkontos liegen widersprüchliche Belege vor."
  | .reversed _ => "Belegtes Ende einer Hemmung liegt vor ihrem angegebenen Beginn."
  | .pending _ => "Ein maßgebliches Hindernis, seine zeitliche Einordnung oder sein Ende ist offen."
  | .horizon => "Die konfigurierte Grenze der Kalendertagssuche ist erreicht."
  | .floorUnknown | .floorInteraction => "Die Wechselwirkung einer anderen gesetzlichen Ablaufgrenze ist ungeklärt."

def Window.minimumLastDay (w : Window) (counted : Date) : Except (String × Evidence) Date :=
  match w.capacityProtection with
  | .noProtection .yes => .ok counted
  | .statutoryProtection qualified =>
    let f := qualified.minimum w.attempt w.assessment.day
    if f.guard.established false then .ok counted
    else if !f.supported then .error ("Schutzlage nach § 210 ist nicht abschließend belegt.",
      if f.guard.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
    else match f.outcome with
      | .minimum (some day) => .ok (if (compare counted day).isLE then day else counted)
      | _ => .error ("Das Ende der belegten Schutzlage ist noch offen.",.unknown)
  | .disputed | .noProtection .disputed => .error ("Die gesetzlichen Voraussetzungen der Ablaufhemmung sind streitig.",.disputed)
  | _ => .error ("Die einschlägige Schutzlage nach § 210 ist noch nicht eingeordnet.",.unknown)

def Window.lastDay (w : Window) : LastDay := Id.run do
  if !w.start.established then
    return .openResult "Für diesen Grund ist der maßgebliche Fristauslöser noch nicht belegt."
      (if w.start.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  if !w.recoveryBound.established then
    return .openResult "Die Voraussetzungen der Prüfung nach Wiedererlangung sind noch nicht belegt."
      (if w.recoveryBound.gaps.any (·.evidence == .disputed) then .disputed else .unknown)
  if w.legallyNormalizedWholeDays != .yes then
    return .openResult "Untertägige Vorgänge und Grenzen sind nicht abschließend auf rechtliche Kalendertage eingeordnet."
      (if w.legallyNormalizedWholeDays == .disputed then .disputed else .unknown)
  let some start := w.trigger.observation.when? | return .openResult "Konkretes Datum des Fristauslösers fehlt."
  let .ok annual := Deadlines.periodEnd start.day .event (.years 1) |
    return .openResult "Das Ausgangsende des gesetzlichen Kalenderjahres ist offen."
  let input : LimitationSuspension.ClockInput := ⟨w.attempt.id,start.day.addDays 1,annual.lastDay.addDays 1,
    w.completeHistoryThroughAssessment,w.maxCalendarDays⟩
  let earliestHalfYear := annual.lastDay.subMonthsClip 6
  let episodes := w.forceEpisodes.map (·.ongoingSuspension w.attempt w.assessment.day earliestHalfYear)
  if episodes.any (fun p => p.start.guard.gaps.any (·.evidence == .disputed)) then
    return .openResult "Die Akte enthält widersprüchliche Belege zu einem möglichen Hemmungsabschnitt." .disputed
  let counted := LimitationSuspension.computeClock input episodes
  let .closed firstAfter _ := counted |
    return match counted with
    | .openClock issue _ => .openResult (exceptionReason issue)
        (match issue with | .historyDisputed | .reversed _ => .disputed | _ => .unknown)
    | _ => .openResult "Das Fristkonto ergibt keine sichere Ablaufgrenze."
  let counted := firstAfter.subDays 1
  let minimum := w.minimumLastDay counted
  let .ok floor := minimum |
    return match minimum with | .error (reason,evidence) => .openResult reason evidence
                              | .ok _ => .openResult "Das Ende der Schutzfrist ist offen."
  if compare floor counted == .gt && episodes.any (fun p => !p.start.guard.established false) &&
      w.interactionHasBeenReviewed != .yes then
    return .openResult "Die Wechselwirkung des Sechsmonatsfensters mit der Ablaufuntergrenze ist offen."
      (if w.interactionHasBeenReviewed == .disputed then .disputed else .unknown)
  if w.reviewOfApplicablePlace != .yes then
    return .openResult "Maßgeblicher Ort für die Werktagsregel ist offen."
      (if w.reviewOfApplicablePlace == .disputed then .disputed else .unknown)
  let adjusted := Deadlines.adjustEnd .period ⟨floor,[]⟩ (.declaration w.place) w.holidays w.maxWorkingDayShift
  match adjusted.adjusted.final with
  | .ok final => return .calculated annual.lastDay counted floor final
  | .error e =>
    let support := match e with | .holidayDisputed .. => Evidence.disputed | _ => .unknown
    return .openResult s!"Für das gesetzliche Ende am nächsten Werktag fehlt ein Befund ({reprStr e})." support

def Window.calendarBoundary (w : Window) : Guard × Option Tick :=
  match w.lastDay with
  | .calculated original counted minimum last =>
    let proof := Guard.all [w.start,w.recoveryBound,
      .check s!"Ursprünglicher Jahrestag {Deadlines.dateText original}, nach Hemmung {Deadlines.dateText counted}, nach Schutzgrenze {Deadlines.dateText minimum}, letzter Tag nach § 193 {Deadlines.dateText last}" true]
    (proof,(Moment.mk (last.addDays 1) 0).tick?)
  | .openResult reason e => (.all [w.start,w.recoveryBound,fact yearSource reason e],none)

def Window.beforeEarliestEnd (w : Window) (time : Tick) : Guard :=
  if !(w.start.established && w.recoveryBound.established) then
    .all [w.start,w.recoveryBound,gap yearSource "Erste mögliche Grenze ist aus dem maßgeblichen Kalenderjahr ermittelt"]
  else match w.trigger.observation.when? with
  | some start =>
    let cutoff := (Deadlines.periodEnd start.day .event (.years 1)).toOption.bind
      (fun last => (Moment.mk (last.lastDay.addDays 1) 0).tick?)
    if cutoff.any (time < ·) then
      .all [w.start,w.recoveryBound,
        .check "Der angegebene Zeitpunkt liegt vor dem Ende des ungekürzten Kalenderjahres; §§ 206, 210 und 193 können das Ende weiter hinausschieben" true]
    else gap yearSource "Die Ermittlung des genauen Fristendes ist für diesen Zeitpunkt nötig"
  | none => gap yearSource "Rechtlicher Auslöser ist mit dem frühestmöglichen Jahresende verbunden"

def Window.withinApplicableTime (w : Window) (t : Tick) : Guard :=
  let (basis,limit) := w.calendarBoundary
  match limit with
  | some ends => .all [basis,.check "Geprüfter Zeitpunkt liegt vor der ersten Zeitmarke nach Fristende" (t < ends)]
  | none =>
    let bound := w.beforeEarliestEnd t
    if bound.established then bound
    else .all [basis,gap yearSource "Der Zeitpunkt ist zum konkreten Ablauf der gesetzlichen Jahresfrist geordnet"]

def Window.calendarTimely (w : Window) : Guard :=
  .all [w.attempt.legallyReceived,w.withinApplicableTime w.attempt.receipt.atTime]

def Window.approvalFileLink (w : Window) (h : AdultCareUnilateralApproval.UnilateralHistory) : Guard :=
  let source := protectionSource
  match h.proceeding.data?,h.procedure.court.data?,w.approvalLink with
  | some matter,some decision,some l => .all [
      .check "Das konkrete Verfahren, sein Beschluss und dieselbe Anfechtung sind ausdrücklich verbunden"
        (l.declaration == h.procedure.deal.declaration && l.proceeding == matter.id && l.order == decision.order &&
          matter.reference == h.procedure.deal.reference && decision.reference == h.procedure.deal.reference),
      fact source "Der konkret bezeichnete Beschluss stammt aus genau diesem Genehmigungsverfahren" l.associationEstablished]
  | _,_,_ => gap source "Der konkret bezeichnete Beschluss ist mit dem genau bezeichneten Genehmigungsverfahren verbunden"

def Window.approvalFileConsistent (w : Window) (h : AdultCareUnilateralApproval.UnilateralHistory) : Guard :=
  let source := protectionSource
  let verified := AdultCareDepositBlocking.verifiedAt
  match h.proceeding.data?,h.procedure.court.data? with
  | some matter,some decision =>
    if matter.reference != h.procedure.deal.reference || decision.reference != h.procedure.deal.reference then
      gap source "Verfahren und Beschluss sind genau derselben Anfechtungserklärung zugeordnet"
    else
    let start := matter.started
    let decisionEvents := [decision.issued,decision.declared,decision.becameFinal]
    let decisionIds := (decisionEvents.filter (fun e => (verified e).isSome)).map (·.eventId)
    let contradiction :=
      (verified start).any (fun filed => (verified decision.issued).any (· < filed)) ||
      (matter.underWayAtAssessment == .yes && (verified decision.becameFinal).any (· ≤ w.attempt.matter.asOf)) ||
      ((verified start).isSome && decisionIds.contains start.eventId) ||
      decisionIds.eraseDups.length != decisionIds.length
    if contradiction then
      fact source "Verfahrenseinleitung, Anhängigkeit, Erlass, Erklärung oder Rechtskraft sind mit widersprüchlichen Zeiten oder Kennungen belegt" .disputed
    else .all [
      match verified start,verified decision.issued with
      | some entered,some issued => strictlyAfter issued entered source
      | _,_ => gap source "Einleitung und Erlass im konkreten Genehmigungsverfahren sind zeitlich eingeordnet",
      w.approvalFileLink h]
  | _,_ => gap source "Genehmigungsverfahren und konkreter Beschluss sind für dieselbe Erklärung erfasst"

def Window.courtExpirySuspension (w : Window) : Guard :=
  let a := w.attempt
  let source := protectionSource
  match a.actor,a.recipient with
  | .caretaker person (some original),.probateCourt .. =>
    let h := challengeApproval original
    let (basis,limit) := w.calendarBoundary
    let file := w.approvalFileConsistent h
    .all [a.caretakerFits person h,a.receivedByCourt,a.finalGrantAfterCourtAccess h,
      if file.gaps.any (·.evidence == .disputed) then file else .all [basis,h.suspensionEndsWithGrant,file,
        match h.deadline.data?,limit with
        | some deadline,some t => .check "Die geprüfte Genehmigungsakte verwendet genau das im Fall ermittelte Fristende"
            (deadline.firstTimeAfterOriginalExpiry == some t)
        | _,_ => gap source "Genehmigungsverfahren und genau dieselbe gesetzlich ermittelte Fristgrenze sind verbunden"]]
  | .caretaker _ none,.probateCourt .. => gap source "Genehmigungsakte für die vor Gericht erklärte Betreueranfechtung ist zugeordnet"
  | _,_ => .bottom

def Window.timeWhenEffective (w : Window) : Guard :=
  let a := w.attempt
  match a.actor,a.recipient with
  | .caretaker _ (some record),.probateCourt .. =>
    let h := challengeApproval record
    let file := w.approvalFileConsistent h
    let late := Guard.all [a.finalGrantAfterCourtAccess h,
      match h.procedure.court.data?.bind (·.effectiveAt) with
      | some final => w.withinApplicableTime final
      | none => gap protectionSource "Rechtskraft und kalendarisches Ende sind zeitlich zugeordnet"]
    if (w.approvalFileLink h).established && file.gaps.any (·.evidence == .disputed) then
      .all [a.legallyReceived,file]
    else .any [.all [w.calendarTimely,.any [h.procedure.priorApproval,late]],w.courtExpirySuspension]
  | .caretaker _ none,.probateCourt .. => gap protectionSource "Wirksamwerden und Frist der vor Gericht erklärten Anfechtung sind geprüft"
  | _,_ => w.calendarTimely

def Window.timelyAttempt (w : Window) : Guard :=
  .all [w.attempt.challengeRequirementsApartFromPeriod w.ground,w.timeWhenEffective]

def Window.findings (w : Window) : List (Branch String) :=
  let subject := w.attempt.matter.subject
  let start := w.trigger.observation.when?.bind (·.tick?)
  let (boundary,ends) := w.calendarBoundary
  [emit "2283-cessation-of-coercion-is-the-start-for-the-examined-threat" subject
      "Die festgestellte Zwangslage endete. Dieses Ereignis löst die Jahresfrist für den geprüften Drohungsgrund aus."
      threatSource (.all [.check "Der bezeichnete Grund ist eine Drohung" (triggerMode w.ground == .coercionCeased),w.start]) start,
   emit "2283-knowledge-of-the-specific-ground-is-the-start" subject
      "Die festgestellte Kenntnis löst die gesetzliche Jahresfrist für den bezeichneten anderen Grund aus."
      knowledgeSource (.all [.check "Der bezeichnete Grund verwendet den Kenntnisauslöser" (triggerMode w.ground == .relevantKnowledge),w.start]) start,
   emit "2283-computed-calendar-boundary-after-suspension-and-minimum" subject
      "Das kalendarische Ende ist mit den fallbezogenen Befunden zu höherer Gewalt, Schutzlage und Werktag geprüft. Der Ereigniswert ist die erste Zeitmarke nach dem letzten Tag."
      protectionSource boundary ends,
   emit "2283-receipt-of-the-identified-challenge-is-within-the-calendar-period" subject
      "Die konkret zugeordnete Erklärung ist bis zum letzten Kalendertag des Fristkontos zugegangen."
      yearSource w.calendarTimely (some w.attempt.receipt.atTime),
   emit "2283-court-approval-check-preserves-the-identified-statutory-period" subject
      "Für die konkrete Betreueranfechtung beim Nachlassgericht ist die gesetzliche Ablaufhemmung bis zur Rechtskraft der Genehmigung belegt."
      protectionSource w.courtExpirySuspension,
   emit "2283-statutory-period-and-basic-requirements-are-met" subject
      "Die Jahresfrist, der einschlägige Genehmigungsweg und die in §§ 2281 und 2282 untersuchten Voraussetzungen sind erfüllt."
      yearSource w.timelyAttempt] ++
  (match w.route with
   | .regular => []
   | .afterRegaining r => [emit "2283-restored-testator-may-challenge-as-previously-unrepresented" subject
       "Nach ausgebliebener rechtzeitiger Betreueranfechtung ist die eigene Anfechtung nach Rückkehr der Geschäftsfähigkeit wie ohne gesetzlichen Vertreter geprüft."
       recoverySource (.all [w.recoveryBound,w.timelyAttempt]) (some r.regained.atTime)])

namespace Examples

open InheritanceContractChallenge.Examples (syntheticAttempt errorGround)
open AdultCareAppointment (Area CaseEvent CaseRef)
open AdultCareAssetNotices (ActionOccurrence)
open AdultCareApprovalProcedure (CourtDecision ProcedureDeal)
open AdultCareUnilateralApproval (UnilateralHistory ApprovalProceeding)

private def date (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month day
private def moment (day : Date) : Moment := ⟨day,43200⟩
private def time (day : Date) : Tick := (moment day).tick?.getD 0
private def nov := date 2027 11 10
private def triggerDay := date 2026 1 12
private def made := date 2020 2 7
private def usualAttempt (access : Date) : Attempt := syntheticAttempt (time made) ((time access) - 60) (time access) (time nov)
private def knownFor (a : Attempt) (day : Date) (mode : TriggerMode) : Trigger :=
  ⟨a.id,a.matter.groundId,"Vorgang Z117",mode,.occurred (moment day),.yes⟩
private def holidays : Deadlines.Holidays :=
  ([date 2027 1 12,date 2027 1 15,date 2027 1 18,date 2027 4 20,date 2025 2 28] : List Date).map
    (fun day => ⟨day,"Büren",.no⟩)
private def window (access : Date) : Window :=
  let a := usualAttempt access
  {attempt := a,ground := errorGround,trigger := knownFor a triggerDay .relevantKnowledge,assessment := moment nov,
    completeHistoryThroughAssessment := .yes,legallyNormalizedWholeDays := .yes,capacityProtection := .noProtection .yes,
    place := some "Büren",reviewOfApplicablePlace := .yes,holidays := holidays}
private def withinYear : Window := window (date 2027 1 12)
private def late : Window := window (date 2027 1 14)
private def leap : Window := {withinYear with trigger.observation := .occurred (moment (date 2024 2 29))}
private def triggerMissing : Window := {withinYear with trigger.observation := .unknown}
private def threatWindow : Window :=
  let a := {late.attempt with matter.groundId := "Drohung D77"}
  {late with
    attempt := a
    ground := .threat ⟨"Rechtswidriger Verlust des Arbeitsplatzes",.yes,.yes,.yes⟩
    trigger := knownFor a (date 2026 1 15) .coercionCeased}
private def firstForce : ForceEpisode := ⟨"F1",.known (date 2026 12 1),.known (date 2026 12 4),
  .known (date 2026 7 13),.yes,.yes⟩
private def secondForce : ForceEpisode := ⟨"F2",.known (date 2026 12 3),.known (date 2026 12 7),
  .known (date 2026 7 13),.yes,.yes⟩
private def interrupted : Window := {late with forceEpisodes := [firstForce]}
private def overlap : Window := {window (date 2027 1 18) with forceEpisodes := [firstForce,secondForce]}
private def tooEarlyEpisode : ForceEpisode := {
  firstForce with
  begins := .known (date 2026 3 1)
  untilExclusive := .known (date 2026 3 5)
  lastSixMonthsStart := .known (date 2026 2 14) }
private def falseEarlyHalfYear : Window := {late with forceEpisodes := [tooEarlyEpisode]}
private def restorationDay := date 2026 10 20
private def protection : Protection := ⟨.yes,.incapable,.yes,.no,.known restorationDay,.absentThroughAssessment⟩
private def withMinimum : Window := {window (date 2027 4 1) with capacityProtection := .statutoryProtection protection}
private def regained : Recovery :=
  let a := withMinimum.attempt
  let facts := a.capacityOfTestator
  let former : CapacityAt := {facts with
    atConclusion := time (date 2026 9 14)
    findings := ⟨some 46,.yes,.yes,.no,.no,.no⟩}
  ⟨"Früherer Betreuer Joel Horn",former,
    ⟨"Wiedererlangung R19",time restorationDay,.yes⟩,moment restorationDay,
    {facts with atConclusion := time restorationDay},.yes,.no,.yes⟩
private def restoredTimely : Window := {withMinimum with route := .afterRegaining regained}
private def restoredLate : Window := {restoredTimely with attempt := usualAttempt (date 2027 4 22)}

private def courtAttempt : Attempt :=
  let a := usualAttempt (date 2027 1 10)
  { a with
    recipient := .probateCourt "Nachlassgericht Büren" .yes
    otherLife := .died a.matter.counterparty ⟨"Tod der anderen Vertragspartei",time (date 2026 8 3),.yes⟩
    capacityOfTestator.findings := ⟨some 46,.yes,.yes,.no,.no,.no⟩ }

private def relevantCourtReview : UnilateralHistory :=
  let a := courtAttempt
  let court := "Betreuungsgericht Büren"
  let carer := "Joel Horn"
  let officeId := "Bestellung N8"
  let judicialContext : CaseRef := ⟨"Betreuungsakte XVII N8",a.matter.testator,a.issued.atTime⟩
  let event (id actor receiver subject : String) (t : Tick) : CaseEvent :=
    ⟨judicialContext.docket,a.matter.testator,id,actor,receiver,subject,.known t,.yes⟩
  let begins := time (date 2026 8 1)
  let appointment : AdultCareAppointment.CourtOrder := {
    context := judicialContext,court,holder := carer,reference := officeId,
    issued := event "Erlass der Bestellung N8" court "Akte" officeId begins,
    appointsThisHolderInThisCase := .yes,
    notice := .ordinary (event "Betreuer erhält Bestellung N8" court carer officeId (begins + 3600)) }
  let area := Area.ordinary "Erbvertragsanfechtung"
  let office : AdultCareAppointment.Scope.Facts := {
    order := appointment,assignments := [⟨area,.yes,.no⟩],completeAssignmentList := .yes,
    effectBasis := .ordinary ⟨{judicialContext with asOf := begins},court,officeId,appointment.issued.eventId,
      some (begins + 3600),.yes⟩,stillOperativeInThisCase := .yes }
  let files : AdultCareDutiesAndWishes.Matter := ⟨office,area,a.id,"",.yes⟩
  let record : ActionOccurrence := ⟨event a.issued.name carer a.recipient.name files.question a.issued.atTime,a.id⟩
  let act : ProcedureDeal := ⟨files,⟨a.id,.performed record,.yes⟩,a.issued.name,a.recipient.name,.beforeCourt,a.matter.asOf⟩
  let approvedAt := time (date 2027 1 16)
  let approvedToCarer := time (date 2027 1 17)
  let final := time (date 2027 1 20)
  let decision : CourtDecision := {
    reference := act.reference,order := "Genehmigung Nr. 9",direction := .approves,
    issued := event "Erlass der Genehmigung Nr. 9" court "Akte" "Genehmigung Nr. 9" approvedAt,
    declared := event "Erklärung zur Genehmigung Nr. 9" court carer "Genehmigung Nr. 9" approvedToCarer,
    addressee := ⟨act.reference,carer,some approvedToCarer,.yes⟩,
    becameFinal := event "Rechtskraft der Genehmigung Nr. 9" court "Akte" "Genehmigung Nr. 9" final,
    directionCertified := .yes }
  let procedure := "Eigenes Genehmigungsverfahren A77"
  let requested := event "Einleitung A77" carer court a.issued.name (time (date 2027 1 11))
  let cutoff := (Moment.mk (date 2027 1 13) 0).tick?
  { procedure := ⟨act,.assessed act.reference .inheritance .yes,.documented decision .yes,.unknown⟩,
    proceeding := .documented ⟨act.reference,procedure,requested,carer,.yes,.no⟩ .yes,
    deadline := .documented ⟨act.reference,procedure,.statutory,.yes,cutoff,.yes⟩ .yes }

private def beforeCourt (review : UnilateralHistory) : Window :=
  let a := {courtAttempt with actor := .caretaker "Joel Horn" (some review)}
  { withinYear with
    attempt := a
    trigger := knownFor a triggerDay .relevantKnowledge
    approvalLink := some ⟨a.issued.name,"Eigenes Genehmigungsverfahren A77","Genehmigung Nr. 9",.yes⟩ }

private def reviseProceeding (revise : ApprovalProceeding → ApprovalProceeding) : UnilateralHistory :=
  match relevantCourtReview.proceeding.data? with
  | some h => {relevantCourtReview with proceeding := .documented (revise h) .yes}
  | none => relevantCourtReview

private def earlierFinality : UnilateralHistory :=
  match relevantCourtReview.procedure.court.data? with
  | some order =>
    let dates := {
      order with
      issued.event := .known (time (date 2027 1 9))
      declared.event := .known (time (date 2027 1 10))
      addressee.checkedAt := some (time (date 2027 1 10))
      becameFinal.event := .known (time (date 2027 1 12)) }
    {relevantCourtReview with procedure.court := .documented dates .yes}
  | none => relevantCourtReview

private def completedOn (w : Window) (wanted : Date) : Bool :=
  match w.lastDay with | .calculated _ _ _ last => compare last wanted == .eq | _ => false
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def unresolvedEnd (w : Window) : Bool :=
  match w.lastDay with | .openResult .. => true | _ => false

set_option maxRecDepth 22000
set_option maxHeartbeats 67000000

theorem an_actual_calendar_year_ends_on_the_applicable_date_and_requires_timely_access :
    completedOn withinYear (date 2027 1 12) && withinYear.timelyAttempt.established &&
    late.timelyAttempt.established false && completedOn leap (date 2025 2 28) &&
    unresolvedEnd {withinYear with holidays := []} &&
    unresolvedEnd {withinYear with maxCalendarDays := 10} &&
    ({withinYear with reviewOfApplicablePlace := .unknown}.calendarTimely).established &&
    unresolved ({late with reviewOfApplicablePlace := .unknown}.calendarTimely) := by decide

theorem a_threat_uses_the_end_of_coercion_and_other_grounds_use_the_relevant_knowledge :
    threatWindow.start.established && completedOn threatWindow (date 2027 1 15) &&
    threatWindow.timelyAttempt.established && withinYear.start.established &&
    unresolvedEnd {threatWindow with trigger.mode := .relevantKnowledge} &&
    unresolved triggerMissing.timelyAttempt := by decide

theorem higher_force_days_and_minimum_period_are_evaluated_separately :
    completedOn interrupted (date 2027 1 15) && interrupted.timelyAttempt.established &&
    completedOn overlap (date 2027 1 18) && overlap.timelyAttempt.established &&
    completedOn withMinimum (date 2027 4 20) && withMinimum.timelyAttempt.established &&
    unresolvedEnd {interrupted with completeHistoryThroughAssessment := .unknown} &&
    unresolvedEnd {interrupted with forceEpisodes := [{firstForce with untilExclusive := .unknown}]} &&
    unresolvedEnd falseEarlyHalfYear && disputed falseEarlyHalfYear.calendarTimely := by decide

theorem restoration_rechecks_the_no_representative_period_without_restarting_a_year :
    restoredTimely.recoveryBound.established && restoredTimely.timelyAttempt.established &&
    completedOn restoredLate (date 2027 4 20) && restoredLate.timelyAttempt.established false &&
    unresolved ({restoredTimely with route := .afterRegaining {regained with earlierGuardianChallengeWasTimely := .unknown}}.timelyAttempt) &&
    ({restoredTimely with route := .afterRegaining {regained with earlierGuardianChallengeWasTimely := .yes}}.timelyAttempt).established false := by decide

theorem late_final_approval_needs_the_suspension_in_the_exact_pending_court_proceeding :
    (beforeCourt relevantCourtReview).calendarTimely.established &&
    (beforeCourt relevantCourtReview).courtExpirySuspension.established &&
    (beforeCourt relevantCourtReview).timelyAttempt.established &&
    unresolved (beforeCourt {relevantCourtReview with proceeding := .unknown}).timelyAttempt &&
    (beforeCourt {relevantCourtReview with proceeding := .absentAfterReview}).timelyAttempt.established false &&
    unresolved ({beforeCourt relevantCourtReview with approvalLink := none}.timelyAttempt) &&
    disputed (beforeCourt (reviseProceeding (fun p =>
      {p with started.event := .known (time (date 2027 1 18))}))).timelyAttempt &&
    disputed (beforeCourt (reviseProceeding (fun p => {p with underWayAtAssessment := .yes}))).timelyAttempt &&
    disputed (beforeCourt (reviseProceeding (fun p =>
      {p with started.eventId := "Rechtskraft der Genehmigung Nr. 9"}))).timelyAttempt := by decide

theorem an_affirmatively_linked_contradictory_file_also_blocks_the_early_approval_path :
    (beforeCourt earlierFinality).calendarTimely.established &&
    ((beforeCourt earlierFinality).approvalFileLink earlierFinality).established &&
    disputed (beforeCourt earlierFinality).timelyAttempt &&
    (beforeCourt {earlierFinality with proceeding := .unknown}).timelyAttempt.established := by decide

private def row (id description : String) (w : Window) : PackageCase :=
  ⟨"ICAP-" ++ id,description,w.findings,some w.attempt.matter.asOf,[],
    ["Kalenderdaten verwenden den benannten Ort und dokumentierte Werktage. Geprüft ist die persönliche Anfechtung des bezeichneten Vertragsteils." ]⟩

def cases : List PackageCase := [
  row "KNOWLEDGE-WITHIN-YEAR" "Maßgebliche Kenntnis am 12. Januar 2026 und rechtlicher Zugang am 12. Januar 2027." withinYear,
  row "KNOWLEDGE-YEAR-EXPIRED" "Nach derselben Kenntnis geht die Erklärung erst am 14. Januar 2027 zu." late,
  row "EARLY-ACCESS-WITH-PLACE-OPEN" "Am letzten Tag des ungekürzten Kalenderjahres ist der rechtliche Zugang belegt. Der für eine mögliche Werktagsverschiebung maßgebliche Ort ist offen."
    {withinYear with reviewOfApplicablePlace := .unknown},
  row "LEAP-DAY" "Der rechtliche Fristauslöser ist der 29. Februar. Der entsprechende Kalendertag fehlt im Folgejahr." leap,
  row "NO-KNOWLEDGE-DATE" "Die zeitlich maßgebliche Kenntnis lässt sich derzeit nicht feststellen." triggerMissing,
  row "THREAT-ENDED" "Die Zwangslage endete am 15. Januar 2026. Die Erklärung geht am 14. Januar 2027 zu." threatWindow,
  row "THREAT-KNOWLEDGE-MARKER" "Für die Drohung wurde allein ein Datum für Kenntnis dokumentiert. Das Ende der Zwangslage steht noch aus."
    {threatWindow with trigger.mode := .relevantKnowledge},
  row "FORCE-SUSPENSION" "Ein rechtlich zugeordnetes Ereignis höherer Gewalt hemmt den Lauf für drei Kalendertage im relevanten Halbjahr."
    interrupted,
  row "OVERLAPPING-FORCE" "Die zwei rechtlich zugeordneten Hindernisse überlappen sich. Kalendertage der Überlappung zählen einmal."
    overlap,
  row "IMPOSSIBLY-EARLY-LAST-HALF-YEAR" "Das belegte Halbjahresfenster beginnt rechtsirrig nur einen Monat nach dem maßgeblichen Fristauslöser."
    falseEarlyHalfYear,
  row "PROTECTIVE-MINIMUM" "Die konkret belegte Schutzlage ohne gesetzlichen Vertreter endet am 20. Oktober 2026. Die Sechsmonatsuntergrenze hält das Fristende bis zum 20. April 2027 offen."
    withMinimum,
  row "INCOMPLETE-SUSPENSION-HISTORY" "Dauer und rechtliche Einordnung weiterer Hindernisse im konkreten Fristkonto sind ungeklärt."
    {interrupted with completeHistoryThroughAssessment := .unknown},
  row "COURT-APPROVAL-SUSPENDS-EXPIRY" "Die Anfechtung des Betreuers geht vor Fristablauf beim Nachlassgericht zu. Ein rechtzeitig eröffnetes Genehmigungsverfahren führt erst danach zum rechtskräftigen Beschluss."
    (beforeCourt relevantCourtReview),
  row "COURT-APPROVAL-SUSPENSION-OPEN" "Die Genehmigung wird nach dem kalendarischen Fristende rechtskräftig. Die Akte zur rechtzeitigen Einleitung des Genehmigungsverfahrens ist unvollständig."
    (beforeCourt {relevantCourtReview with proceeding := .unknown}),
  row "COURT-APPROVAL-PROCEEDING-LINK-OPEN" "Schritte eines Genehmigungsverfahrens und ein Beschluss sind belegt. Die Zuordnung dieses Beschlusses zum genau bezeichneten Verfahren ist offen."
    {beforeCourt relevantCourtReview with approvalLink := none},
  row "COURT-APPROVAL-PENDING-AND-FINAL" "Die für die Anfechtung erfasste Genehmigung ist rechtskräftig. Zugleich ist das zugehörige Verfahren als weiterhin anhängig eingetragen."
    (beforeCourt (reviseProceeding (fun p => {p with underWayAtAssessment := .yes}))),
  row "EARLY-APPROVAL-LINKED-TO-LATER-PROCEEDING" "Der Beschluss soll ausdrücklich aus demselben Verfahren stammen. Sein Erlass ist vor der belegten Verfahrenseinleitung datiert."
    (beforeCourt earlierFinality),
  row "EARLY-APPROVAL-WITHOUT-EXPIRY-SUSPENSION-RECORD" "Die Genehmigung wird innerhalb der ungekürzten Jahresfrist rechtskräftig. Eine Akte zur besonderen Ablaufhemmung liegt nicht vor."
    (beforeCourt {earlierFinality with proceeding := .unknown}),
  row "RESTORED-TIMELY" "Nach Wiedererlangung der Geschäftsfähigkeit ficht die zuvor betreute Erblasserin nach der neu geprüften Untergrenze ohne Vertretung rechtzeitig an."
    restoredTimely,
  row "RESTORED-OUTSIDE-MINIMUM" "Die eigene Erklärung nach wiedererlangter Geschäftsfähigkeit geht nach der für die Lage ohne Vertreter berechneten Grenze zu."
    restoredLate,
  row "RESTORED-GUARDIAN-ACTION-OPEN" "Eine rechtzeitige Anfechtung durch den früheren Betreuer ist weder belegt noch ausgeschlossen."
    {restoredTimely with route := .afterRegaining {regained with earlierGuardianChallengeWasTimely := .unknown}}]

end Examples

def package : Package := ⟨"inheritance-contract-challenge-period",
  "Jahresfrist und Wiedererlangung der Geschäftsfähigkeit nach § 2283 BGB",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceContractChallengePeriod
