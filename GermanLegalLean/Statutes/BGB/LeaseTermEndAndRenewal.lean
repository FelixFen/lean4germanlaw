import GermanLegalLean.Statutes.BGB.LeaseEnforcementAndDuration
import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.LeaseTermEndAndRenewal

open AvoidanceGrounds (Moment)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext Handover)
open LeaseEnforcementAndDuration (LeaseParty FixedLeaseReview DurationExtension)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev longDurationSource := "bgb.544.1.extraordinary-termination-after-thirty-years-from-handover"
abbrev lifetimeSource := "bgb.544.2.no-long-duration-termination-if-measured-by-partys-life"
abbrev revivalSource := "bgb.545.1.continued-use-after-expiry-renews-indefinitely"
abbrev objectionSource := "bgb.545.1.timely-opposition-declared-to-other-party-prevents-renewal"
abbrev tenantStartSource := "bgb.545.2.1.tenant-time-begins-with-continued-use"
abbrev landlordStartSource := "bgb.545.2.2.landlord-time-begins-on-learning-of-continued-use"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def finding (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id,sources,subject,outcome,guard,if guard.established then eventAt else none⟩

def otherParty : LeaseParty → LeaseParty
  | .landlord => .tenant
  | .tenant => .landlord

/-- Dated events use the same epoch as the calendar bridge in `Moment.tick?`. -/
structure CivilOccurrence where
  event : Occurrence
  civil : Moment
  deriving Repr

def CivilOccurrence.verifiedThrough (r : CivilOccurrence) (byTime : Tick) (src label : String) : Guard := .all [
  .check "Tatsächliches Ereignis und belegtes Kalenderdatum bezeichnen dieselbe Zeitmarke"
    (!r.event.name.isEmpty && r.civil.tick? == some r.event.atTime),
  r.event.observed byTime s!"{label} am {r.civil.display}" [src]]

def startOfDayTick (d : Deadlines.Date) : Option Tick := (⟨d,0⟩ : Moment).tick?

def computedCutoff (d : Deadlines.Date) (span : Deadlines.Span) (purpose : Deadlines.Purpose)
    (holidays : Deadlines.Holidays := []) : Option Tick :=
  (Deadlines.evaluate .statute (.period d .event span purpose) holidays).firstAfter?.bind startOfDayTick

structure LeaseEndRef where
  lease : LeaseRef
  formationAt : Tick
  id : String
  deriving Repr, BEq

def LeaseEndRef.applies (ref : LeaseEndRef) (f : LeaseContext) (review : Tick) (src : String) : Guard := .all [
  f.contract review src,
  .check "Der einzelne Beendigungsvorgang ist genau diesem Vertragsschluss und seinen Vertragsparteien zugeordnet"
    (ref.lease == f.key && ref.formationAt == f.formation.atTime && !ref.id.isEmpty)]

structure LeaseEnding where
  ref : LeaseEndRef
  exclusiveEnd : CivilOccurrence
  identifiedLegalReason : String
  establishesEndApartFromPossibleRenewal : Evidence := .unknown
  definitiveAfterConsideringContinuation : Evidence := .unknown
  deriving Repr

def LeaseEnding.base (r : LeaseEnding) (f : LeaseContext) (asOf : Tick) (src : String) : Guard := .all [
  r.ref.applies f asOf src,
  .check "Das bisherige Ende der Mietzeit hat einen eigenen Rechtsgrund und liegt nach Vertragsschluss"
    (f.formation.atTime < r.exclusiveEnd.event.atTime && !r.identifiedLegalReason.isEmpty),
  r.exclusiveEnd.verifiedThrough asOf src "Das bisherige Ende der Mietzeit ist erreicht",
  fact src "Die Mietzeit ist ohne Berücksichtigung einer möglichen Fortsetzung gerade zu diesem Zeitpunkt rechtlich beendet"
    r.establishesEndApartFromPossibleRenewal]

def LeaseEnding.final (r : LeaseEnding) (f : LeaseContext) (asOf : Tick) (src : String) : Guard := .all [
  r.base f asOf src,
  fact src "Nach gesonderter Prüfung einer Fortsetzung und weiterer Verlängerungsgründe ist das Mietverhältnis endgültig beendet"
    r.definitiveAfterConsideringContinuation]

inductive LongDuration where
  | longerThanThirtyYears (legallyAssessed : Evidence)
  | partiesLifetime (lifetimeParty : LeaseParty) (legallyAssessed : Evidence)
  | otherDuration (legallyAssessed : Evidence)
  | unknown | disputed
  deriving Repr

structure LongTermReview where
  lease : LeaseContext
  duration : LongDuration
  recordedHandover : Handover
  datedHandover : CivilOccurrence
  atTime : Tick
  stillTerminableAtThisTime : Evidence := .unknown
  deriving Repr

def LongTermReview.excludedForLife (r : LongTermReview) : Guard := .all [
  r.lease.contract r.atTime lifetimeSource,
  match r.duration with
  | .partiesLifetime party verified =>
    fact lifetimeSource s!"Der Vertrag ist für die Lebenszeit der Vertragspartei {party.identify r.lease} geschlossen" verified
  | .longerThanThirtyYears verified | .otherDuration verified =>
    fact lifetimeSource "Das Mietverhältnis ist während der Lebenszeit einer der Vertragsparteien vereinbart" (absentEvidence verified)
  | .unknown => gap lifetimeSource "Mietdauer für die Lebenszeit des Vermieters oder Mieters"
  | .disputed => fact lifetimeSource "Lebenszeitabrede ist streitig" .disputed]

def LongTermReview.durationQualifies (r : LongTermReview) : Guard :=
  match r.duration with
  | .longerThanThirtyYears verified =>
    fact longDurationSource "Das Mietverhältnis ist für eine rechtlich beurteilte Dauer von mehr als dreißig Jahren geschlossen" verified
  | .partiesLifetime _ verified | .otherDuration verified =>
    fact longDurationSource "Gesetzlich erfasste überlange Mietdauer ist für dieses Mietverhältnis belegt" (absentEvidence verified)
  | .unknown => gap longDurationSource "Rechtlich maßgebliche Einordnung der vereinbarten Mietdauer"
  | .disputed => fact longDurationSource "Rechtlich einschlägige Einordnung der vereinbarten Dauer ist streitig" .disputed

def LongTermReview.handoverMatches (r : LongTermReview) : Guard := .all [
  r.recordedHandover.qualified r.lease r.atTime longDurationSource,
  .check "Die Fristberechnung verwendet genau die überlassene Mietsache und das festgestellte Überlassungsereignis"
    (r.recordedHandover.event.name == r.datedHandover.event.name &&
      r.recordedHandover.event.atTime == r.datedHandover.event.atTime),
  r.datedHandover.verifiedThrough r.atTime longDurationSource "Rechtlich einschlägige Überlassung der Mietsache"]

def LongTermReview.earliestExercise (r : LongTermReview) : Option Tick :=
  computedCutoff r.datedHandover.civil.day (.years 30) .other

def LongTermReview.thirtyYearsElapsed (r : LongTermReview) : Guard := .all [r.handoverMatches,
  match r.earliestExercise with
  | some first => .check s!"Dreißig Kalenderjahre seit der Überlassung sind abgelaufen (erste Zeitmarke danach: {first})" (first ≤ r.atTime)
  | none => gap longDurationSource "Erste rechtlich mögliche Ausübung nach Ablauf von dreißig Jahren seit der Überlassung"]

def LongTermReview.mayGiveNotice (r : LongTermReview) : Guard := .all [
  r.lease.contract r.atTime longDurationSource,r.durationQualifies,r.thirtyYearsElapsed,.deny r.excludedForLife,
  fact longDurationSource "Das konkret geprüfte Mietverhältnis besteht am maßgeblichen Kündigungszeitpunkt fort"
    r.stillTerminableAtThisTime]

structure LongTermNotice where
  lease : LeaseRef
  formationAt : Tick
  declaring : LeaseParty
  recipient : String
  sent : Occurrence
  received : Occurrence
  endAfterApplicableStatutoryNotice : Datum Tick := .unknown
  fulfillsApplicableFormReceiptAndDeclarations : Evidence := .unknown
  endLegallyCorrectForStatutoryNotice : Evidence := .unknown
  deriving Repr

def LongTermNotice.qualifies (n : LongTermNotice) (r : LongTermReview) (asOf : Tick) : Guard := .all [
  r.mayGiveNotice,
  .check "Die außerordentliche Kündigung betrifft genau denselben Vertrag und wurde der anderen Vertragspartei zugeordnet"
    (n.lease == r.lease.key && n.formationAt == r.lease.formation.atTime &&
      n.recipient == (otherParty n.declaring).identify r.lease && !n.sent.name.isEmpty && !n.received.name.isEmpty &&
      r.lease.formation.atTime ≤ n.sent.atTime && n.sent.atTime ≤ n.received.atTime &&
      n.received.atTime == r.atTime && asOf ≤ r.lease.asOf),
  n.sent.observed asOf "Abgabe der Kündigungserklärung aus § 544" [longDurationSource],
  n.received.observed asOf "Rechtlich erheblicher Zugang dieser Kündigung bei der anderen Vertragspartei" [longDurationSource],
  fact longDurationSource "Einschlägige Anforderungen an Erklärung, Form und Zugang sind für diese Kündigung rechtlich belegt"
    n.fulfillsApplicableFormReceiptAndDeclarations,
  fact longDurationSource "Ende des Mietverhältnisses ist nach der rechtlich einschlägigen gesetzlichen Kündigungsfrist geprüft"
    n.endLegallyCorrectForStatutoryNotice,
  n.endAfterApplicableStatutoryNotice.checked "Vertragsende nach der rechtlich bestimmten Kündigungsfrist" [longDurationSource] fun last =>
    .all [.check "Ablauf der gesetzlichen Kündigungsfrist liegt nach dem zugeordneten Kündigungszugang" (r.atTime < last),
      match r.lease.period.endsBefore with
      | some endByOtherGround => .check "Kündigung wirkt spätestens zu einem anderweitig bereits bestimmten Mietzeitende"
          (last ≤ endByOtherGround)
      | none => .top]]

def LongTermReview.findings (r : LongTermReview) (exercise : Option LongTermNotice := none) : List (Branch String) :=
  let subject := r.lease.key.subject
  let possibilities := [LeaseParty.landlord,.tenant].map fun party =>
    finding (match party with | .landlord => "544-landlord-may-terminate" | .tenant => "544-tenant-may-terminate")
      [longDurationSource] (subject ++ " · " ++ party.identify r.lease)
      s!"{party.identify r.lease} kann das geprüfte Mietverhältnis außerordentlich mit der gesetzlichen Frist kündigen."
      r.mayGiveNotice (some r.atTime)
  let expiry := match exercise with
    | some n => [finding "544-exercised-termination-with-statutory-notice" [longDurationSource] subject
        "Die konkret erklärte Kündigung beendet das Mietverhältnis zum rechtlich bestimmten Ablauf der gesetzlichen Frist."
        (n.qualifies r r.lease.asOf) n.endAfterApplicableStatutoryNotice.value?]
    | none => []
  [finding "544-thirty-years-since-transfer-have-elapsed" [longDurationSource,Deadlines.eventSource,Deadlines.monthsSource]
      subject "Die Wartezeit seit der rechtlich einschlägigen Überlassung ist am geprüften Zeitpunkt abgelaufen."
      r.thirtyYearsElapsed r.earliestExercise,
   finding "544-lifetime-clause-precludes-this-termination" [lifetimeSource] subject
      "Für die nach Lebenszeit einer Vertragspartei bestimmte Mietdauer ist die Kündigung nach § 544 unzulässig."
      r.excludedForLife (some r.atTime)] ++ possibilities ++ expiry

structure ContinuedUse where
  ended : LeaseEndRef
  tenant : String
  use : CivilOccurrence
  continuedUseInTheLegallyRelevantSense : Evidence := .unknown
  earliestRelevantContinuation : Evidence := .unknown
  deriving Repr

def ContinuedUse.applies (c : ContinuedUse) (e : LeaseEnding) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  e.base l asOf revivalSource,
  .check "Die Fortsetzung betrifft dieselbe abgelaufene Mietzeit und den Mieter"
    (c.ended == e.ref && c.tenant == l.key.tenant && e.exclusiveEnd.event.atTime ≤ c.use.event.atTime),
  c.use.verifiedThrough asOf revivalSource "Beginn des tatsächlich fortgesetzten Gebrauchs",
  fact revivalSource "Der Mieter setzt den konkreten Gebrauch der Mietsache nach dem bisherigen Ende rechtlich im Sinne des § 545 fort"
    c.continuedUseInTheLegallyRelevantSense,
  fact tenantStartSource "Der konkrete Vorgang ist der maßgebliche Beginn dieser Fortsetzung"
    c.earliestRelevantContinuation]

structure LandlordKnowledge where
  ended : LeaseEndRef
  continuedUseId : String
  landlord : String
  learned : CivilOccurrence
  followsUseAtSameTick : Evidence := .unknown
  legallyRelevantFirstAwareness : Evidence := .unknown
  deriving Repr

def LandlordKnowledge.applies (k : LandlordKnowledge) (c : ContinuedUse) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  .check "Kenntnis der Vermieterseite betrifft dieselbe tatsächliche Fortsetzung durch den Mieter"
    (k.ended == c.ended && k.continuedUseId == c.use.event.name && k.landlord == l.key.landlord &&
      !k.learned.event.name.isEmpty && k.learned.event.name != c.use.event.name),
  k.learned.verifiedThrough asOf landlordStartSource "Erste rechtlich einschlägige Kenntnis des Vermieters von der Fortsetzung",
  AssignmentDebtorProtection.precedes c.use.event.atTime k.learned.event.atTime k.followsUseAtSameTick
    "Kenntnis folgt auf die konkret festgestellte tatsächliche Fortsetzung" landlordStartSource,
  fact landlordStartSource "Kenntnis genau dieser tatsächlichen Fortsetzung ist dem Vermieter zum bezeichneten Zeitpunkt rechtlich zuzuschreiben"
    k.legallyRelevantFirstAwareness]

structure ObjectionCalendar where
  place : String
  placeIsLegallyDetermined : Evidence := .unknown
  localHolidays : Deadlines.Holidays := []
  deriving Repr

def ObjectionCalendar.firstLateDay (cal : ObjectionCalendar) (origin : CivilOccurrence) : Option Tick :=
  computedCutoff origin.civil.day (.weeks 2) (.declaration (some cal.place)) cal.localHolidays

def ObjectionCalendar.applies (cal : ObjectionCalendar) (src : String) : Guard := .all [
  .check "Der rechtlich maßgebliche Erklärungsort ist bezeichnet" !cal.place.isEmpty,
  fact src "Rechtlich einschlägiger Erklärungsort für die kalendarische Prüfung einschließlich § 193 BGB"
    cal.placeIsLegallyDetermined]

inductive ObjectionTiming where
  | regular (atStartAfterTrigger : Evidence)
  | anticipatory (legallyAcceptedInAdvance : Evidence)
  deriving Repr

structure ContraryStatement where
  ended : LeaseEndRef
  continuationId : String
  id : String
  declaring : LeaseParty
  recipient : String
  sent : Occurrence
  received : Occurrence
  effectivelyDeclaresOppositionToThisFutureUse : Evidence := .unknown
  timing : ObjectionTiming := .regular .unknown
  deriving Repr

structure ObjectionDossier where
  ended : LeaseEndRef
  continuationId : String
  auditedThrough : Tick
  completeForLandlord : Evidence := .unknown
  completeForTenant : Evidence := .unknown
  statements : List ContraryStatement := []
  deriving Repr

def ObjectionDossier.completeFor (file : ObjectionDossier) (party : LeaseParty) : Evidence := match party with
  | .landlord => file.completeForLandlord
  | .tenant => file.completeForTenant

structure RenewalReview where
  lease : LeaseContext
  previousEnd : LeaseEnding
  continuation : ContinuedUse
  asOf : Tick
  tenantCalendar : ObjectionCalendar
  landlordCalendar : ObjectionCalendar
  knowledge : Option LandlordKnowledge := none
  file : ObjectionDossier
  statutoryRenewalRouteApplicable : Evidence := .unknown
  deriving Repr

def RenewalReview.applies (r : RenewalReview) : Guard := .all [
  r.continuation.applies r.previousEnd r.lease r.asOf,
  fact revivalSource "Die gesetzliche stillschweigende Verlängerung ist in diesem konkret geprüften Mietverhältnis rechtlich anwendbar"
    r.statutoryRenewalRouteApplicable]

def RenewalReview.anchor (r : RenewalReview) (party : LeaseParty) : Option CivilOccurrence := match party with
  | .tenant => some r.continuation.use
  | .landlord => r.knowledge.map (·.learned)

def renewalStartSource : LeaseParty → String
  | .tenant => tenantStartSource
  | .landlord => landlordStartSource

def RenewalReview.anchorVerified (r : RenewalReview) (party : LeaseParty) : Guard :=
  match party with
  | .tenant => r.applies
  | .landlord => .all [r.applies,
      match r.knowledge with
      | some k => k.applies r.continuation r.lease r.asOf
      | none => gap landlordStartSource "Wann der Vermieter erstmals von der konkreten Fortsetzung Kenntnis erlangte"]

def RenewalReview.calendarFor (r : RenewalReview) : LeaseParty → ObjectionCalendar
  | .tenant => r.tenantCalendar
  | .landlord => r.landlordCalendar

def RenewalReview.firstLate (r : RenewalReview) (party : LeaseParty) : Option Tick :=
  (r.anchor party).bind ((r.calendarFor party).firstLateDay ·)

def RenewalReview.firstLateWithoutExtension (r : RenewalReview) (party : LeaseParty) : Option Tick :=
  (r.anchor party).bind fun start => computedCutoff start.civil.day (.weeks 2) .other

def RenewalReview.knownWindow (r : RenewalReview) (party : LeaseParty) : Guard :=
  let src := renewalStartSource party
  .all [r.anchorVerified party,(r.calendarFor party).applies src,
    if (r.firstLate party).isSome then .top else
      gap src "Rechtlich bestimmter erster Zeitpunkt nach Ablauf der zweiwöchigen Frist einschließlich erforderlicher Orts- und Feiertagsprüfung"]

def RenewalReview.windowElapsed (r : RenewalReview) (party : LeaseParty) : Guard := .all [
  r.knownWindow party,
  match r.firstLate party with
  | some after => .check s!"Erster nicht mehr zur zweiwöchigen Frist gehörender Zeitpunkt {after} ist erreicht" (after ≤ r.asOf)
  | none => gap (renewalStartSource party) "Zugeordneter Zeitpunkt nach Fristablauf"]

def ContraryStatement.matches (s : ContraryStatement) (r : RenewalReview) (party : LeaseParty) : Bool :=
  s.ended == r.previousEnd.ref && s.continuationId == r.continuation.use.event.name && s.declaring == party

def ContraryStatement.withinEnd (s : ContraryStatement) (r : RenewalReview) : Guard :=
  match r.firstLateWithoutExtension s.declaring with
  | some rawEnd =>
    if s.received.atTime < rawEnd then
      .check "Zugang der Erklärung liegt bereits vor dem frühesten kalendarischen Ablauf" true
    else .all [r.knownWindow s.declaring,
      match r.firstLate s.declaring with
      | some ends => .check "Wirksame Mitteilung an die andere Vertragspartei liegt innerhalb der rechtlich bestimmten Frist"
          (s.received.atTime < ends)
      | none => gap objectionSource "Rechtlich bestimmtes Ende der zweiwöchigen Widerspruchsfrist für diese Partei"]
  | none => gap objectionSource "Kalendarisches Ende der zweiwöchigen Frist für diese Partei"

def ContraryStatement.timingFits (s : ContraryStatement) (r : RenewalReview) : Guard := match s.timing with
  | .regular afterTrigger => .all [r.anchorVerified s.declaring,
      match r.anchor s.declaring with
      | some starts => .all [
        AssignmentDebtorProtection.precedes starts.event.atTime s.received.atTime afterTrigger
          "Rechtlich wirksame Mitteilung erfolgt nach dem parteispezifischen Auslöser" objectionSource,
        s.withinEnd r]
      | none => gap objectionSource "Beginn der zweiwöchigen Widerspruchsfrist für diese Partei"]
  | .anticipatory admissible => .all [
      (if s.received.atTime < r.continuation.use.event.atTime then .top else
        match r.anchor s.declaring with
        | some starts => .all [r.anchorVerified s.declaring,
          .check "Vorausgegangene Erklärung ist vor Beginn der Frist dieser Partei wirksam zugegangen"
            (s.received.atTime < starts.event.atTime)]
        | none => gap objectionSource "Vorausgehende Erklärung und Zeitpunkt des gesetzlichen Fristauslösers sind zugeordnet"),
      fact objectionSource "Die vorausgehende Erklärung verhindert nach eigenständiger rechtlicher Prüfung gerade diese stillschweigende Verlängerung"
        admissible]

def ContraryStatement.qualifies (s : ContraryStatement) (r : RenewalReview) (party : LeaseParty) : Guard := .all [
  r.applies,
  .check "Mitteilung der konkreten Partei an die andere Vertragspartei ist dieser Fortsetzung und demselben Mietverhältnis zugeordnet"
    (s.matches r party && s.recipient == (otherParty party).identify r.lease && !s.id.isEmpty &&
      !s.sent.name.isEmpty && !s.received.name.isEmpty && s.sent.atTime ≤ s.received.atTime &&
      r.lease.formation.atTime ≤ s.sent.atTime),
  s.sent.observed r.asOf "Tatsächlich abgegebene Mitteilung" [objectionSource],
  s.received.observed r.asOf "Der anderen Partei rechtlich zugegangene Mitteilung" [objectionSource],
  fact objectionSource "Erklärung bringt den der konkreten Fortsetzung entgegenstehenden Willen wirksam zum Ausdruck"
    s.effectivelyDeclaresOppositionToThisFutureUse,
  s.timingFits r]

def RenewalReview.fileApplies (r : RenewalReview) : Bool :=
  r.file.ended == r.previousEnd.ref && r.file.continuationId == r.continuation.use.event.name &&
    r.file.auditedThrough ≤ r.asOf

def RenewalReview.completeWindow (r : RenewalReview) (party : LeaseParty) : Evidence :=
  if !r.fileApplies then .unknown else
    match r.firstLate party with
    | some cutoff =>
      if (r.knownWindow party).established && cutoff ≤ r.file.auditedThrough then r.file.completeFor party else .unknown
    | none => .unknown

def RenewalReview.opposed (r : RenewalReview) (party : LeaseParty) : Guard :=
  if !r.fileApplies then gap objectionSource "Akte der Erklärungen betrifft genau die bisherige Mietzeit und die festgestellte Fortsetzung"
  else
    let candidates := r.file.statements.filter (·.matches r party)
    let checked := candidates.map fun n =>
      if (candidates.filter (·.id == n.id)).length > 1 then
        fact objectionSource "Mehrere Belege zur selben Widerspruchserklärung sind abzugleichen" .disputed
      else n.qualifies r party
    let possibleUnrecorded := fact objectionSource
      "Eine weitere nach § 545 für diesen Parteipfad rechtlich beachtliche Gegenerklärung kommt in Betracht"
      (absentEvidence (r.completeWindow party))
    .any (checked ++ [possibleUnrecorded])

def RenewalReview.canBeSettledFor (r : RenewalReview) (party : LeaseParty) : Guard :=
  let window := r.windowElapsed party
  .any [window,gap (renewalStartSource party)
    "Bis zum rechtlich feststehenden Fristablauf bleibt die endgültige Verlängerungswirkung für diese Partei offen"]

def RenewalReview.indefinitelyRenewed (r : RenewalReview) : Guard := .all [
  r.applies,r.canBeSettledFor .tenant,r.canBeSettledFor .landlord,.deny (r.opposed .tenant),.deny (r.opposed .landlord)]

def RenewalReview.toDurationExtension (r : RenewalReview) (target : FixedLeaseReview) : Option DurationExtension :=
  if r.lease.key == target.lease.key && r.lease.formation.atTime == target.lease.formation.atTime &&
      r.previousEnd.ref.id == target.agreed.ref.termId && r.asOf == target.asOf &&
      target.agreed.endingAt? == some r.previousEnd.exclusiveEnd.event.atTime && r.indefinitelyRenewed.established then
    some ⟨target.agreed.ref,r.previousEnd.exclusiveEnd.event.atTime,
      ⟨"Fortbestand aufgrund § 545 ist zum bezeichneten Zeitpunkt belegt",r.asOf,.yes⟩,.continuedUse,.yes⟩
  else none

def RenewalReview.findings (r : RenewalReview) : List (Branch String) :=
  let subject := r.lease.key.subject ++ " · " ++ r.previousEnd.ref.id
  let partyRules (party : LeaseParty) :=
    let (id,label) := match party with
    | .tenant => ("tenant","Für den Mieter beginnt die Frist mit der festgestellten Fortsetzung des Gebrauchs.")
    | .landlord => ("landlord","Für den Vermieter beginnt die Frist mit der rechtlich zugeordneten Kenntnis von der Fortsetzung.")
    let src := renewalStartSource party
    let addressed := subject ++ " · " ++ party.identify r.lease
    [finding ("545-" ++ id ++ "-period-has-started") [src] addressed label
      (r.anchorVerified party) ((r.anchor party).map (·.event.atTime)),
     finding ("545-" ++ id ++ "-has-valid-opposition") [objectionSource,src] addressed
      "Eine rechtlich beachtliche Erklärung gegen die konkret geprüfte Fortsetzung ist der anderen Vertragspartei zugegangen."
      (r.opposed party),
     finding ("545-" ++ id ++ "-period-has-elapsed") [src,Deadlines.monthsSource,Deadlines.workingSource] addressed
      "Die parteibezogene Zweiwochenfrist ist nach den konkret belegten Kalenderdaten abgelaufen."
      (r.windowElapsed party) (r.firstLate party)]
  [finding "545-lease-renewed-for-indefinite-duration" [revivalSource,objectionSource,tenantStartSource,landlordStartSource] subject
      "Die festgestellte Fortsetzung hat das Mietverhältnis nach dem bisherigen Ende auf unbestimmte Zeit verlängert."
      r.indefinitelyRenewed (some r.previousEnd.exclusiveEnd.event.atTime)] ++ partyRules .tenant ++ partyRules .landlord

theorem validTenantOppositionExcludesRenewal (r : RenewalReview)
    (proven : (r.opposed .tenant).established = true) : r.indefinitelyRenewed.established false = true := by
  simp [RenewalReview.indefinitelyRenewed,Guard.all,Guard.deny,Guard.established,proven]

namespace Examples

open Std.Time
open LeaseEnforcementAndDuration (DurationFinding DurationRef)

private def stamp (name : String) (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (second : Fin 86400 := 0) : CivilOccurrence :=
  let civil : Moment := ⟨PlainDate.ofYearMonthDayClip year month day,second⟩
  ⟨⟨name,civil.tick?.getD 0,.yes⟩,civil⟩
private def t (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal) (second : Fin 86400 := 0) : Tick :=
  (stamp "Zeit" year month day second).event.atTime
private def key : LeaseRef := ⟨"Vertrag um die Werkstatt W", "Werkstatt K", "Marek", "Seda"⟩
private def delivered := stamp "Rechtlich einschlägige Übergabe" 2000 2 29 38000
private def longLease : LeaseContext := ⟨key,(stamp "Mietvertrag geschlossen" 1999 12 30 24000).event,
  ⟨delivered.event.atTime,some (t 2035 12 1),t 2036 1 1,.yes⟩,t 2036 1 1,.nonResidentialRooms,.yes,.yes,.yes⟩
private def longReview : LongTermReview := ⟨longLease,.longerThanThirtyYears .yes,
  ⟨key,key.thing,delivered.event,.yes⟩,delivered,t 2030 3 1,.yes⟩
private def notice : LongTermNotice := ⟨key,longLease.formation.atTime,.landlord,key.tenant,
  (stamp "Außerordentliche Kündigung abgegeben" 2030 3 1).event,
  (stamp "Außerordentliche Kündigung zugegangen" 2030 3 1).event,.found (t 2030 10 1),.yes,.yes⟩

private def calendar (day : Day.Ordinal) (second : Fin 86400 := 0) := t 2028 6 day second
private def shortLease : LeaseContext := ⟨key,(stamp "Befristetes Mietverhältnis begründet" 2028 1 5).event,
  ⟨t 2028 1 10,some (calendar 3),calendar 30,.yes⟩,calendar 30,.nonResidentialRooms,.yes,.yes,.yes⟩
private def endRef : LeaseEndRef := ⟨key,shortLease.formation.atTime,"Wirkungsende der Vertragsfassung A"⟩
private def priorEnd : LeaseEnding := ⟨endRef,stamp "Erster Zeitpunkt nach der ursprünglich bestimmten Mietzeit" 2028 6 3,
  "Wirksam befristete Mietdauer",.yes,.unknown⟩
private def continued : ContinuedUse := ⟨endRef,key.tenant,stamp "Seda setzt Werkstattgebrauch tatsächlich fort" 2028 6 3 35000,.yes,.yes⟩
private def ownerLearns : LandlordKnowledge := ⟨endRef,continued.use.event.name,key.landlord,
  stamp "Marek erlangt Kenntnis von dieser Fortsetzung" 2028 6 7 42000,.unknown,.yes⟩
private def localCalendar : ObjectionCalendar := ⟨"Beispielort",.yes,[
  ⟨(stamp "Montag" 2028 6 19).civil.day,"Beispielort",.no⟩,
  ⟨(stamp "Mittwoch" 2028 6 21).civil.day,"Beispielort",.no⟩]⟩
private def ready : RenewalReview := ⟨shortLease,priorEnd,continued,calendar 26,localCalendar,localCalendar,some ownerLearns,
  ⟨endRef,continued.use.event.name,calendar 26,.yes,.yes,[]⟩,.yes⟩
private def projectedFixed : FixedLeaseReview := ⟨shortLease,
  ⟨⟨key,shortLease.formation.atTime,endRef.id⟩,shortLease.formation,.fixed (.found (calendar 3)) .yes,.yes⟩,
  calendar 26,⟨none,.yes⟩,⟨none,.unknown⟩⟩
private def putAt (r : RenewalReview) (asOf : Tick) : RenewalReview :=
  {r with asOf, file := {r.file with auditedThrough := asOf}}
private def retort (party : LeaseParty) (when : Tick) (id : String) : ContraryStatement :=
  ⟨endRef,continued.use.event.name,id,party,(otherParty party).identify shortLease,
    ⟨id ++ " abgegeben",when,.yes⟩,⟨id ++ " zugegangen",when,.yes⟩,.yes,.regular .unknown⟩
private def tenantObjected := retort .tenant (calendar 19 86399) "Entgegenstehender Wille des Mieters"
private def landlordObjectsAfterTenantPeriod := retort .landlord (calendar 20 100) "Entgegenstehender Wille des Vermieters"
private def aboutToContinue := retort .landlord (calendar 1 40000) "Dem konkret angekündigten weiteren Gebrauch wird frühzeitig widersprochen"
private def withinBeforeHolidayQuestion := retort .tenant (calendar 8 36000) "Widerspruch vor dem kalendarischen Mindestende"
private def withStatement (r : RenewalReview) (s : ContraryStatement) : RenewalReview :=
  {r with file := {r.file with statements := s :: r.file.statements}}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem longLeaseUsesHandoverAndTheExclusiveEndOfThirtyYears :
    longReview.earliestExercise = some (t 2030 3 1) ∧
    longReview.mayGiveNotice.established = true ∧
    (({longReview with atTime := t 2030 2 28 86399} : LongTermReview).mayGiveNotice).established false = true ∧
    (({longReview with recordedHandover := {longReview.recordedHandover with item := "Andere Mietsache"}} : LongTermReview).mayGiveNotice).established false = true := by decide

theorem lifetimeExceptionAndActualTerminationStayIndependent :
    let lifetime := {longReview with duration := .partiesLifetime .tenant .yes}
    let noMoreThanThirty := {longReview with duration := .otherDuration .yes}
    lifetime.excludedForLife.established = true ∧ lifetime.mayGiveNotice.established false = true ∧
    noMoreThanThirty.mayGiveNotice.established false = true ∧
    (notice.qualifies longReview longLease.asOf).established = true ∧
    openGuard (({notice with endAfterApplicableStatutoryNotice := .unknown} : LongTermNotice).qualifies longReview longLease.asOf) = true := by decide

theorem tenantAndLandlordPeriodsUseDifferentTriggers :
    ready.firstLate .tenant = some (calendar 20) ∧ ready.firstLate .landlord = some (calendar 22) ∧
    ((putAt ready (calendar 20)).windowElapsed .tenant).established = true ∧
    ((putAt ready (calendar 20)).windowElapsed .landlord).established false = true ∧
    openGuard (putAt ready (calendar 20)).indefinitelyRenewed = true ∧
    openGuard ({ready with knowledge := none} : RenewalReview).indefinitelyRenewed = true ∧
    ready.indefinitelyRenewed.established = true := by decide

theorem anyEffectiveOppositionIsEnoughAndEarlyStatementsDoNotNeedHolidayEvidence :
    let fromTenant := withStatement ready tenantObjected
    let fromLandlord := withStatement ready landlordObjectsAfterTenantPeriod
    let tooLate := withStatement ready {tenantObjected with received := ⟨"Widerspruch zu spät zugegangen",calendar 20,.yes⟩}
    let earlyInUnknownCalendar := withStatement {ready with tenantCalendar := {localCalendar with localHolidays := []}} withinBeforeHolidayQuestion
    let beforeContinuation := withStatement {ready with knowledge := none} {aboutToContinue with timing := .anticipatory .yes}
    (fromTenant.opposed .tenant).established = true ∧ fromTenant.indefinitelyRenewed.established false = true ∧
    (fromLandlord.opposed .landlord).established = true ∧ fromLandlord.indefinitelyRenewed.established false = true ∧
    (tooLate.opposed .tenant).established false = true ∧ tooLate.indefinitelyRenewed.established = true ∧
    (earlyInUnknownCalendar.opposed .tenant).established = true ∧ earlyInUnknownCalendar.indefinitelyRenewed.established false = true ∧
    (beforeContinuation.opposed .landlord).established = true := by decide

theorem confirmedRenewalDisplacesTheCorrespondingFixedExpiry :
    let connection := ready.toDurationExtension projectedFixed
    let evaluated := {projectedFixed with extension := ⟨connection,.unknown⟩}
    connection.isSome = true ∧ evaluated.provenExtension.established = true ∧ evaluated.expired.established false = true ∧
    (ready.toDurationExtension {projectedFixed with asOf := calendar 27}).isNone = true ∧
    (ready.toDurationExtension {projectedFixed with agreed := {projectedFixed.agreed with ref := ⟨key,shortLease.formation.atTime,"Andere Fassung"⟩}}).isNone = true := by decide

private def demo (id description : String) (asOf : Tick) (branches : List (Branch String)) : PackageCase :=
  ⟨"LR-" ++ id,description,branches,some asOf,[],[]⟩
private def oldLeaseCase (id description : String) (r : LongTermReview) (n : Option LongTermNotice := none) :=
  demo id description r.atTime (r.findings n)
private def renewalCase (id description : String) (r : RenewalReview) := demo id description r.asOf r.findings

def cases : List PackageCase := [
  oldLeaseCase "WARTEZEIT-NACH-UEBERLASSUNG" "Der überlange Vertrag wurde 1999 geschlossen. Überlassung war am 29. Februar 2000. Am 1. März 2030 dürfen beide Parteien die außerordentliche Kündigung mit gesetzlicher Frist in Betracht ziehen." longReview,
  oldLeaseCase "WARTEZEIT-LETZTER-TAG" "Am letzten Tag im Februar des 30. Jahres seit tatsächlicher Überlassung ist die Wartezeit noch nicht abgelaufen." {longReview with atTime := t 2030 2 28 86399},
  oldLeaseCase "GENAU-DREISSIG-JAHRE" "Die rechtlich vereinbarte Dauer beträgt genau 30 Jahre. Der Zweig für eine längere Mietdauer ist ausdrücklich ausgeschlossen." {longReview with duration := .otherDuration .yes},
  oldLeaseCase "LEBENSZEIT-MIETER" "Die Parteien haben den Mietvertrag rechtlich für die Lebenszeit der Mieterin geschlossen." {longReview with duration := .partiesLifetime .tenant .yes},
  oldLeaseCase "LEBENSZEIT-VERMIETER" "Der Mietvertrag ist rechtlich auf die Lebenszeit des Vermieters bezogen." {longReview with duration := .partiesLifetime .landlord .yes},
  oldLeaseCase "ZEITBESTIMMUNG-STREITIG" "Die Einordnung der Dauerabrede anhand der konkret bezeichneten Vertragsfassung ist streitig." {longReview with duration := .disputed},
  oldLeaseCase "KUENDIGUNG-ERKLAERT-FRIST-BELEGT" "Die rechtlich wirksame außerordentliche Kündigung geht nach der Wartezeit zu. Das Ende nach der hier anwendbaren gesetzlichen Kündigungsfrist ist belegt." longReview (some notice),
  oldLeaseCase "KUENDIGUNG-ERKLAERT-FRIST-OFFEN" "Zugang und Voraussetzungen der außerordentlichen Kündigung sind geprüft. Der rechtlich bestimmte Ablauf ihrer gesetzlichen Frist steht offen." longReview (some {notice with endAfterApplicableStatutoryNotice := .unknown}),
  renewalCase "FORTSETZUNG-FRISTEN-VERSTRICHEN" "Seda nutzt die Werkstatt seit Samstag, 3. Juni, tatsächlich weiter. Marek erlangt Kenntnis am 7. Juni. Am 26. Juni sind beide nach § 193 und belegter lokaler Feiertagslage bestimmten Zeiträume jeweils ohne Gegenerklärung verstrichen." ready,
  renewalCase "FORTSETZUNG-NUR-MIETERFRIST-VERSTRICHEN" "Am 20. Juni ist die Frist der Mieterin abgelaufen. Dem Vermieter bleibt nach seiner erst später erlangten Kenntnis weitere Zeit." (putAt ready (calendar 20)),
  renewalCase "FORTSETZUNG-KENNTNIS-OFFEN" "Die Fortsetzung ist belegt. Für den rechtlich maßgeblichen Beginn der Vermieterfrist ist die Kenntnis noch nicht festgestellt." {ready with knowledge := none},
  renewalCase "FORTSETZUNG-WERKTAG-OFFEN" "Die Mieterfrist endet nach dem einfachen Kalender an einem Sonnabend. Für den möglichen nächstfolgenden Werktag bleibt der Feiertagsbefund offen." {ready with tenantCalendar := {localCalendar with localHolidays := []}},
  renewalCase "FORTSETZUNG-ZUGANG-LETZTE-SEKUNDE" "Der der Fortsetzung entgegenstehende Wille der Mieterin geht am bescheinigten letzten Werktag vor Mitternacht dem Vermieter zu." (withStatement ready tenantObjected),
  renewalCase "FORTSETZUNG-ZUGANG-AB-MITTERNACHT" "Die Mieterin gibt ihren Widerspruch am letzten zulässigen Werktag ab. Sein tatsächlicher Zugang erfolgt erst ab Mitternacht am folgenden Tag." (withStatement ready {tenantObjected with received := ⟨"Verspäteter Zugang",calendar 20,.yes⟩}),
  renewalCase "FORTSETZUNG-SPAETERE-VERMIETERFRIST" "Der Vermieter widerspricht zugegangen erst nach Ablauf der Mieterfrist. Seine eigene Frist nach tatsächlicher Kenntnis läuft zu diesem Zeitpunkt noch." (withStatement ready landlordObjectsAfterTenantPeriod),
  renewalCase "FORTSETZUNG-RECHTZEITIG-TROTZ-OFFENER-FEIERTAGE" "Die Mieterin widerspricht bereits vor dem frühesten kalendarischen Fristende. Eine mögliche weitere Feiertagsverschiebung braucht für diese Erklärung nicht festzustehen." (withStatement {ready with tenantCalendar := {localCalendar with localHolidays := []}} withinBeforeHolidayQuestion),
  renewalCase "FORTSETZUNG-ANTIZIPIERTER-WIDERSPRUCH" "Der Vermieter hat seinen entgegenstehenden Willen bereits vor der späteren Fortsetzung wirksam erklärt. Die rechtliche Eignung dieses konkreten Vorabwiderspruchs ist als eigener Befund gegeben." (withStatement {ready with knowledge := none} {aboutToContinue with timing := .anticipatory .yes}),
  renewalCase "FORTSETZUNG-FREMDE-ERKLAERUNG" "Die nach ihrer Form und Zeit mögliche Gegenerklärung ging einem unbeteiligten Dritten zu. Die einschlägige Akte ist vollständig." (withStatement ready {tenantObjected with recipient := "Unbeteiligte Person"}),
  renewalCase "FORTSETZUNG-AKTE-OFFEN" "Am Bewertungszeitpunkt sind zwar beide Fristen abgelaufen. Die Akte über fristwahrende Erklärungen des Vermieters ist noch nicht vollständig." {ready with file := {ready.file with completeForLandlord := .unknown}},
  demo "FORTSETZUNG-BRUECKE-ZUR-BEFRISTUNG" "Der nach § 545 bestätigte Fortbestand wird für dieselbe Vertragsfassung und dasselbe bisherige Ende in die § 542-Prüfung übernommen." ready.asOf
    (ready.findings ++ ({projectedFixed with extension := ⟨ready.toDurationExtension projectedFixed,.unknown⟩} : FixedLeaseReview).findings) ]

end Examples

def package : Package where
  id := "lease-term-end-and-renewal"
  title := "Überlange Bindung und stillschweigende Verlängerung des Mietverhältnisses"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseTermEndAndRenewal
