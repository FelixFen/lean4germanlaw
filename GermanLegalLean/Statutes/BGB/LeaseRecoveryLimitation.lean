import GermanLegalLean.Statutes.BGB.LeaseReturnAndSettlement
import GermanLegalLean.Statutes.BGB.LimitationEffects

namespace GermanLegalLean.BGB.LeaseRecoveryLimitation

open LeaseObligationsAndRentReduction (LeaseContext LeaseRef)
open LeaseTermEndAndRenewal (CivilOccurrence LeaseEnding startOfDayTick)
open PerformanceBreach (Occurrence Record)
open Obligations (Datum)

abbrev landlordPeriodSource := "bgb.548.1.1.landlord-claims-for-alteration-or-deterioration-six-months"
abbrev physicalReturnSource := "bgb.548.1.2.landlord-period-starts-on-recovery-of-possession"
abbrev returnClaimSource := "bgb.548.1.3.landlord-damage-claims-also-barred-with-return-claim"
abbrev tenantExpenseSource := "bgb.548.2.1.tenant-expense-claims-six-months-from-lease-end"
abbrev tenantRemovalSource := "bgb.548.2.1.tenant-permission-to-remove-claims-six-months-from-lease-end"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown
private def emit (id : String) (refs : List String) (subject description : String) (g : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id,refs,subject,description,g,if g.established then when else none⟩

structure ClaimRef where
  lease : LeaseRef
  formationAt : Tick
  claim : String
  holder : String
  opposingParty : String
  connectedSubject : String
  deriving BEq, Repr

inductive StatutoryKind where
  | landlordDeterioration (legallyInThisClass : Evidence)
  | tenantExpense (legallyInThisClass : Evidence)
  | tenantPermissionToRemove (legallyInThisClass : Evidence)
  | other (legallyOutside : Evidence)
  | unknown | disputed
  deriving Repr

def StatutoryKind.source : StatutoryKind → String
  | .landlordDeterioration _ => landlordPeriodSource
  | .tenantExpense _ => tenantExpenseSource
  | .tenantPermissionToRemove _ => tenantRemovalSource
  | _ => landlordPeriodSource

structure Claim where
  ref : ClaimRef
  kind : StatutoryKind
  legallyArisenAndRelevantPart : Evidence := .unknown
  deriving Repr

def Claim.identified (c : Claim) (l : LeaseContext) (asOf : Tick) (source : String) : Guard := .all [
  l.contract asOf source,
  .check "Einzelner Anspruch, Parteien und betroffener Gegenstand gehören zu diesem Mietvertrag"
    (c.ref.lease == l.key && c.ref.formationAt == l.formation.atTime && !c.ref.claim.isEmpty &&
      !c.ref.holder.isEmpty && !c.ref.opposingParty.isEmpty && !c.ref.connectedSubject.isEmpty),
  fact source "Genau der bezeichnete Anspruch ist im geprüften Umfang entstanden und Gegenstand der Verjährungsprüfung"
    c.legallyArisenAndRelevantPart]

def Claim.landlordKind (c : Claim) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  c.identified l asOf landlordPeriodSource,
  match c.kind with
  | .landlordDeterioration verified => .all [
    .check "Vermieter ist Gläubiger und Mieter ist Schuldner des geprüften Ersatzanspruchs"
      (c.ref.holder == l.key.landlord && c.ref.opposingParty == l.key.tenant),
    fact landlordPeriodSource "Der konkrete Ersatzanspruch betrifft gerade Veränderungen oder Verschlechterungen der Mietsache"
      verified]
  | .tenantExpense verified | .tenantPermissionToRemove verified | .other verified =>
    fact landlordPeriodSource "Ein Ersatzanspruch des Vermieters in der gesetzlich bezeichneten Fallgruppe liegt vor"
      (absentEvidence verified)
  | .unknown => gap landlordPeriodSource "Rechtliche Einordnung als Ersatzanspruch wegen Veränderungen oder Verschlechterungen der Mietsache"
  | .disputed => fact landlordPeriodSource "Einordnung des Ersatzanspruchs ist streitig" .disputed]

def Claim.tenantKind (c : Claim) (l : LeaseContext) (asOf : Tick) : Guard :=
  let source := c.kind.source
  .all [c.identified l asOf source,
    match c.kind with
    | .tenantExpense verified | .tenantPermissionToRemove verified => .all [
      .check "Mieter ist Gläubiger und Vermieter ist Schuldner des geprüften Anspruchs"
        (c.ref.holder == l.key.tenant && c.ref.opposingParty == l.key.landlord),
      fact source (match c.kind with
        | .tenantExpense .. => "Es ist der konkret bezeichnete Aufwendungsersatzanspruch des Mieters"
        | _ => "Es ist der Anspruch des Mieters auf Gestattung der Wegnahme der konkreten Einrichtung") verified]
    | .landlordDeterioration verified | .other verified =>
      fact source "Ein gesetzlich erfasster Aufwendungs- oder Gestattungsanspruch des Mieters liegt vor" (absentEvidence verified)
    | .unknown => gap source "Rechtliche Einordnung des Anspruchs des Mieters auf Aufwendungen oder Gestattung der Wegnahme"
    | .disputed => fact source "Rechtliche Einordnung dieses Anspruchs als Aufwendungen oder Gestattung der Wegnahme ist streitig" .disputed]

/-- Empfangsbefugnis für eine konkret bezeichnete Übergabe an eine andere Person. -/
structure RecoveryReceiptAuthority where
  lease : LeaseRef
  formedAt : Tick
  recipient : String
  recoveryEvent : String
  receivedAt : Tick
  authorizedForThisRecovery : Evidence := .unknown
  deriving Repr

structure RecoveryOfPossession where
  lease : LeaseRef
  formedAt : Tick
  receivedBy : String
  actualRecovery : CivilOccurrence
  legalRecoveryOfPossessionForThisThing : Evidence := .unknown
  firstReturnInThisClaimScope : Evidence := .unknown
  receiptAuthority : Option RecoveryReceiptAuthority := none
  deriving Repr

def RecoveryOfPossession.recipientQualified (h : RecoveryOfPossession) : Guard :=
  if h.receivedBy == h.lease.landlord then
    .check "Die bezeichnete Empfangsperson ist selbst Vermieter" !h.receivedBy.isEmpty
  else
    let missing := gap physicalReturnSource
      "Empfangsbefugnis gerade dieser Person für den Vermieter bei dieser Übergabe derselben Mietsache"
    match h.receiptAuthority with
    | some a =>
      if a.lease == h.lease && a.formedAt == h.formedAt && a.recipient == h.receivedBy &&
          a.recoveryEvent == h.actualRecovery.event.name && a.receivedAt == h.actualRecovery.event.atTime then
        fact physicalReturnSource "Die bezeichnete Person ist bei dieser Rückgabe zum Empfang für den Vermieter befugt"
          a.authorizedForThisRecovery
      else missing
    | none => missing

def RecoveryOfPossession.qualifies (h : RecoveryOfPossession) (c : Claim) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  c.landlordKind l asOf,
  .check "Rückerhalt betrifft dieselbe Mietsache und denselben Vermieter in diesem Mietverhältnis"
    (h.lease == c.ref.lease && h.formedAt == c.ref.formationAt && !h.receivedBy.isEmpty &&
      l.formation.atTime ≤ h.actualRecovery.event.atTime),
  h.actualRecovery.verifiedThrough asOf physicalReturnSource "Tatsächlicher Rückerhalt der Mietsache",
  h.recipientQualified,
  fact physicalReturnSource "Die bezeichnete Übergabe vermittelt den Besitzrückerhalt dieser Mietsache im maßgeblichen Rechtssinn"
    h.legalRecoveryOfPossessionForThisThing,
  fact physicalReturnSource "Dieser Rückerhalt ist der erste rechtlich maßgebliche im hier geprüften Umfang"
    h.firstReturnInThisClaimScope]

inductive EndDayBasis where
  | afterLegalLastDay (day : Deadlines.Date) (endsAtTheCloseOfThisDay : Evidence)
  | beginsAtMidnight (legallyDayStart : Evidence)
  | terminationEvent (legalEventAnchor : Evidence)
  | unknown | disputed
  deriving Repr

structure OriginalClock where
  id : String
  day : Deadlines.Date
  basis : Deadlines.StartBasis
  deriving Repr

def tenantClockBasis (e : LeaseEnding) (basis : EndDayBasis) : Option OriginalClock :=
  let id := e.exclusiveEnd.event.name
  match basis with
  | .afterLegalLastDay last _ => some ⟨id,last,.event⟩
  | .beginsAtMidnight _ => some ⟨id,e.exclusiveEnd.civil.day,.dayStart⟩
  | .terminationEvent _ => some ⟨id,e.exclusiveEnd.civil.day,.event⟩
  | _ => none

def tenantClockVerified (e : LeaseEnding) (basis : EndDayBasis) (c : Claim) (l : LeaseContext) (asOf : Tick) : Guard :=
  let source := c.kind.source
  .all [c.tenantKind l asOf,e.final l asOf source,
    match basis with
    | .afterLegalLastDay last verified => .all [
      .check "Ablauf des rechtlich maßgeblichen letzten Tages entspricht der gespeicherten ersten Zeitmarke nach Beendigung"
        (e.exclusiveEnd.civil.second.val == 0 && last.addDays 1 == e.exclusiveEnd.civil.day),
      fact source "Ende der Mietzeit ist für diese Frist als Ablauf des bezeichneten letzten Tages rechtlich bestimmt" verified]
    | .beginsAtMidnight verified => .all [
      .check "Rechtlich einschlägiger Tagesbeginn liegt am gespeicherten Ende der Mietzeit" (e.exclusiveEnd.civil.second.val == 0),
      fact source "Beginn des Kalendertags ist für die Einordnung nach § 187 Absatz 2 rechtlich maßgeblich" verified]
    | .terminationEvent verified =>
      fact source "Festgestelltes Beendigungsereignis ist für den Fristbeginn im Sinne des § 187 Absatz 1 rechtlich maßgeblich" verified
    | .unknown => gap source "Welcher Kalenderzeitpunkt für die Frist nach Beendigung rechtlich maßgeblich ist"
    | .disputed => fact source "Kalendarischer Ansatz des rechtlich maßgeblichen Mietendes ist streitig" .disputed]

inductive CalendarTreatment where
  | workingDayShift (place : String) (holidays : Deadlines.Holidays) (legalApplicationProved : Evidence)
  | noWorkingDayShift (legallyRuledOut : Evidence)
  | unknown | disputed
  deriving Repr

def CalendarTreatment.purpose : CalendarTreatment → Deadlines.Purpose
  | .workingDayShift place .. => .declaration (some place)
  | .noWorkingDayShift _ => .other
  | .unknown => .unknown
  | .disputed => .disputed

def CalendarTreatment.confirmed (k : CalendarTreatment) (source : String) : Guard := match k with
  | .workingDayShift place _ verified => .all [
    .check "Rechtlich einschlägiger Ort für die Werktagprüfung ist bezeichnet" !place.isEmpty,
    fact source "Die Werktagverschiebung ist auf die konkret geprüfte Verjährungsfrist rechtlich anwendbar" verified]
  | .noWorkingDayShift verified => fact source "Eine Werktagverschiebung ist für diese konkrete Prüfberechnung rechtlich ausgeschlossen" verified
  | .unknown => gap source "Rechtliche Geltung und örtliche Voraussetzungen der Werktagverschiebung"
  | .disputed => fact source "Geltung der Werktagverschiebung ist streitig" .disputed

def OriginalClock.firstLate (a : OriginalClock) (k : CalendarTreatment) : Option Tick :=
  let holidays := match k with | .workingDayShift _ days _ => days | _ => []
  (Deadlines.evaluate .statute (.period a.day a.basis (.months 6) k.purpose) holidays).firstAfter?.bind startOfDayTick

inductive Modifications where
  | regular (noEffectiveExtensionByGeneralLimitationLaw : Evidence)
  | legallyAdjusted (originalAnchor : String) (ordinaryBoundary : Tick) (newBoundary : Datum Tick)
      (legalBasis : String) (legallyDeterminedIncludingAllModifications : Evidence)
  | unknown | disputed
  deriving Repr

structure ClockReview where
  claim : ClaimRef
  assessedAt : Tick
  calendar : CalendarTreatment := .unknown
  adjustments : Modifications := .unknown
  deriving Repr

def ClockReview.applies (c : ClockReview) (claim : Claim) (atTime : Tick) (source : String) : Guard :=
  if c.claim == claim.ref && c.assessedAt == atTime then .top
  else gap source "Fristprüfung und mögliche allgemeine Verjährungsänderungen betreffen genau diesen Anspruch und denselben Bewertungstag"

def ClockReview.boundary (c : ClockReview) (clock : OriginalClock) : Option Tick :=
  match c.adjustments with
  | .regular _ => clock.firstLate c.calendar
  | .legallyAdjusted _ _ actual _ _ => actual.value?
  | _ => none

def ClockReview.cutoffDefined (c : ClockReview) (clock : OriginalClock) (source : String) : Guard := .all [
  c.calendar.confirmed source,
  match clock.firstLate c.calendar with
  | none => gap source "Sechsmonatiger kalendarischer Ablauf einschließlich maßgeblicher Orts- und Feiertagslage"
  | some legalBase =>
    match c.adjustments with
    | .regular confirmed => fact source "Keine für diesen Anspruch wirksame Hemmung, Ablaufhemmung, kein Neubeginn und keine sonstige erfasste Verlängerung"
        confirmed
    | .legallyAdjusted original ordinary new basis confirmed => .all [
      .check "Geänderte Verjährungsgrenze ist demselben Fristanker und der konkret berechneten ursprünglichen Frist zugeordnet"
        (original == clock.id && ordinary == legalBase && !basis.isEmpty),
      fact source "Nach den für diesen Anspruch einschlägigen Verjährungsänderungen ist die Grenze rechtlich belegt" confirmed,
      new.checked "Mögliche geänderte Verjährungsgrenze" [source] fun time =>
        .check "Die rechtlich erfasste Verlängerung verlegt die ursprüngliche Grenze nicht zurück" (legalBase ≤ time)]
    | .unknown => gap source "Einschlägige allgemeine Änderungen des Verjährungslaufs für diesen Anspruch"
    | .disputed => fact source "Wirkung von möglichen allgemeinen Verjährungsänderungen dieses Anspruchs ist streitig" .disputed]

def ClockReview.elapsed (c : ClockReview) (claim : Claim) (atTime : Tick) (clock : OriginalClock) (source : String) : Guard := .all [
  c.applies claim atTime source,
  (match clock.firstLate (.noWorkingDayShift .yes) with
   | some earliest => .check "Der frühestmögliche kalendarische Ablauf im Sechsmonatsweg ist erreicht" (earliest ≤ atTime)
   | none => gap source "Kalendarischer Mindestablauf dieser Verjährungsfrist"),
  c.cutoffDefined clock source,
  match c.boundary clock with
  | some first => .check s!"Rechtlich festgestellte Verjährungsgrenze {first} ist am Bewertungstag erreicht" (first ≤ atTime)
  | none => gap source "Tatsächlicher kalendarischer Ablauf der Verjährung dieses einzelnen Anspruchs"]

structure UnderlyingReturnClaim where
  damagesClaim : ClaimRef
  returnClaim : String
  landlord : String
  tenant : String
  assessedAt : Tick
  limitationReached : Evidence := .unknown
  limitationAt : Datum Tick := .unknown
  deriving Repr

def UnderlyingReturnClaim.alsoBars (b : UnderlyingReturnClaim) (c : Claim) (l : LeaseContext) (asOf : Tick) : Guard := .all [
  c.landlordKind l asOf,
  (if b.damagesClaim == c.ref && b.landlord == l.key.landlord && b.tenant == l.key.tenant && b.assessedAt == asOf &&
      !b.returnClaim.isEmpty && b.returnClaim != c.ref.claim then .top
   else gap returnClaimSource "Der verjährte Rückgabeanspruch muss denselben Mietvertrag, seine Parteien und dieselbe Mietsache betreffen"),
  fact returnClaimSource "Der konkret bezeichnete Anspruch des Vermieters auf Rückgabe dieser Mietsache ist verjährt"
    b.limitationReached,
  b.limitationAt.checked "Eigenständig rechtlich bestimmter Verjährungszeitpunkt des Rückgabeanspruchs" [returnClaimSource] fun t =>
    .check "Verjährung dieses Rückgabeanspruchs ist am Bewertungszeitpunkt bereits eingetreten" (l.formation.atTime ≤ t && t ≤ asOf)]

structure Facts where
  lease : LeaseContext
  claim : Claim
  asOf : Tick
  physicalReturn : Record RecoveryOfPossession := {}
  ending : Option LeaseEnding := none
  endDayBasis : EndDayBasis := .unknown
  clock : ClockReview
  returnClaim : Option UnderlyingReturnClaim := none
  deriving Repr

def Facts.physicalAnchor (r : Facts) : Guard := .all [r.claim.landlordKind r.lease r.asOf,
  r.physicalReturn.guard "Erster einschlägiger Rückerhalt der Mietsache" [physicalReturnSource]
    (·.qualifies r.claim r.lease r.asOf)]

def Facts.originalClock (r : Facts) : Option OriginalClock := match r.claim.kind with
  | .landlordDeterioration _ => r.physicalReturn.selected.map fun recovered =>
      ⟨recovered.actualRecovery.event.name,recovered.actualRecovery.civil.day,.event⟩
  | .tenantExpense _ | .tenantPermissionToRemove _ => r.ending.bind (tenantClockBasis · r.endDayBasis)
  | _ => none

def Facts.anchorLegal (r : Facts) : Guard := match r.claim.kind with
  | .landlordDeterioration _ => r.physicalAnchor
  | .tenantExpense _ | .tenantPermissionToRemove _ =>
    match r.ending with
    | some ending => tenantClockVerified ending r.endDayBasis r.claim r.lease r.asOf
    | none => gap r.claim.kind.source "Tatsächlich und endgültig festgestelltes Ende des Mietverhältnisses"
  | .other verified => fact r.claim.kind.source "Der bezeichnete Anspruch fällt in einen der gesetzlich bezeichneten Verjährungstatbestände"
      (absentEvidence verified)
  | .unknown => gap r.claim.kind.source "Rechtsgrund und gesetzliche Fallgruppe dieses Anspruchs"
  | .disputed => fact r.claim.kind.source "Rechtsgrund und gesetzliche Fallgruppe dieses Anspruchs sind streitig" .disputed

def Facts.bySixMonths (r : Facts) : Guard :=
  let anchor := r.anchorLegal
  if anchor.established then
    .all [anchor,
      match r.originalClock with
      | some clock => r.clock.elapsed r.claim r.asOf clock r.claim.kind.source
      | none => gap r.claim.kind.source "Der konkrete gesetzliche Fristbeginn dieses Anspruchs ist noch zu bestimmen"]
  else anchor

def Facts.byReturnClaim (r : Facts) : Guard := .all [r.claim.landlordKind r.lease r.asOf,
  match r.returnClaim with
  | some linked => linked.alsoBars r.claim r.lease r.asOf
  | none => gap returnClaimSource "Verjährungsstand des genau zugeordneten Rückgabeanspruchs des Vermieters"]

def Facts.barred (r : Facts) : Guard := .any [r.bySixMonths,r.byReturnClaim]

private def grade (g : Guard) : Evidence :=
  if g.established then .yes else if g.established false then .no
  else if g.gaps.any (·.evidence == .disputed) then .disputed else .unknown

def Facts.performanceRefusal (r : Facts) : Branch String :=
  let b := (LimitationEffects.refusalRule ⟨r.claim.ref.claim,grade r.barred⟩).map LimitationEffects.Effect.text
  {b with
    sources := (r.claim.kind.source :: returnClaimSource :: b.sources).eraseDups
    eventAt := if b.supported then some r.asOf else none}

def Facts.findings (r : Facts) : List (Branch String) :=
  let subject := r.lease.key.subject ++ " · " ++ r.claim.ref.claim
  let reference := r.claim.kind.source
  let basis := match r.claim.kind with
    | .landlordDeterioration _ => [physicalReturnSource]
    | _ => [reference]
  let actualStart := match r.claim.kind with
    | .landlordDeterioration _ => r.physicalReturn.selected.map (·.actualRecovery.event.atTime)
    | _ => r.ending.map (·.exclusiveEnd.event.atTime)
  [emit "548-exact-legal-event-for-six-month-limitation" basis subject
      "Der gesetzliche Auslöser der Sechsmonatsfrist ist für genau diesen Anspruch belegt."
      r.anchorLegal actualStart,
   emit "548-six-month-limitation-has-elapsed" ([reference,Deadlines.monthsSource] ++ basis).eraseDups subject
      "Die rechtlich bestimmte Verjährungsgrenze im Sechsmonatsweg ist für genau diesen Anspruch erreicht."
      r.bySixMonths (r.originalClock.bind r.clock.boundary),
   emit "548-limitation-of-return-claim-also-bars-linked-damage-claim" [returnClaimSource] subject
      "Mit der Verjährung des zugeordneten Rückgabeanspruchs ist der geprüfte Ersatzanspruch des Vermieters ebenfalls verjährt."
      r.byReturnClaim (r.returnClaim.bind (·.limitationAt.value?)),
   r.performanceRefusal]

theorem provedCoLimitationSufficesAlongsideTheSixMonthRoute (r : Facts)
    (coLimitation : r.byReturnClaim.established = true) : r.barred.established = true := by
  simp [Facts.barred,Guard.any,Guard.established,coLimitation]

namespace Examples

open Std.Time
open AvoidanceGrounds (Moment)

private def stamp (label : String) (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal)
    (second : Fin 86400 := 0) : CivilOccurrence :=
  let civil : Moment := ⟨PlainDate.ofYearMonthDayClip y m d,second⟩
  ⟨⟨label,civil.tick?.getD 0,.yes⟩,civil⟩
private def t (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (second : Fin 86400 := 0) :=
  (stamp "Datum" y m d second).event.atTime
private def key : LeaseRef := ⟨"Vertrag über Villa P", "Villa P", "Vermieterin Elif", "Mieter Kasimir"⟩
private def lease : LeaseContext := ⟨key,(stamp "Vertrag geschlossen" 2027 7 5).event,
  ⟨t 2027 7 7,some (t 2028 4 1),t 2034 1 3,.yes⟩,t 2034 1 3,.residential,.yes,.yes,.yes⟩
private def endDate : LeaseEnding := ⟨⟨key,lease.formation.atTime,"Ende der Frist des Villamietvertrags"⟩,
  stamp "Der April beginnt nach endgültig abgelaufener Mietzeit" 2028 4 1,"Vertraglich bestimmtes Mietende mit Ablauf des März",.yes,.yes⟩
private def damage : Claim := ⟨⟨key,lease.formation.atTime,"Ersatzanspruch wegen Wasserschaden",key.landlord,key.tenant,"Villa P und Wasserschaden"⟩,
  .landlordDeterioration .yes,.yes⟩
private def expense : Claim := ⟨⟨key,lease.formation.atTime,"Aufwendung A12",key.tenant,key.landlord,"Kosten zur Bewahrung der Villa"⟩,
  .tenantExpense .yes,.yes⟩
private def removal : Claim := ⟨⟨key,lease.formation.atTime,"Gestattung Abtrennung H12",key.tenant,key.landlord,"Vom Mieter installierte Türsprechanlage"⟩,
  .tenantPermissionToRemove .yes,.yes⟩
private def recovered : RecoveryOfPossession := ⟨key,lease.formation.atTime,key.landlord,
  stamp "Vermieterin erlangt Mietsache zur Prüfung zurück" 2027 8 31 43200,.yes,.yes,none⟩
private def calendar : CalendarTreatment := .workingDayShift "Beispielgemeinde" [
  ⟨(stamp "Dienstag" 2028 2 29).civil.day,"Beispielgemeinde",.no⟩,
  ⟨(stamp "Montag" 2028 10 2).civil.day,"Beispielgemeinde",.no⟩] .yes
private def leaseReturnEndDay : EndDayBasis := .afterLegalLastDay (stamp "Letzter Kalendertag" 2028 3 31).civil.day .yes
private def landlordView : Facts := {
  lease, claim := damage, asOf := t 2028 3 1, physicalReturn := ⟨some recovered,.yes⟩
  clock := ⟨damage.ref,t 2028 3 1,calendar,.regular .yes⟩ }
private def landlordWithRecovery (receipt : RecoveryOfPossession) : Facts :=
  {landlordView with physicalReturn := ⟨some receipt,.yes⟩}
private def neighborReceipt : RecoveryOfPossession := {recovered with
  receivedBy := "Nachbar Toni",
  actualRecovery := stamp "Toni übernimmt die Räume" 2027 8 31 43200}
private def authority : RecoveryReceiptAuthority := ⟨key,lease.formation.atTime,neighborReceipt.receivedBy,
  neighborReceipt.actualRecovery.event.name,neighborReceipt.actualRecovery.event.atTime,.yes⟩
private def authorizedReceipt : RecoveryOfPossession := {neighborReceipt with receiptAuthority := some authority}
private def foreignReceiptProof : RecoveryOfPossession := {neighborReceipt with
  receiptAuthority := some {authority with lease := {key with landlord := "Andere Vermieterin"}}}
private def laterCandidate : RecoveryOfPossession := {recovered with
  actualRecovery := stamp "Erfasste spätere Übergabe der Villa" 2027 10 5 43200,
  firstReturnInThisClaimScope := .unknown}
private def firstReturnOpen : Facts := {landlordWithRecovery laterCandidate with
  clock := {landlordView.clock with calendar := .noWorkingDayShift .yes}}
private def tenantView (c : Claim := expense) : Facts := {
  lease, claim := c, asOf := t 2028 10 3, physicalReturn := ⟨some recovered,.yes⟩
  ending := some endDate, endDayBasis := leaseReturnEndDay
  clock := ⟨c.ref,t 2028 10 3,calendar,.regular .yes⟩ }
private def viewAt (facts : Facts) (atTime : Tick) : Facts :=
  {facts with asOf := atTime, clock := {facts.clock with assessedAt := atTime}}
private def pendingModifications : Facts :=
  let changes := Modifications.legallyAdjusted recovered.actualRecovery.event.name (t 2028 3 1)
    (.found (t 2028 5 3)) "geprüfte Verhandlungshemmung der konkreten Wasserersatzforderung" .yes
  {landlordView with clock := {landlordView.clock with adjustments := changes}}
private def linkedLateReturn : UnderlyingReturnClaim := ⟨damage.ref,"Konkret geprüfter Anspruch auf Rückgabe der Villa P",
  key.landlord,key.tenant,t 2033 1 2,.yes,.found (t 2032 1 2)⟩
private def coView : Facts := {viewAt landlordView (t 2033 1 2) with physicalReturn := ⟨none,.yes⟩,returnClaim := some linkedLateReturn}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

theorem landlordClockUsesPhysicalRecoveryEvenBeforeTheLeaseEnds :
    landlordView.anchorLegal.established = true ∧
    (landlordView.originalClock.bind landlordView.clock.boundary) = some (t 2028 3 1) ∧
    (viewAt landlordView (t 2028 2 29 86399)).bySixMonths.established false = true ∧
    landlordView.bySixMonths.established = true ∧ landlordView.performanceRefusal.supported = true := by decide

theorem recipientMustBeLandlordOrSpecificallyAuthorizedOnRecovery :
    let missing := landlordWithRecovery neighborReceipt
    let assigned := landlordWithRecovery authorizedReceipt
    let wrongLandlord := landlordWithRecovery foreignReceiptProof
    let wrongEvent := landlordWithRecovery {neighborReceipt with
      receiptAuthority := some {authority with recoveryEvent := "Unabhängige Übergabe am selben Tag"}}
    let wrongTime := landlordWithRecovery {neighborReceipt with
      receiptAuthority := some {authority with receivedAt := authority.receivedAt + 1}}
    let denied := landlordWithRecovery {neighborReceipt with
      receiptAuthority := some {authority with authorizedForThisRecovery := .no}}
    landlordView.physicalAnchor.established = true ∧
    openGuard missing.physicalAnchor = true ∧ openGuard missing.bySixMonths = true ∧
    assigned.physicalAnchor.established = true ∧ assigned.bySixMonths.established = true ∧
    openGuard wrongLandlord.bySixMonths = true ∧ openGuard wrongEvent.bySixMonths = true ∧
    openGuard wrongTime.bySixMonths = true ∧ denied.bySixMonths.established false = true := by decide

theorem unqualifiedFirstRecoveryDoesNotDecideTheSixMonthClock :
    let afterCandidateLimit := viewAt firstReturnOpen (t 2028 4 6)
    let qualified := {firstReturnOpen with physicalReturn :=
      ⟨some {laterCandidate with firstReturnInThisClaimScope := .yes},.yes⟩}
    openGuard firstReturnOpen.physicalAnchor = true ∧
    (firstReturnOpen.originalClock.bind firstReturnOpen.clock.boundary) = some (t 2028 4 6) ∧
    openGuard firstReturnOpen.bySixMonths = true ∧
    openGuard afterCandidateLimit.bySixMonths = true ∧
    qualified.bySixMonths.established false = true ∧
    (viewAt qualified (t 2028 4 6)).bySixMonths.established = true := by decide

theorem tenantClockUsesTheEndAndItsLegalCalendarDayForBothClaims :
    let reimbursement := tenantView expense
    let removalCase := tenantView removal
    (reimbursement.originalClock.bind reimbursement.clock.boundary) = some (t 2028 10 3) ∧
    (viewAt reimbursement (t 2028 10 2 86399)).bySixMonths.established false = true ∧
    reimbursement.bySixMonths.established = true ∧ removalCase.bySixMonths.established = true ∧
    (viewAt reimbursement (t 2028 3 1)).bySixMonths.established false = true ∧
    openGuard ({reimbursement with ending := none} : Facts).bySixMonths = true := by decide

theorem modificationIsBoundToTheParticularClaimAndOriginalClock :
    (viewAt pendingModifications (t 2028 5 2)).bySixMonths.established false = true ∧
    (viewAt pendingModifications (t 2028 5 3)).bySixMonths.established = true ∧
    openGuard ({landlordView with clock := {landlordView.clock with adjustments := .unknown}} : Facts).bySixMonths = true ∧
    openGuard ({landlordView with clock := {landlordView.clock with claim := expense.ref}} : Facts).bySixMonths = true := by decide

theorem expiryOfReturnClaimIsAnIndependentAccuracyCheckedPath :
    coView.bySixMonths.established false = true ∧ coView.byReturnClaim.established = true ∧
    coView.performanceRefusal.supported = true ∧
    openGuard ({coView with returnClaim := some {linkedLateReturn with damagesClaim := {damage.ref with claim := "Anderer Anspruch"}}} : Facts).barred = true ∧
    (({tenantView expense with returnClaim := some linkedLateReturn} : Facts).byReturnClaim).established false = true := by decide

private def demo (id description : String) (r : Facts) : PackageCase :=
  ⟨"LV-" ++ id,description,r.findings,some r.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "VERMIETER-RUECKERHALT-VOR-MIETENDE" "Elif erhält die Villa am 31. August 2027 im rechtlich maßgeblichen Sinn zurück. Das Mietverhältnis endet erst später. Beim Ersatzanspruch wegen Verschlechterung ist der kalendarisch festgestellte Zeitraum am 1. März 2028 abgelaufen." landlordView,
  demo "VERMIETER-LETZTE-SEKUNDE-SCHALTTAG" "Vor Mitternacht am 29. Februar 2028 ist die aus dem Rückerhalt am 31. August folgende Sechsmonatsfrist noch nicht abgelaufen." (viewAt landlordView (t 2028 2 29 86399)),
  demo "VERMIETER-NUR-MIETENDE-RUECKERHALT-OFFEN" "Das Mietende steht fest. Ob die Vermieterin die Mietsache tatsächlich rechtlich zurückerhalten hat, bleibt für den Sechsmonatsweg offen." {viewAt landlordView (t 2028 10 3) with ending := some endDate,physicalReturn := {}},
  demo "VERMIETER-RUECKERHALT-NACHBAR-OFFEN" "Toni übernimmt die Villa. Seine Befugnis zum Empfang für Elif bei dieser Rückgabe bleibt offen." (landlordWithRecovery neighborReceipt),
  demo "VERMIETER-RUECKERHALT-BELEGTER-EMPFANG" "Toni ist am Zeitpunkt derselben Rückgabe für Elif zum Empfang der Villa befugt. Die Befugnis und der erste maßgebliche Rückerhalt sind belegt." (landlordWithRecovery authorizedReceipt),
  demo "VERMIETER-RUECKERHALT-FREMDE-EMPFANGSAKTE" "Tonis Empfangsbefugnis betrifft eine andere Vermieterin. Die Empfangsbefugnis für Elif bleibt offen." (landlordWithRecovery foreignReceiptProof),
  demo "VERMIETER-ERSTER-RUECKERHALT-VOR-KANDIDATENGRENZE-OFFEN" "Eine Übergabe am 5. Oktober liegt fest. Ob sie der erste rechtlich maßgebliche Rückerhalt war, bleibt am 1. März offen." firstReturnOpen,
  demo "VERMIETER-ERSTER-RUECKERHALT-AN-KANDIDATENGRENZE-OFFEN" "Für dieselbe Übergabe beginnt am 6. April der erste Tag nach dem bedingt berechneten Fristende. Der erste rechtlich maßgebliche Rückerhalt bleibt offen." (viewAt firstReturnOpen (t 2028 4 6)),
  demo "VERMIETER-HEMMUNGSBEFUND-VOR-NEUEM-ABLAUF" "Ein konkret zugeordnetes rechtlich beurteiltes Hemmungsereignis hat die Verjährungsgrenze auf den 3. Mai verschoben. Am 2. Mai ist sie noch nicht erreicht." (viewAt pendingModifications (t 2028 5 2)),
  demo "VERMIETER-HEMMUNGSBEFUND-NEUER-ABLAUF" "Die konkret belegte neue Verjährungsgrenze derselben Ersatzforderung ist am 3. Mai erreicht." (viewAt pendingModifications (t 2028 5 3)),
  demo "VERMIETER-HEMMUNGSBEFUND-OFFEN" "Der reguläre Rückerhaltsanker und die Kalenderwirkung sind belegt. Eine mögliche Hemmung für genau diesen Anspruch bleibt offen." {landlordView with
    clock := {landlordView.clock with adjustments := .unknown}},
  demo "VERMIETER-MITVERJAEHRUNG-RUECKGABEANSPRUCH" "Ein einschlägiger Rückerhalt ist ausdrücklich nicht festgestellt. Die Beurteilung des konkreten Rückgabeanspruchs derselben Vermieterin gegen denselben Mieter belegt bereits Verjährung." coView,
  demo "VERMIETER-MITVERJAEHRUNG-FREMDER-ANSPRUCH" "Der vorhandene Befund über die Verjährung einer Rückgabeforderung ist einem anderen Ersatzanspruch zugeordnet. Für den konkret geprüften Schaden bleibt die Mitverjährung offen." {coView with
    returnClaim := some {linkedLateReturn with damagesClaim := {damage.ref with claim := "Anderer Anspruch"}}},
  demo "MIETER-AUFWENDUNGSERSATZ-ABLAUF" "Beim Aufwendungsersatz des Mieters ist das rechtliche Ende mit Ablauf des März entscheidend. Der 30. September ist Sonnabend. Die rechtlich belegte Frist läuft zum Ende des 2. Oktober ab." (tenantView expense),
  demo "MIETER-GESTATTUNG-WEGNAHME-ABLAUF" "Die gesetzliche Frist für den bezeichneten Anspruch des Mieters auf Gestattung der Wegnahme knüpft an dasselbe rechtliche Mietende an." (tenantView removal),
  demo "MIETER-GESTATTUNG-NOCH-VOR-ABLAUF" "Am 2. Oktober vor Mitternacht ist die rechtlich verschobene Frist für die Gestattung der Wegnahme nicht abgelaufen." (viewAt (tenantView removal) (t 2028 10 2 86399)),
  demo "MIETER-FORTSETZUNG-OFFEN" "Die Villa wurde bereits tatsächlich zurückerhalten. Die rechtliche Wirkung einer möglichen Vertragsfortsetzung auf das Mietende ist noch offen." {tenantView expense with ending := some {endDate with definitiveAfterConsideringContinuation := .unknown}},
  demo "MIETER-FEIERTAGE-OFFEN" "Das bisherige Mietende und der Sonnabend als kalendarischer Anfangsbefund für die Verschiebung sind belegt. Für den nächsten in Betracht kommenden Werktag ist die Feiertagslage noch offen." {tenantView expense with clock :=
    { (tenantView expense).clock with calendar := .workingDayShift "Beispielgemeinde" [] .yes}} ]

end Examples

def package : Package where
  id := "lease-recovery-limitation"
  title := "Verjährung der mietrechtlichen Ersatz- und Gestattungsansprüche"
  cases := Examples.cases

end GermanLegalLean.BGB.LeaseRecoveryLimitation
