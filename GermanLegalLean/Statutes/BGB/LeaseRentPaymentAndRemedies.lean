import GermanLegalLean.Statutes.BGB.LeaseOperatingStatements
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Form
import GermanLegalLean.Statutes.BGB.SetOff
import GermanLegalLean.Statutes.BGB.RetentionAndEnforcement

namespace GermanLegalLean.BGB.LeaseRentPaymentAndRemedies

open LeaseOperatingCosts (fact gap residentialContract observed)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseTermEndAndRenewal (CivilOccurrence startOfDayTick)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open LeaseNoticeEvidence (Access)

abbrev paymentSource := "bgb.556b.1.1.rent-by-third-working-day-of-the-period"
abbrev counterclaimSource := "bgb.556b.2.1.specified-tenant-counterclaims"
abbrev setoffSource := "bgb.556b.2.1.setoff-despite-contractual-restriction"
abbrev retentionSource := "bgb.556b.2.1.retention-despite-contractual-restriction"
abbrev noticeSource := "bgb.556b.2.1.intent-notice-in-text-form-one-month-before-due-date"
abbrev adverseSource := "bgb.556b.2.2.adverse-departure-is-ineffective"

private def emit (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"556b-" ++ id, refs, subject, outcome, guard, if guard.established then time else none⟩

structure RentRef where
  lease : LeaseRef
  period : String
  claim : String
  deriving Repr, BEq

def RentRef.label (r : RentRef) : String := r.lease.subject ++ " · " ++ r.period ++ " · " ++ r.claim

structure RentPeriod where
  ref : RentRef
  lease : LeaseContext
  startDay : Deadlines.Date
  afterLastDay : Deadlines.Date
  evaluatedAt : Tick
  legallyRelevantRentMeasurePeriod : Evidence := .unknown
  legallyOwedRentOfThisPeriod : Evidence := .unknown
  pinnedDefaultPaymentTimeApplies : Evidence := .unknown
  deriving Repr

def RentPeriod.scope (r : RentPeriod) (src : String) : Guard :=
  if r.ref.lease != r.lease.key || r.ref.claim.isEmpty || r.ref.period.isEmpty then
    gap src "Genau diesem Wohnraummietvertrag zugeordnete Mietforderung und Bemessungszeitabschnitt"
  else .all [residentialContract r.lease r.evaluatedAt src,
    .check "Rechtlich einschlägiger Beginn und exklusive Grenze bilden einen Zeitabschnitt"
      (compare r.startDay r.afterLastDay == .lt),
    fact src "Die Miete wird nach genau diesem Zeitabschnitt bemessen" r.legallyRelevantRentMeasurePeriod,
    fact src "Die zugeordnete Mietforderung besteht im rechtlich geprüften Umfang" r.legallyOwedRentOfThisPeriod]

structure RentDayAssessment where
  day : Deadlines.Date
  isWorkingDayForThisPaymentRule : Evidence
  deriving Repr

structure RentCalendar where
  period : RentRef
  place : String
  countingAssumption : String
  legallyProperCountingContext : Evidence := .unknown
  calendarDays : List RentDayAssessment
  maxExaminedDays : Nat := 15
  deriving Repr

def RentCalendar.dayStatus (c : RentCalendar) (day : Deadlines.Date) : Evidence :=
  let assessments := (c.calendarDays.filter (fun entry => compare entry.day day == .eq)).map (·.isWorkingDayForThisPaymentRule)
  if assessments.contains .disputed || (assessments.contains .yes && assessments.contains .no) then .disputed
  else if assessments.contains .yes then .yes else if assessments.contains .no then .no else .unknown

inductive RentDaySearch where
  | found (thirdDay : Deadlines.Date)
  | undetermined (day : Deadlines.Date) (evidence : Evidence)
  | exhausted
  deriving Repr

def RentCalendar.from (c : RentCalendar) (day limit : Deadlines.Date) (alreadyCounted : Nat) : Nat → RentDaySearch
  | 0 => .exhausted
  | fuel + 1 =>
    if compare day limit != .lt then .exhausted else
      match c.dayStatus day with
      | .yes => if alreadyCounted == 2 then .found day else c.from (day.addDays 1) limit (alreadyCounted + 1) fuel
      | .no => c.from (day.addDays 1) limit alreadyCounted fuel
      | e => .undetermined day e

def RentCalendar.scope (c : RentCalendar) (r : RentPeriod) : Guard :=
  let src := paymentSource
  if c.period != r.ref || c.place.isEmpty || c.countingAssumption.isEmpty then
    gap src "Rechtlich maßgeblicher Ort und Werktagsbeurteilung für die bezeichnete Miete"
  else .all [r.scope src,
    fact src "Diese kalendarische Werktagsbeurteilung ist für die konkrete Mietzahlung maßgeblich" c.legallyProperCountingContext,
    fact src "Die gesetzliche Zahlungszeit gilt im konkret bezeichneten Rahmen" r.pinnedDefaultPaymentTimeApplies]

def RentCalendar.thirdWorkingDay (c : RentCalendar) (r : RentPeriod) : Option Deadlines.Date :=
  if !(c.scope r).established then none else
    match c.from r.startDay r.afterLastDay 0 c.maxExaminedDays with
    | .found day => some day
    | _ => none

def RentCalendar.dueWindow (c : RentCalendar) (r : RentPeriod) : Guard :=
  let src := paymentSource
  .all [c.scope r,match c.from r.startDay r.afterLastDay 0 c.maxExaminedDays with
    | .found date => .check "Die vollständige Zahlungsfrist und ihr dritter Werktag sind kalendarisch zugeordnet"
        ((startOfDayTick (date.addDays 1)).isSome && (startOfDayTick r.startDay).isSome)
    | .undetermined date evidence => fact src s!"Werktagsbeurteilung für {Deadlines.dateText date}" evidence
    | .exhausted => gap src "Dritter Werktag liegt außerhalb des belegten und unterstützten Zeitabschnitts oder Suchbereichs"]

def RentCalendar.firstLateTime (c : RentCalendar) (r : RentPeriod) : Option Tick := do
  let date ← c.thirdWorkingDay r
  startOfDayTick (date.addDays 1)

structure RentPerformance where
  rent : RentRef
  who : String
  paidToward : String
  occurred : CivilOccurrence
  thisIsTheTimelinessEventForTheChosenPaymentMethod : Evidence := .unknown
  legallyAdequatePerformanceForThisRent : Evidence := .unknown
  deriving Repr

def RentPerformance.timely (e : RentPerformance) (r : RentPeriod) (c : RentCalendar) : Guard :=
  let src := paymentSource
  if e.rent != r.ref || e.who != r.lease.key.tenant || e.paidToward != r.lease.key.landlord then
    gap src "Zeitlich einschlägiger Zahlungsvorgang für diese Miete durch und gegenüber den konkret bezeichneten Parteien"
  else .all [c.dueWindow r,
    (match e.occurred.event.established with
     | .yes => e.occurred.verifiedThrough r.evaluatedAt src "Für die Zahlungsart einschlägiger Vorgang ist eingetreten"
     | x => fact src "Für die konkrete Zahlungsart einschlägiger Vorgang ist eingetreten" x),
    fact src "Der ausgewählte Vorgang ist nach Einordnung der Zahlungsart für die Rechtzeitigkeit maßgeblich"
      e.thisIsTheTimelinessEventForTheChosenPaymentMethod,
    fact src "Vorgang gilt rechtlich als ausreichende Leistung gerade für diese bezifferte Miete"
      e.legallyAdequatePerformanceForThisRent,
    (match c.firstLateTime r,e.occurred.event.established with
     | some boundary,.yes => .check "Maßgeblicher Zahlungsvorgang fällt innerhalb der gesetzlichen Höchstfrist"
         (e.occurred.event.atTime < boundary)
     | _,_ => gap src "Maßgeblicher Zahlungsvorgang und kalendarische Fristgrenze")]

def periodicPaymentRules (r : RentPeriod) (c : RentCalendar) (payment : Option RentPerformance) : List (Branch String) :=
  let src := paymentSource
  let subject := r.ref.label
  let result := match c.thirdWorkingDay r with
    | some date => s!"Die Mietzahlung ist zu Beginn des bezeichneten Zeitabschnitts, spätestens mit Ablauf des dritten Werktags am {Deadlines.dateText date}, zu entrichten."
    | none => "Kalenderdatum des dritten Werktags im bezeichneten Zeitabschnitt bleibt offen."
  let performance := match payment with
    | some e => e.timely r c
    | none => gap src "Beurteilung eines tatsächlich eingetretenen, für diese Zahlungsart maßgeblichen Vorgangs"
  [emit "periodic-rent-payment-window" [src] subject result (c.dueWindow r) (startOfDayTick r.startDay),
   emit "the-identified-payment-event-was-timely" [src] subject
      "Der für die Rechtzeitigkeit maßgebliche und dieser Mietforderung zugeordnete Zahlungsvorgang liegt innerhalb der gesetzlichen Höchstfrist."
      performance (payment.map (·.occurred.event.atTime))]

inductive CounterclaimBasis where
  | defectsUnder536a (factId : String) (legallyArisesUnder536a : Evidence)
  | expensesUnder539 (factId : String) (legallyArisesUnder539 : Evidence)
  | undueOverpaidRent (priorPaymentId : String) (legallyArisesFromUnjustEnrichmentForOverpaidRent : Evidence)
  | other | unknown | disputed
  deriving Repr

structure RentCounterclaim where
  rent : RentRef
  claim : CreditorDefault.Performance
  basis : CounterclaimBasis
  assessedAt : Tick
  deriving Repr

def RentCounterclaim.qualifies (c : RentCounterclaim) (r : RentPeriod) : Guard :=
  let src := counterclaimSource
  if c.rent != r.ref || c.assessedAt != r.evaluatedAt || c.claim.creditor != r.lease.key.tenant ||
      c.claim.debtor != r.lease.key.landlord || c.claim.obligation == r.ref.claim then
    gap src "Gegenforderung dieses Mieters gegen diesen Vermieter im exakt zugeordneten Mietzahlungsfall"
  else
    let basis := match c.basis with
      | .defectsUnder536a label e => .all [.check "Der zugeordnete Anspruch aus § 536a ist bezeichnet" !label.isEmpty,
          fact src "Der rechtlich einschlägige Anspruch aus § 536a BGB besteht in diesem Fall" e]
      | .expensesUnder539 label e => .all [.check "Der zugeordnete Anspruch aus § 539 ist bezeichnet" !label.isEmpty,
          fact src "Der rechtlich einschlägige Anspruch aus § 539 BGB besteht in diesem Fall" e]
      | .undueOverpaidRent label e => .all [.check "Die rechtlich betrachtete frühere Mietzahlung ist bezeichnet" !label.isEmpty,
          fact src "Der Anspruch aus ungerechtfertigter Bereicherung beruht gerade auf zu viel gezahlter Miete" e]
      | .other => .bottom
      | .unknown => gap src "Rechtsgrund der genauen Gegenforderung des Mieters"
      | .disputed => fact src "Rechtsgrund der Gegenforderung ist streitig" .disputed
    .all [r.scope src,c.claim.scope,basis]

inductive Remedy where
  | setoff | retention
  deriving Repr, BEq

def Remedy.source : Remedy → String
  | .setoff => setoffSource
  | .retention => retentionSource

structure ContractRestriction where
  rent : RentRef
  counterclaim : String
  term : String
  remedy : Remedy
  assessedAt : Tick
  actuallyRestrictsTheRemedyForTheseClaims : Evidence := .unknown
  deriving Repr

def ContractRestriction.applies (b : ContractRestriction) (r : RentPeriod) (c : RentCounterclaim)
    (remedy : Remedy) : Guard :=
  let src := remedy.source
  if b.rent != r.ref || b.counterclaim != c.claim.obligation || b.term.isEmpty || b.remedy != remedy ||
      b.assessedAt != r.evaluatedAt then
    gap src "Die vertragliche Beschränkung betrifft genau diese Forderungen und genau das beabsichtigte Verteidigungsrecht"
  else fact src "Die bezeichnete Vertragsbestimmung beschränkt im konkreten Fall die Ausübung genau dieses Rechts"
    b.actuallyRestrictsTheRemedyForTheseClaims

structure IntentDeadline where
  rent : RentRef
  rentLegallyDueAt : Tick
  firstTooLateForOneMonthNotice : Tick
  legallyDeterminedRentDueDate : Evidence := .unknown
  firstTooLateLegallyDeterminedForThatDueDate : Evidence := .unknown
  deriving Repr

def IntentDeadline.applies (d : IntentDeadline) (r : RentPeriod) : Guard :=
  let src := noticeSource
  if d.rent != r.ref then gap src "Fälligkeit und Monatsvorlauf für genau diese Mietforderung"
  else .all [fact src "Der für diese Ausnahme rechtlich maßgebliche Fälligkeitstermin der Miete ist festgestellt"
      d.legallyDeterminedRentDueDate,
    fact src "Die erste zu späte Zeitmarke des gesetzlichen Mindestvorlaufs von einem Monat ist genau für diesen Fälligkeitstermin geprüft"
      d.firstTooLateLegallyDeterminedForThatDueDate,
    (if d.legallyDeterminedRentDueDate == .yes && d.firstTooLateLegallyDeterminedForThatDueDate == .yes then
      .check "Grenze für den einmonatigen Vorlauf liegt vor der rechtlichen Fälligkeit"
        (d.firstTooLateForOneMonthNotice < d.rentLegallyDueAt)
     else .top)]

structure RemedyIntent where
  rent : RentRef
  claim : String
  id : String
  sender : String
  addressee : String
  remedy : Remedy
  document : Form.DeclarationFacts
  access : Option Access := none
  legallyAnnouncesThisIntendedRemedyForThisClaim : Evidence := .unknown
  deriving Repr

def RemedyIntent.withReceipt (i : RemedyIntent) (r : RentPeriod) (file : Receipt.Case) : RemedyIntent :=
  {i with access := if file.asOf ≤ r.evaluatedAt then some (.fromReceipt file) else none}

def RemedyIntent.accessAt (i : RemedyIntent) (r : RentPeriod) : Guard × Option Tick :=
  Access.recorded i.access i.id i.addressee r.evaluatedAt noticeSource

def RemedyIntent.qualifies (i : RemedyIntent) (r : RentPeriod) (c : RentCounterclaim) (remedy : Remedy)
    (d : IntentDeadline) : Guard :=
  let src := noticeSource
  if i.rent != r.ref || i.claim != c.claim.obligation || i.id.isEmpty || i.sender != r.lease.key.tenant ||
      i.addressee != r.lease.key.landlord || i.remedy != remedy then
    gap src "Textformanzeige des Mieters gegenüber dem Vermieter für genau diese Forderung und beabsichtigte Rechtsausübung"
  else
    let (access,time) := i.accessAt r
    let atTime := match time with
      | some received =>
        if d.firstTooLateLegallyDeterminedForThatDueDate == .yes then
          .check "Zugang liegt vor der ersten Zeitmarke, die den gebotenen Monatsvorlauf verfehlt"
            (received < d.firstTooLateForOneMonthNotice)
        else gap src "Zeitmarke für den geprüften Monatsvorlauf"
      | none => gap src "Belegter Eingang der einschlägigen Anzeige innerhalb des geprüften Monatsvorlaufs"
    .all [d.applies r,Form.textForm {declarations := .single i.document},
      fact src "Die angesprochene Absicht bezeichnet genau diese Mietforderung, Gegenforderung und beabsichtigte Rechtsausübung"
        i.legallyAnnouncesThisIntendedRemedyForThisClaim,access,atTime]

structure TenantRemedyReview where
  rent : RentPeriod
  counterclaim : RentCounterclaim
  contractualLimit : ContractRestriction
  announced : RemedyIntent
  deadline : IntentDeadline
  deriving Repr

def TenantRemedyReview.mayOverrideContract (v : TenantRemedyReview) (remedy : Remedy) : Guard := .all [
  v.counterclaim.qualifies v.rent,v.contractualLimit.applies v.rent v.counterclaim remedy,
  v.announced.qualifies v.rent v.counterclaim remedy v.deadline]

private def TenantRemedyReview.matchesCertainRentDebt (v : TenantRemedyReview) (p : CreditorDefault.Performance) : Guard :=
  let r := v.rent
  if p.obligation != r.ref.claim || p.debtor != r.lease.key.tenant || p.creditor != r.lease.key.landlord then
    gap counterclaimSource "Eigenständige Prüfung betrifft genau diese Haupt- und Gegenforderung"
  else r.scope counterclaimSource

def TenantRemedyReview.setoffEffect (v : TenantRemedyReview) (f : SetOff.Facts) : Guard :=
  if f.current.claims.active != v.counterclaim.claim || f.current.atTime != v.rent.evaluatedAt then
    gap setoffSource "Allgemeine Aufrechnungsprüfung für dieselbe Gegenforderung und den geprüften Zeitpunkt"
  else .all [v.matchesCertainRentDebt f.current.claims.passive,v.mayOverrideContract .setoff,f.extinction]

def TenantRemedyReview.retentionEffect (v : TenantRemedyReview) (f : RetentionAndEnforcement.Facts) : Guard :=
  if f.counter.key != v.counterclaim.claim || f.case.asOf != v.rent.evaluatedAt then
    gap retentionSource "Allgemeine Zurückbehaltungsprüfung für dieselbe Gegenforderung und den geprüften Zeitpunkt"
  else .all [v.matchesCertainRentDebt f.case.key,v.mayOverrideContract .retention,f.effective]

def TenantRemedyReview.findings (v : TenantRemedyReview) : List (Branch String) :=
  let subject := v.rent.ref.label ++ " · " ++ v.counterclaim.claim.obligation
  let time := some v.rent.evaluatedAt
  [emit "counterclaim-is-in-the-listed-tenant-protection-group" [counterclaimSource] subject
      "Die bezeichnete Gegenforderung gehört zu den in § 556b Abs. 2 Satz 1 genannten Ansprüchen."
      (v.counterclaim.qualifies v.rent) time,
   emit "intent-notice-meets-text-form-and-one-month-lead" [noticeSource] subject
      "Der Mieter hat die konkrete beabsichtigte Rechtsausübung in Textform mit dem gebotenen Monatsvorlauf angezeigt."
      (v.announced.qualifies v.rent v.counterclaim v.announced.remedy v.deadline) (v.announced.accessAt v.rent).2,
   emit "tenant-may-set-off-despite-contractual-limit" [setoffSource,counterclaimSource,noticeSource] subject
      "§ 556b Abs. 2 beseitigt das hier geprüfte vertragliche Hindernis für die Aufrechnung. Weitere Aufrechnungsvoraussetzungen werden eigenständig geprüft."
      (v.mayOverrideContract .setoff) time,
   emit "tenant-may-retain-despite-contractual-limit" [retentionSource,counterclaimSource,noticeSource] subject
      "§ 556b Abs. 2 beseitigt das hier geprüfte vertragliche Hindernis für die Ausübung des Zurückbehaltungsrechts. Weitere Voraussetzungen der Ausübung werden eigenständig geprüft."
      (v.mayOverrideContract .retention) time]

structure AdverseRentTerm where
  lease : LeaseRef
  term : String
  assessedAt : Tick
  actuallyAgreed : Evidence := .unknown
  deviatesFromProtectedRemediesToTenantsDisadvantage : Evidence := .unknown
  deriving Repr

def AdverseRentTerm.ineffectiveness (e : AdverseRentTerm) (l : LeaseContext) (t : Tick) : Branch String :=
  let src := adverseSource
  let fits := if e.lease != l.key || e.assessedAt != t || e.term.isEmpty then
    gap src "Vereinbarung und Mietverhältnis in der bezeichneten Inhaltsprüfung"
  else .all [residentialContract l t src,
    fact src "Die bezeichnete Vereinbarung über die Rechtsausübung des Mieters ist belegt" e.actuallyAgreed,
    fact src "Die Vereinbarung weicht von der Mieterschutzregel des Absatzes 2 zum Nachteil des Mieters ab"
      e.deviatesFromProtectedRemediesToTenantsDisadvantage]
  emit "tenant-adverse-agreement-is-ineffective" [src] (l.key.subject ++ " · " ++ e.term)
    "Die nachteilige Abweichung von § 556b Abs. 2 ist nach Satz 2 unwirksam." fits (some t)

namespace Examples

open AvoidanceGrounds (Moment)

private def day (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal) (date : Std.Time.Day.Ordinal) : Deadlines.Date :=
  Std.Time.PlainDate.ofYearMonthDayClip year month date

private def tick (date : Deadlines.Date) : Tick := (startOfDayTick date).getD 0
private def periodStart := day 2026 8 1
private def possibleLast := day 2026 9 1
private def evaluatedAt := tick (day 2026 8 7)
private def leaseKey : LeaseRef := ⟨"Wohnraummietvertrag V72","Wohnung mit Balkon","Vermieter Tom","Mieterin Ela"⟩
private def formation := tick (day 2025 1 4)
private def lease : LeaseContext :=
  ⟨leaseKey,⟨"Wohnraummietvertrag geschlossen",formation,.yes⟩,
    ⟨formation,none,evaluatedAt,.yes⟩,evaluatedAt,.residential,.yes,.yes,.yes⟩
private def rentRef : RentRef := ⟨leaseKey,"Miete August 2026","Geldforderung August-Miete"⟩
private def august : RentPeriod := ⟨rentRef,lease,periodStart,possibleLast,evaluatedAt,.yes,.yes,.yes⟩

private def paymentDays : List RentDayAssessment := [
  ⟨day 2026 8 1,.no⟩,⟨day 2026 8 2,.no⟩,⟨day 2026 8 3,.yes⟩,⟨day 2026 8 4,.yes⟩,⟨day 2026 8 5,.yes⟩]
private def rentCalendar : RentCalendar :=
  ⟨rentRef,"Potsdam","Fallbezogene Werktagsprüfung ohne Samstag und Sonntag",.yes,paymentDays,10⟩
private def assumedSaturdayCounts : RentCalendar :=
  { rentCalendar with
    countingAssumption := "Künstliches Vergleichsprofil mit Wochensamstag als Werktag"
    calendarDays := ⟨periodStart,.yes⟩ :: paymentDays.drop 1 }
private def uncertainSaturday : RentCalendar := {rentCalendar with calendarDays := paymentDays.drop 1}
private def disputedSaturday : RentCalendar := {rentCalendar with calendarDays := ⟨periodStart,.yes⟩ :: paymentDays}

private def paidOn (date : Deadlines.Date) : RentPerformance :=
  ⟨rentRef,leaseKey.tenant,leaseKey.landlord,⟨⟨"Für diese Zahlungsart rechtlich maßgeblicher Zahlungsvorgang",tick date,.yes⟩,
    (⟨date,0⟩ : Moment)⟩,.yes,.yes⟩

private def passive : CreditorDefault.Performance :=
  ⟨rentRef.claim,"Zahlung der August-Miete","August-Miete in Cent",leaseKey.tenant,leaseKey.landlord⟩
private def active : CreditorDefault.Performance :=
  ⟨"Bezeichnete Gegenforderung C17","Vermieterleistung auf die Gegenforderung","Bezifferter Geldanspruch",leaseKey.landlord,leaseKey.tenant⟩
private def qualifiedClaim : RentCounterclaim := ⟨rentRef,active,.defectsUnder536a "Mangel M1" .yes,evaluatedAt⟩
private def expenses : RentCounterclaim := {qualifiedClaim with basis := .expensesUnder539 "Zugeordnete Aufwendung A4" .yes}
private def overpaid : RentCounterclaim := {qualifiedClaim with basis := .undueOverpaidRent "Belegte Überzahlung vom April" .yes}

private def document : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes }

private def beforeIntent := tick (day 2026 7 3)
private def afterIntent := tick (day 2026 7 4)
private def due := tick (day 2026 8 4)
private def noticeDeadline : IntentDeadline := ⟨rentRef,due,afterIntent,.yes,.yes⟩
private def intentId := "Absichtsanzeige N4"
private def externalIntentAccess (declaration addressee : String) (arrival : Tick) : Access :=
  .assessed ⟨declaration,addressee,⟨tick (day 2026 7 2),arrival,.yes,.yes⟩,.yes⟩
private def qualifiedIntent : RemedyIntent :=
  ⟨rentRef,active.obligation,intentId,leaseKey.tenant,leaseKey.landlord,.setoff,document,
    some (externalIntentAccess intentId leaseKey.landlord beforeIntent),.yes⟩
private def inTimeByVerifiedReceipt : Receipt.Case := {
  id := "Zugang beim Vermieter Z4"
  description := "Verifizierter Empfang der bezeichneten Absichtsanzeige"
  declaration := qualifiedIntent.id
  addressee := leaseKey.landlord
  madeAt := tick (day 2026 7 2)
  asOf := evaluatedAt
  applicableText := .yes
  addressedDeclaration := .yes
  declarationMade := .yes
  inAbsence := .yes
  recipient := .capable
  deliveries := [⟨beforeIntent,.addressee,.declaration,.yes,.unknown,.unknown,.unknown⟩]
  deliveryHistoryClosed := .yes
  countermandHistoryClosed := .yes }

private def limit : ContractRestriction := ⟨rentRef,active.obligation,"Außergewöhnliche Aufrechnungsbeschränkung",.setoff,evaluatedAt,.yes⟩
private def againstTerm : TenantRemedyReview :=
  ⟨august,qualifiedClaim,limit,qualifiedIntent.withReceipt august inTimeByVerifiedReceipt,noticeDeadline⟩
private def forRetention : TenantRemedyReview :=
  { againstTerm with
    counterclaim := expenses
    contractualLimit := {limit with remedy := .retention,term := "Ausschluss der Zurückbehaltung"}
    announced := {againstTerm.announced with remedy := .retention} }
private def lateIntent : TenantRemedyReview :=
  {againstTerm with announced := {qualifiedIntent with access := some (externalIntentAccess intentId leaseKey.landlord afterIntent)}}
private def oralIntent : TenantRemedyReview :=
  {againstTerm with announced := {qualifiedIntent with document := {document with readable := .no}}}
private def foreignIntent : TenantRemedyReview :=
  {againstTerm with announced := qualifiedIntent.withReceipt august {inTimeByVerifiedReceipt with addressee := "Andere Vermieterin"}}
private def foreignExternalIntent : TenantRemedyReview :=
  {againstTerm with announced := {qualifiedIntent with
    access := some (externalIntentAccess "Unabhängige Ansage mit gleichem Adressaten" leaseKey.landlord beforeIntent)}}

private def potentialSetoff : SetOff.Claims := ⟨active,passive⟩
private def actualPosition : SetOff.Position := ⟨potentialSetoff,evaluatedAt,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩
private def declaration : SetOff.Notice :=
  ⟨potentialSetoff,"Gesonderte unbedingte Aufrechnung A6",leaseKey.tenant,leaseKey.landlord,
    ⟨"Abgabe der Aufrechnungserklärung",tick (day 2026 8 6),.yes⟩,
    ⟨"Zugang der Aufrechnungserklärung",evaluatedAt,.yes⟩,.yes,.yes,.unconditionalWithoutTime .yes⟩
private def provedSetoff : SetOff.Facts :=
  ⟨"Zweite Erklärung A6","Die allgemeinen Aufrechnungsvoraussetzungen neben dem geprüften Vertragshindernis sind bestätigt.",
    actualPosition,evaluatedAt,.yes,some declaration,some ⟨{actualPosition with atTime := due},.yes⟩,
    some ⟨potentialSetoff,evaluatedAt,"Cent",.found 9000,.found 70000,.yes,.yes⟩⟩

private def actualRetention : RetentionAndEnforcement.Facts :=
  ⟨⟨passive,⟨"Hauptforderung der Miete entsteht",due,.yes⟩,evaluatedAt,.yes,.yes⟩,
    ⟨active,some due,.yes,⟨none,.yes⟩⟩,.yes,.no,⟨none,.yes⟩,⟨none,.yes⟩⟩
private def adverse : AdverseRentTerm :=
  ⟨leaseKey,"Ausschluss der nach § 556b Abs. 2 geschützten Aufrechnung",evaluatedAt,.yes,.yes⟩

private def supports (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556b-" ++ id)).map (·.supported)).getD false
private def refutes (branches : List (Branch String)) (id : String) : Bool :=
  ((branches.find? (·.id == "556b-" ++ id)).map (·.guard.established false)).getD false
private def unresolved (branches : List (Branch String)) (id : String) : Bool :=
  (branches.find? (·.id == "556b-" ++ id)).isSome && !supports branches id && !refutes branches id

set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

theorem thirdWorkingDayAndPaymentDependOnAnExplicitCountingProfile :
    let punctual := "the-identified-payment-event-was-timely"
    rentCalendar.firstLateTime august = some (tick (day 2026 8 6)) ∧
    assumedSaturdayCounts.firstLateTime august = some (tick (day 2026 8 5)) ∧
    supports (periodicPaymentRules august rentCalendar (some (paidOn (day 2026 8 5)))) punctual = true ∧
    refutes (periodicPaymentRules august assumedSaturdayCounts (some (paidOn (day 2026 8 5)))) punctual = true ∧
    refutes (periodicPaymentRules august rentCalendar (some (paidOn (day 2026 8 6)))) punctual = true ∧
    unresolved (periodicPaymentRules august uncertainSaturday none) "periodic-rent-payment-window" = true ∧
    (disputedSaturday.dueWindow august).gaps.any (·.evidence == .disputed) = true := by decide

theorem setoffAndRetentionAreAvailableOnlyForTheListedClaimAndFittingNotice :
    let setoff := "tenant-may-set-off-despite-contractual-limit"
    let retention := "tenant-may-retain-despite-contractual-limit"
    let otherClaim : TenantRemedyReview := {againstTerm with counterclaim := {qualifiedClaim with basis := .other}}
    let enrichment : TenantRemedyReview := {againstTerm with counterclaim := overpaid}
    supports againstTerm.findings setoff = true ∧
    supports enrichment.findings setoff = true ∧
    supports forRetention.findings retention = true ∧
    refutes otherClaim.findings setoff = true ∧
    refutes lateIntent.findings setoff = true ∧
    refutes oralIntent.findings setoff = true ∧
    unresolved foreignIntent.findings setoff = true ∧
    unresolved foreignExternalIntent.findings setoff = true ∧
    supports ({againstTerm with announced := qualifiedIntent} : TenantRemedyReview).findings setoff = true := by decide

theorem aTimelyIntentDoesNotReplaceTheSeparateLegalActOrTheEffectiveRight :
    let onlyIntent : SetOff.Facts := {provedSetoff with notice := none}
    let withholdingStillOpen : RetentionAndEnforcement.Facts := {actualRetention with security := {}}
    (againstTerm.mayOverrideContract .setoff).established = true ∧
    (againstTerm.setoffEffect provedSetoff).established = true ∧
    (provedSetoff.discharge?).map (·.passiveRemainderAtNotice) = some 61000 ∧
    (againstTerm.setoffEffect onlyIntent).established = false ∧
    (againstTerm.setoffEffect onlyIntent).established false = false ∧
    (forRetention.retentionEffect actualRetention).established = true ∧
    (forRetention.retentionEffect withholdingStillOpen).established = false := by decide

theorem tenantAdverseAgreementNeedsAnEstablishedDisadvantage :
    let neutral : AdverseRentTerm := {adverse with deviatesFromProtectedRemediesToTenantsDisadvantage := .no}
    let unconfirmed : AdverseRentTerm := {adverse with actuallyAgreed := .unknown}
    (adverse.ineffectiveness lease evaluatedAt).supported = true ∧
    (neutral.ineffectiveness lease evaluatedAt).guard.established false = true ∧
    (unconfirmed.ineffectiveness lease evaluatedAt).supported = false ∧
    (unconfirmed.ineffectiveness lease evaluatedAt).guard.established false = false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"LZ-" ++ id,description,rows,some evaluatedAt,[],[]⟩

private def paymentCase (id description : String) (calendar : RentCalendar) (paid : Option RentPerformance) : PackageCase :=
  demo id description (periodicPaymentRules august calendar paid)

private def remedyCase (id description : String) (data : TenantRemedyReview) : PackageCase :=
  demo id description data.findings

def cases : List PackageCase := [
  paymentCase "DRITTER-WERKTAG" "Der Bemessungszeitabschnitt beginnt am Samstag, dem 1. August 2026. Nach der für diesen Fall eingegebenen Werktagsprüfung zählen Montag bis Mittwoch. Der rechtlich relevante Zahlungsvorgang fällt auf Mittwoch." rentCalendar (some (paidOn (day 2026 8 5))),
  paymentCase "ZAHLUNG-EIN-TAG-SPAETER" "Dieselben Werktagseinstufungen und derselbe Zeitraum. Der maßgebliche Vorgang wird am Donnerstag rechtlich festgestellt." rentCalendar (some (paidOn (day 2026 8 6))),
  paymentCase "KUENSTLICHES-SAMSTAGSPROFIL" "Ein künstliches Modellprofil zählt zusätzlich den Samstag als Werktag. Der Vorgang am Mittwoch fällt bei dieser Annahme außerhalb der früher endenden Frist." assumedSaturdayCounts (some (paidOn (day 2026 8 5))),
  paymentCase "WERKTAG-OFFEN" "Zum ersten Tag des Zeitabschnitts fehlt die rechtlich einschlägige Werktagseinstufung. Drei später eingetragene Werktage genügen ohne geklärte Reihenfolge nicht für die genaue Höchstfrist." uncertainSaturday none,
  paymentCase "WERKTAG-WIDERSPROCHEN" "Dieselbe Zeit- und Ortsakte enthält zwei widersprechende Werktagseinstufungen zum Samstag des Periodenbeginns." disputedSaturday none,
  remedyCase "AUFRECHNUNG-MANGELANSPRUCH" "Die Gegenforderung stammt nach Prüfung aus § 536a. Die Mieterin kündigt sie fristgerecht in Textform an. Die konkrete Aufrechnungsbeschränkung kann in diesem Umfang überwunden werden." againstTerm,
  remedyCase "ZURUECKBEHALTUNG-AUFWENDUNG" "Die Gegenforderung beruht auf einer feststehenden Aufwendung nach § 539. Die in Textform rechtzeitig angekündigte Rechtsausübung ist Zurückbehaltung." forRetention,
  remedyCase "AUFRECHNUNG-UEBERZAHLTE-MIETE" "Die Gegenforderung ist als Anspruch aus ungerechtfertigter Bereicherung wegen der bezeichneten früheren Mietüberzahlung eingeordnet und in der passenden Anzeige angekündigt." {againstTerm with counterclaim := overpaid},
  remedyCase "FORDERUNG-AUSSERHALB-AUFZAEHLUNG" "Die Gegenforderung der Mieterin hat einen anderen Ursprung als die in § 556b Abs. 2 Satz 1 bezeichneten Gründe." {againstTerm with counterclaim := {qualifiedClaim with basis := .other}},
  remedyCase "ABSICHTSANZEIGE-ZU-SPAET" "Die Fälligkeit und der daran gemessene Monatsvorlauf sind rechtlich bestimmt. Die Erklärung geht erst an der ersten so geprüften zu späten Zeitmarke zu." lateIntent,
  remedyCase "ABSICHTSANZEIGE-NUR-MUENDLICH" "Die Mieterin kündigt die Aufrechnung im geprüften Fall nur mündlich an. Der rechtlich gebotene Monatsvorlauf allein genügt nicht." oralIntent,
  remedyCase "ABSICHTSANZEIGE-ZUGANG-OFFEN" "Die Zugangsakte nennt für die tatsächlich bezeichnete Erklärung einen Empfänger, der mit dem Vermieter dieses Vertrags nicht identisch ist." foreignIntent,
  remedyCase "ABSICHTSANZEIGE-EXTERNER-BELEG" "Der externe Beleg bestimmt den tatsächlichen Zugang dieser Absichtsanzeige beim bezeichneten Vermieter mit gebotenem Vorlauf." {againstTerm with announced := qualifiedIntent},
  remedyCase "ABSICHTSANZEIGE-FREMDER-BELEG" "Der externe Zugangsbeleg betrifft eine andere Erklärung beim selben Vermieter. Der Zugang der Absichtsanzeige bleibt offen." foreignExternalIntent,
  demo "SPAETERE-AUFRECHNUNGSERKLAERUNG" "Nach rechtzeitiger Absichtsanzeige wird die Aufrechnung eigenständig erklärt. Die allgemeine Aufrechnungsprüfung erfasst 90 EUR Gegenforderung und 700 EUR August-Miete. Der verbleibende Betrag ist 610 EUR." (againstTerm.findings ++ provedSetoff.findings),
  demo "NACHTEILIGE-KLAUSEL" "Die konkret vereinbarte Klausel weicht zum Nachteil der Mieterin von § 556b Abs. 2 ab." [adverse.ineffectiveness lease evaluatedAt],
  demo "KLAUSEL-OHNE-NACHTEIL" "Die Klausel ist vereinbart und weicht ausdrücklich nicht zum Nachteil der Mieterin von der Schutzregel ab." [({adverse with deviatesFromProtectedRemediesToTenantsDisadvantage := .no} : AdverseRentTerm).ineffectiveness lease evaluatedAt]
]

end Examples

def package : Package := ⟨"lease-rent-payment-and-remedies", "Fälligkeit, Aufrechnung und Zurückbehaltung der Miete § 556b BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseRentPaymentAndRemedies
