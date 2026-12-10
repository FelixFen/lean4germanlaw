import GermanLegalLean.Statutes.BGB.ResidentialTerminationForm
import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.ResidentialNoticePeriods

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseRef Handover LeaseContext)
open LeaseNoticeEvidence (Access)
open LeaseTermEndAndRenewal (CivilOccurrence)
open PerformanceBreach (Occurrence)
open ResidentialTerminationForm (Notice fact gap emit)
open Std.Time

abbrev ordinarySource := "bgb.573c.1.1.third-working-day-to-close-of-second-following-month"
abbrev senioritySource := "bgb.573c.1.2.landlord-three-more-months-at-five-and-eight-years"
abbrev temporarySource := "bgb.573c.2.1.shorter-agreed-time-for-temporary-use"
abbrev furnishedSource := "bgb.573c.3.1.fifteenth-of-month-to-month-end-for-furnished-room"
abbrev protectionSource := "bgb.573c.4.1.adverse-departure-from-standard-or-furnished-period-invalid"

private def le (a b : Date) : Bool := (compare a b).isLE

def monthStart (d : Date) : Date := PlainDate.ofYearMonthDayClip d.year d.month 1

def monthEnd (d : Date) : Date := (Deadlines.interpretMonthTerm d.year d.month .last).lastDay

inductive EndAdjustment where
  | section193 (legallyApplies : Evidence) (searchDays : Nat := 7)
  | originalDay (legallyApplies : Evidence)
  | unknown | disputed
  deriving Repr

structure Calendar where
  place : String
  placesHolidayLawApplies : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  adjustment : EndAdjustment := .unknown
  deriving Repr

def Calendar.scope (c : Calendar) (source : String) : Guard := .all [
  .check "Der für Feiertage der Kündigungsfrist maßgebliche Ort ist bezeichnet" !c.place.isEmpty,
  fact source "Die Feiertagslage dieses Ortes ist für die geprüfte Frist einschlägig" c.placesHolidayLawApplies]

private def Calendar.workday (c : Calendar) (day : Date) : Evidence :=
  if day.weekday == .sunday then .no
  else match Deadlines.holidayAt c.holidays c.place day with
    | .yes => .no | .no => .yes | .unknown => .unknown | .disputed => .disputed

private def Calendar.nthKnownWorkday (c : Calendar) (day : Date) (search remaining : Nat) : Option Date :=
  match search with
  | 0 => none
  | length + 1 =>
    match c.workday day with
    | .yes => if remaining == 1 then some day else c.nthKnownWorkday (day.addDays 1) length (remaining - 1)
    | .no => c.nthKnownWorkday (day.addDays 1) length remaining
    | _ => none

def Calendar.thirdWorkingDay (c : Calendar) (month : Date) : Option Date :=
  let first := monthStart month
  (c.nthKnownWorkday first 31 3).filter (fun date => date.month == first.month)

private def earliestThird (month : Date) : Option Date :=
  let candidates := (List.range 7).map (fun i => (monthStart month).addDays (Day.Offset.ofNat i))
  (candidates.filter (fun date => date.weekday != .sunday))[2]?

def Calendar.certifiedWeekday (c : Calendar) (day : Date) : Bool :=
  !c.place.isEmpty && c.placesHolidayLawApplies == .yes && day.weekday != .saturday && day.weekday != .sunday &&
    Deadlines.holidayAt c.holidays c.place day == .no

def Calendar.byDay (c : Calendar) (day : Date) (access : Moment) (source : String) : Guard :=
  if le access.day day then .check s!"Zugang am {access.display} liegt spätestens am Stichtag {Deadlines.dateText day}" true
  else if c.certifiedWeekday day then
    .check s!"Zugang liegt nach dem feststehenden feiertagsfreien Werktag {Deadlines.dateText day}" false
  else
    match c.adjustment with
    | .section193 legal horizon => .all [
        c.scope source,
        fact source "§ 193 BGB ist für den bezeichneten Stichtag anzuwenden" legal,
        match (Deadlines.adjustEnd .period ⟨day,[source]⟩ (.declaration (some c.place)) c.holidays horizon).adjusted.final with
        | .ok adjusted => .check s!"Der letzte rechtzeitige Zugang liegt am {Deadlines.dateText adjusted}" (le access.day adjusted)
        | .error _ => gap source "Rechtlich bestimmter Werktag nach einer möglichen Fristverschiebung"]
    | .originalDay .yes => .check "Die Kündigung ist bis zum maßgeblichen unveränderten Stichtag zugegangen" false
    | .disputed | .originalDay .disputed => fact source "Maßgebliche Behandlung einer möglichen Fristverschiebung ist streitig" .disputed
    | .unknown | .originalDay _ => gap source "Maßgebliche rechtliche Behandlung einer möglichen Fristverschiebung"

def Calendar.third (c : Calendar) (month : Date) (access : Moment) (source : String) : Guard := .all [
  c.scope source,
  match c.thirdWorkingDay month with
  | some day => c.byDay day access source
  | none => if (earliestThird month).any (le access.day ·) then
      .check "Zugang liegt bereits bis zum frühestmöglichen dritten Werktag" true
    else gap source "Dritter Werktag anhand des örtlich einschlägigen Feiertagskalenders"]

structure Timing where
  scope : ResidentialLeaseScope.Review
  notice : Notice
  asOf : Tick
  received : Observation
  access : Option Access
  lastDay : Date
  calendar : Calendar
  deriving Repr

def Timing.lease (t : Timing) : LeaseContext := t.scope.lease

private def Timing.accessIssueTime (t : Timing) : Option Tick :=
  t.access.map fun access =>
    match access with
    | .assessed file => file.stamp.madeAt
    | .fromReceipt file => file.madeAt

def Timing.byReceipt (t : Timing) (source : String) (evaluate : Moment → Guard) : Guard := .all [
  t.notice.bound t.lease t.asOf source,
  match t.received with
  | .occurred time =>
    let (legal, confirmed) := Access.recorded t.access t.notice.made.name t.notice.otherParty t.asOf source
    .all [legal,
      match confirmed,time.tick? with
      | some observed,some atTime =>
        if observed == atTime && t.accessIssueTime == some t.notice.made.atTime then
          .all [.check "Rechtlicher Geltungsbereich und Kündigungsfrist werden beim konkreten Zugang geprüft"
            (t.scope.atTime == atTime && t.notice.made.atTime ≤ atTime),
            t.lease.during atTime source,
            evaluate time]
        else fact source "Abgabe oder Zugang widersprechen dem zugeordneten Zugangsbeleg" .disputed
      | _,_ => gap source "Tatsächlicher Zugang und Fristakte sind zeitlich abgestimmt"]
  | .absent => fact source "Die konkret bezeichnete Kündigung ist zugegangen" .no
  | .unknown => gap source "Zugang der konkret bezeichneten Kündigung"
  | .disputed => fact source "Zugang der konkret bezeichneten Kündigung ist streitig" .disputed]

def Timing.monthlyWith (t : Timing) (extraMonths : Nat) (source : String) (receipt : Moment) : Guard :=
  let base := (monthStart t.lastDay).addMonthsClip (-(Month.Offset.ofNat (2 + extraMonths)))
  .all [
    .check "Der Zeitpunkt, zu dem gekündigt wird, ist ein Monatsablauf" (t.lastDay == monthEnd t.lastDay),
    t.calendar.third base receipt source]

def Timing.furnishedWith (t : Timing) (source : String) (receipt : Moment) : Guard :=
  let midpoint := PlainDate.ofYearMonthDayClip t.lastDay.year t.lastDay.month 15
  .all [
    t.scope.furnishedCondition,
    .check "Die Kündigung des erfassten Raums erfolgt zum Monatsablauf" (t.lastDay == monthEnd t.lastDay),
    t.calendar.byDay midpoint receipt source]

structure DeliveryHistory where
  lease : LeaseRef
  overDelivered : Handover
  occurred : CivilOccurrence
  sameResidentialUseSinceDelivery : Evidence := .unknown
  deriving Repr

def DeliveryHistory.checked (d : DeliveryHistory) (t : Timing) (access : Moment) : Guard :=
  match access.tick? with
  | none => gap senioritySource "Zugang nach der maßgeblichen Wohnraumüberlassung"
  | some time => .all [
    .check "Überlassung und gerichteter Zugang betreffen denselben Wohnraummietvertrag"
      (d.lease == t.lease.key && d.occurred.event.name == d.overDelivered.event.name &&
        d.occurred.event.atTime == d.overDelivered.event.atTime && time ≤ t.asOf),
    d.overDelivered.qualified t.lease t.asOf senioritySource,
    d.occurred.verifiedThrough t.asOf senioritySource "Beginn der tatsächlichen Wohnraumüberlassung",
    fact senioritySource "Erste maßgebliche Überlassung und der für die Frist erhebliche Mietverlauf sind festgestellt"
      d.sameResidentialUseSinceDelivery]

def DeliveryHistory.additionalMonths (d : DeliveryHistory) (access : Moment) : Option Nat := do
  let five ← (Deadlines.periodEnd d.occurred.civil.day .event (.years 5)).toOption
  let eight ← (Deadlines.periodEnd d.occurred.civil.day .event (.years 8)).toOption
  return if le access.day five.lastDay then 0 else if le access.day eight.lastDay then 3 else 6

def Timing.ordinaryWith (t : Timing) (duration : Option DeliveryHistory) (additional : Nat)
    (source : String := ordinarySource) : Guard :=
  t.byReceipt source fun receipt => .all [
    t.scope.withinForProvision .ordinaryNoticePeriods,
    .deny t.scope.furnishedCondition,
    if t.notice.partyGivingNotice == t.lease.key.landlord then
      match duration with
      | some d => .all [d.checked t receipt,
          match d.additionalMonths receipt with
          | some yearsAdjustment => t.monthlyWith (yearsAdjustment + additional) source receipt
          | none => gap senioritySource "Fünf- und Achtjahresgrenze der Wohnraumüberlassung"]
      | none => gap senioritySource "Maßgebliche Überlassung für Kündigung durch den Vermieter"
    else t.monthlyWith additional source receipt]

def Timing.extendedForLandlord (t : Timing) (duration : DeliveryHistory) : Guard :=
  t.byReceipt senioritySource fun receipt => .all [
    .check "Die Kündigung geht vom Vermieter aus" (t.notice.partyGivingNotice == t.lease.key.landlord),
    .deny t.scope.furnishedCondition,
    duration.checked t receipt,
    match duration.additionalMonths receipt with
    | some m => .check s!"Die Kündigungsfrist verlängert sich nach der Dauer der Überlassung um {m} Monate" (0 < m)
    | none => gap senioritySource "Fünf- und Achtjahresgrenze der Wohnraumüberlassung"]

def Timing.furnished (t : Timing) : Guard := t.byReceipt furnishedSource (t.furnishedWith furnishedSource)

structure TemporaryAgreement where
  lease : LeaseRef
  formationAt : Tick
  clause : String
  approvedEnd : Date
  lastTimelyReceipt : Date
  legallyEffectiveShorterPeriodForThisNotice : Evidence := .unknown
  deriving Repr

def TemporaryAgreement.shorter (a : TemporaryAgreement) (t : Timing) : Guard :=
  t.byReceipt temporarySource fun receipt => .all [
    t.scope.temporaryCondition,
    .check "Vereinbarte kürzere Frist betrifft diesen Vertrag und den erklärten Termin"
      (a.lease == t.lease.key && a.formationAt == t.lease.formation.atTime &&
        !a.clause.isEmpty && a.approvedEnd == t.lastDay && le a.lastTimelyReceipt a.approvedEnd),
    fact temporarySource "Diese Vertragsabrede bestimmt für die bezeichnete Kündigung eine zulässige kürzere Frist"
      a.legallyEffectiveShorterPeriodForThisNotice,
    .check "Die Kündigung ist innerhalb der konkret zugeordneten kürzeren Frist zugegangen" (le receipt.day a.lastTimelyReceipt)]

structure AdverseClause where
  lease : LeaseRef
  formationAt : Tick
  agreement : Occurrence
  legallyAgreed : Evidence := .unknown
  deviationHarmsTenant : Evidence := .unknown
  deriving Repr

def AdverseClause.ineffective (a : AdverseClause) (l : LeaseContext) (atTime : Tick) (source : String) : Guard := .all [
  l.contract atTime source,l.residential source,
  .check "Die konkrete Vereinbarung ist demselben Vertragsschluss zugeordnet"
    (a.lease == l.key && a.formationAt == l.formation.atTime && !a.agreement.name.isEmpty),
  a.agreement.observed atTime "Die Vereinbarung ist getroffen" [source],
  fact source "Gerade dieser Klauselinhalt ist rechtlich vereinbart" a.legallyAgreed,
  fact source "Die Abweichung vom jeweils geprüften gesetzlichen Schutz benachteiligt den konkreten Mieter" a.deviationHarmsTenant]

inductive ProtectedPeriod where
  | ordinary | furnished
  deriving Repr

def AdverseClause.ordinaryProtection (a : AdverseClause) (t : Timing) (period : ProtectedPeriod) : Guard := .all [
  a.ineffective t.lease t.asOf protectionSource,
  match period with
  | .ordinary => .deny t.scope.furnishedCondition
  | .furnished => t.scope.furnishedCondition]

def Timing.findings (t : Timing) (duration : Option DeliveryHistory := none)
    (temporary : Option TemporaryAgreement := none) : List (Branch String) :=
  let subject := t.lease.key.subject ++ " · " ++ t.notice.made.name
  [emit "573c-ordinary-notice-period" [ordinarySource] subject
      s!"Die ordentliche Kündigungsfrist zu {Deadlines.dateText t.lastDay} ist eingehalten."
      (t.ordinaryWith duration 0),
   emit "573c-furnished-room-period" [furnishedSource] subject
      "Die Frist für den konkret erfassten möblierten Wohnraum bis zum Monatsablauf ist eingehalten."
      t.furnished] ++
  duration.toList.map (fun d => emit "573c-landlord-seniority-adjustment" [senioritySource] subject
    "Für den Vermieter gilt die nach der Dauer der Wohnraumüberlassung verlängerte Kündigungsfrist."
    (t.extendedForLandlord d)) ++
  temporary.toList.map (fun a => emit "573c-shorter-period-agreed-for-temporary-use" [temporarySource] subject
    "Die für den vorübergehenden Gebrauch wirksam vereinbarte kürzere Kündigungsfrist ist eingehalten."
    (a.shorter t))

namespace Examples

private def day (year : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) (seconds : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year m d,seconds⟩
private def mark (m : Moment) : Tick := m.tick?.getD 0
private def asOf := mark (day 2038 11 20)
private def key : LeaseRef := ⟨"Hausakte F91","Nordallee 2, Wohnung 9","Joris Mertens","Ceyda Huber"⟩
private def formed := mark (day 2030 7 2)
private def supplied := day 2030 10 4
private def lease : LeaseContext :=
  ⟨key,⟨"Mietvertrag F91",formed,.yes⟩,⟨formed,none,asOf,.yes⟩,asOf,.residential,.yes,.yes,.yes⟩
private def signed : Form.Facts := {declarations := .single {actualDocument := .yes,handwrittenNameSignature := .yes}}
private def calend : Calendar := ⟨"Bremen",.yes,[
    ⟨(day 2030 10 1).day,"Bremen",.no⟩,⟨(day 2030 10 2).day,"Bremen",.no⟩,
    ⟨(day 2030 10 3).day,"Bremen",.yes⟩,⟨(day 2030 10 4).day,"Bremen",.no⟩],.originalDay .yes⟩
private def deliveryTick := mark supplied
private def handover : DeliveryHistory :=
  let e : Occurrence := ⟨"Wohnungsübergabe F91",deliveryTick,.yes⟩
  ⟨key,⟨key,key.thing,e,.yes⟩,⟨e,supplied⟩,.yes⟩

private def timing (landlord : Bool) (reached : Moment) (endDay : Date) : Timing :=
  let (actor, recipient) := if landlord then (key.landlord,key.tenant) else (key.tenant,key.landlord)
  let t := mark reached
  let id := "Ordentliche Kündigung F91"
  let s : ResidentialLeaseScope.Review := ⟨lease,t,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩
  ⟨s,⟨key,formed,⟨id,t - 1,.yes⟩,actor,recipient,.yes,.yes,signed⟩,asOf,.occurred reached,
    some (.assessed ⟨id,recipient,⟨t - 1,t,.yes,.yes⟩,.yes⟩),endDay,calend⟩

private def regular := timing false (day 2030 10 4 86399) (day 2030 12 31).day
private def tooLate := timing false (day 2030 10 5) (day 2030 12 31).day
private def before5 := timing true (day 2035 10 4) (day 2035 12 31).day
private def cuttingIn := timing true (day 2035 10 5) (day 2035 12 31).day
private def after8 := timing true (day 2038 10 5) (day 2039 6 30).day
private def furnishedTiming :=
  let t := timing false (day 2030 10 15 86399) (day 2030 10 31).day
  {t with scope := {t.scope with furnished := ⟨some ⟨⟨key,t.scope.atTime⟩,.yes,.yes,.no,.no⟩,.yes⟩}}
private def tempTiming :=
  let t := timing false (day 2030 10 4) (day 2030 10 16).day
  {t with scope := {t.scope with temporary := ⟨some ⟨⟨key,t.scope.atTime⟩,.yes⟩,.yes⟩}}
private def tempRule : TemporaryAgreement :=
  ⟨key,formed,"Kürzere Frist für vorübergehenden Gebrauch",tempTiming.lastDay,(day 2030 10 5).day,.yes⟩
private def departure : AdverseClause := ⟨key,formed,⟨"Fristnachteil F91",formed,.yes⟩,.yes,.yes⟩

theorem third_workday_includes_the_known_holiday_and_actual_receipt :
    calend.thirdWorkingDay (day 2030 10 1).day = some (day 2030 10 4).day ∧
    (regular.ordinaryWith none 0).established ∧ (tooLate.ordinaryWith none 0).established false := by decide

theorem extensions_depend_on_handover_and_landlord_role :
    handover.additionalMonths (day 2035 10 4) = some 0 ∧ handover.additionalMonths (day 2035 10 5) = some 3 ∧
    handover.additionalMonths (day 2038 10 5) = some 6 ∧
    (before5.extendedForLandlord handover).established false ∧ (cuttingIn.extendedForLandlord handover).established ∧
    (after8.extendedForLandlord handover).established ∧ (regular.extendedForLandlord handover).established false := by decide

theorem furnished_and_temporary_rules_bind_to_their_own_lease :
    furnishedTiming.furnished.established ∧ (regular.ordinaryWith none 0).established ∧
    (tempRule.shorter tempTiming).established ∧
    ({tempRule with lease := {key with tenant := "Andere Person"}}.shorter tempTiming).established false ∧
    (departure.ordinaryProtection regular .ordinary).established ∧
    (departure.ordinaryProtection furnishedTiming .furnished).established := by decide

private def demo (id description : String) (t : Timing) (results : List (Branch String)) : PackageCase :=
  ⟨"RNP-" ++ id,description,results,some t.asOf,[],[]⟩

def cases : List PackageCase := [
  demo "573C-DRITTER-WERKTAG" "Der dritte Werktag im Oktober fällt wegen des Feiertags am 3. Oktober auf den 4. Oktober."
    regular (regular.findings),
  demo "573C-FOLGETAG" "Die Kündigung geht am Tag nach dem für den erklärten Termin maßgeblichen dritten Werktag zu."
    tooLate (tooLate.findings),
  demo "573C-NACH-FUENF-JAHREN" "Die Kündigung des Vermieters geht nach der Fünfjahresgrenze seit tatsächlicher Überlassung zu."
    cuttingIn (cuttingIn.findings (some handover)),
  demo "573C-NACH-ACHT-JAHREN" "Die Kündigung des Vermieters geht nach Ablauf von acht Jahren seit der Überlassung zu."
    after8 (after8.findings (some handover)),
  demo "573C-MOEBLIERT-BIS-ZUM-FUENFZEHNTEN" "Der vom Vermieter geschuldete möblierte Raum in seiner selbst bewohnten Wohnung wird am 15. zum Monatsablauf gekündigt."
    furnishedTiming (furnishedTiming.findings),
  demo "573C-KUERZERE-FRIST-BEI-VORUEBERGEHENDEM-GEBRAUCH" "Für das nach seiner Zweckbestimmung nur vorübergehende Mietverhältnis ist die geprüfte kürzere Frist vereinbart."
    tempTiming (tempTiming.findings none (some tempRule)),
  demo "573C-NACHTEILIGE-ABWEICHUNG" "Die vereinbarte Abweichung von der gesetzlichen ordentlichen Kündigungsfrist benachteiligt die Mieterin."
    regular [emit "573c-adverse-departure-invalid" [protectionSource] key.subject
      "Die zum Nachteil der Mieterin von der gesetzlichen Kündigungsfrist abweichende Vereinbarung ist unwirksam."
      (departure.ordinaryProtection regular .ordinary)]]

end Examples

def package : Package :=
  ⟨"residential-notice-periods","Fristen der ordentlichen Wohnraummietkündigung (§ 573c BGB)",Examples.cases⟩

end GermanLegalLean.BGB.ResidentialNoticePeriods
