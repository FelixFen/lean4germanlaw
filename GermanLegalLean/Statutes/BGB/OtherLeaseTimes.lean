import GermanLegalLean.Statutes.BGB.LeaseRentPaymentAndRemedies
import GermanLegalLean.Statutes.BGB.ResidentialFixedTerm

namespace GermanLegalLean.BGB.OtherLeaseTimes

open AvoidanceGrounds (Moment)
open Deadlines (Date)
open LeaseObligationsAndRentReduction (LeaseContext LeaseKind)
open LeaseRentPaymentAndRemedies (RentCalendar RentDaySearch RentRef)
open LeaseTermEndAndRenewal (CivilOccurrence startOfDayTick)
open PerformanceBreach (Occurrence)
open ResidentialFixedTerm (Message)
open ResidentialNoticePeriods (Calendar monthStart monthEnd)
open ResidentialTerminationForm (fact gap emit)
open Std.Time

abbrev rentEndSource := "bgb.579.1.1.land-and-movable-rent-paid-at-end"
abbrev rentPeriodSource := "bgb.579.1.2.rent-per-measurement-period-after-each-period"
abbrev rentQuarterSource := "bgb.579.1.3.land-rent-on-first-working-day-after-calendar-quarter"
abbrev rentRoomsSource := "bgb.579.2.1.section-556b-1-corresponds-for-room-rent"
abbrev deathHeirSource := "bgb.580.1.heir-may-give-extraordinary-notice-within-month-of-knowledge"
abbrev deathLandlordSource := "bgb.580.1.landlord-may-give-extraordinary-notice-within-month-of-knowledge"
abbrev immovableSource := "bgb.580a.1.1.land-and-nonbusiness-room-ordinary-notice-scope"
abbrev dayLandSource := "bgb.580a.1.1.1.daily-land-or-room-notice-to-following-day"
abbrev weekLandSource := "bgb.580a.1.1.2.weekly-land-or-room-notice-by-first-working-day-to-saturday"
abbrev monthLandSource := "bgb.580a.1.1.3.monthly-land-or-room-notice-by-third-working-day"
abbrev quarterRestrictionSource := "bgb.580a.1.1.3.business-vacant-land-ends-only-at-quarter-end"
abbrev businessRoomSource := "bgb.580a.2.1.business-room-notice-to-next-quarter-end"
abbrev movableSource := "bgb.580a.3.1.movable-or-digital-ordinary-notice-scope"
abbrev dayMovableSource := "bgb.580a.3.1.1.daily-movable-or-digital-notice-to-following-day"
abbrev longMovableSource := "bgb.580a.3.1.2.longer-movable-or-digital-notice-by-third-before-end"
abbrev digitalSource := "bgb.580a.3.2.digital-consumer-contract-ending-rules-unaffected"
abbrev specialSource := "bgb.580a.4.1.selected-periods-apply-to-extraordinary-statutory-notice"

inductive RentalObject where
  | parcel (commerciallyUsedAndUnbuilt : Evidence)
  | otherRooms (businessRooms : Evidence)
  | movable
  | digital (consumerContract : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure Scope where
  lease : LeaseContext
  object : RentalObject
  deriving Repr

def Scope.applies (s : Scope) (time : Tick) (source : String) : Guard := .all [
  s.lease.contract time source,
  match s.object,s.lease.kind with
  | .unknown,_ | _,.unresolved => gap source "Konkrete gesetzliche Art des Mietgegenstands"
  | .disputed,_ | _,.disputed => fact source "Rechtliche Art des Mietgegenstands ist streitig" .disputed
  | .otherRooms _,.nonResidentialRooms | .parcel _,.otherProperty
  | .movable,.otherProperty | .digital _,.otherProperty =>
      fact source "Raum, Grundstück, bewegliche Sache oder digitales Produkt ist rechtlich eingeordnet" s.lease.identifiedKind
  | _,_ => .bottom]

private def quarterStart (d : Date) : Bool := d.day.val == 1 && (d.month.val - 1) % 3 == 0
private def quarterEnd (d : Date) : Bool := quarterStart (d.addDays 1)
private def onOrBefore (actual deadline : Date) : Bool := (compare actual deadline).isLE

inductive Billing where
  | entireTerm
  | periodic (begins firstDayAfter : Date)
  | unknown | disputed
  deriving Repr

structure RentCharge where
  scope : Scope
  ref : RentRef
  billing : Billing
  quarterBeginning : Option Date := none
  shorterLandPeriods : Evidence := .unknown
  legalRentOfThisInterval : Evidence := .unknown
  statutoryPaymentTimeApplies : Evidence := .unknown
  deriving Repr

def RentCharge.bound (r : RentCharge) (source : String) : Guard := .all [
  r.scope.applies r.scope.lease.asOf source,
  .check "Mietforderung und Bemessungszeitabschnitt sind genau diesem Mietvertrag zugeordnet"
    (r.ref.lease == r.scope.lease.key && !r.ref.claim.isEmpty && !r.ref.period.isEmpty),
  fact source "Dieser konkrete Mietanspruch besteht für den geprüften Zeitabschnitt" r.legalRentOfThisInterval,
  fact source "Die gesetzliche Zahlungszeit gilt für diese Mietforderung" r.statutoryPaymentTimeApplies]

private def RentCharge.shorterLandInterval (r : RentCharge) (source : String) : Guard :=
  let label := "Die Grundstücksmiete ist nach kürzeren Zeitabschnitten als einem Vierteljahr bemessen"
  let given := fact source label r.shorterLandPeriods
  match r.billing with
  | .periodic first next =>
      match Deadlines.periodEnd first .dayStart .quarterYear with
      | .error _ => given
      | .ok interval =>
        let calculated : Evidence :=
          if (compare next (interval.lastDay.addDays 1)).isLT then .yes else .no
        if r.shorterLandPeriods != .unknown && r.shorterLandPeriods != calculated then
          .fact "Die Länge des Bemessungszeitabschnitts ist streitig oder widerspricht den belegten Tagesgrenzen"
            .disputed (source :: interval.sources)
        else .fact label calculated (source :: interval.sources)
  | _ => given

def RentCharge.standardLandOrMovable (r : RentCharge) (source : String) : Guard := .all [
  r.bound source,
  match r.scope.object with
  | .movable => .top
  | .parcel _ => r.shorterLandInterval source
  | .unknown => gap source "Grundstück oder bewegliche Sache für diese Zahlungszeit"
  | .disputed => fact source "Grundstück oder bewegliche Sache als Mietgegenstand ist streitig" .disputed
  | _ => .bottom]

private def RentCharge.coversDates (r : RentCharge) (first next : Date) (source : String) : Guard :=
  match startOfDayTick first,startOfDayTick next with
  | some a,some b => .all [
      .check "Die auswertbaren Tagesgrenzen bilden einen Zeitabschnitt" (a < b),
      .check "Der Zahlungszeitabschnitt überschneidet sich mit der konkreten Mietzeit"
        (r.scope.lease.period.beginsAt < b && r.scope.lease.period.endsBefore.all (a < ·))]
  | _,_ => gap source "Auswertbare kalendarische Tagesgrenzen der Mietforderung"

def RentCharge.atTermEnd (r : RentCharge) : Guard := .all [
  r.standardLandOrMovable rentEndSource,
  match r.billing with
  | .entireTerm => match r.scope.lease.period.endsBefore with
    | some last => .all [
        .check "Das konkrete Mietende schließt sich an die Mietzeit an" (r.scope.lease.period.beginsAt < last),
        fact rentEndSource "Dieses Mietende ist der rechtlich maßgebliche Schluss der Mietzeit"
          r.scope.lease.period.legallyCoversThisExtent]
    | none => gap rentEndSource "Rechtlich maßgeblicher Zeitpunkt am Ende der Mietzeit"
  | .periodic .. => .bottom
  | .unknown => gap rentEndSource "Die Miete ist nach der Mietzeit als Ganzes bemessen"
  | .disputed => fact rentEndSource "Bemessung der Miete nach gesamter Mietzeit ist streitig" .disputed]

def RentCharge.afterEachPeriod (r : RentCharge) : Guard := .all [
  r.standardLandOrMovable rentPeriodSource,
  match r.billing with
  | .periodic start next => r.coversDates start next rentPeriodSource
  | .entireTerm => .bottom
  | .unknown => gap rentPeriodSource "Abgrenzung des einzelnen vereinbarten Zeitabschnitts für die Miete"
  | .disputed => fact rentPeriodSource "Bemessungszeitabschnitt der Miete ist streitig" .disputed]

def RentCharge.periodPaymentAt (r : RentCharge) : Option Tick :=
  match r.billing with
  | .periodic _ next => if r.afterEachPeriod.established then startOfDayTick next else none
  | _ => none

private def RentCharge.allocatedQuarter (r : RentCharge) (first : Date) : Guard :=
  let next := first.addMonthsClip 3
  .all [.check "Zu dieser Forderung ist ein Kalenderquartal bezeichnet" (quarterStart first),
    r.coversDates first next rentQuarterSource,
    match r.billing with
    | .periodic start finish => .all [
        r.coversDates start finish rentQuarterSource,
        .check "Das Quartal muss den Bemessungszeitabschnitt gerade dieser Mietforderung berühren"
          ((compare start next).isLT && (compare first finish).isLT)]
    | .entireTerm => .top
    | .unknown => gap rentQuarterSource "Das Quartal ist dem Bemessungszeitabschnitt dieser Mietforderung zugeordnet"
    | .disputed => fact rentQuarterSource "Der Bemessungszeitabschnitt dieser Mietforderung ist streitig" .disputed]

def RentCharge.quarterlyLand (r : RentCharge) : Guard := .all [
  r.bound rentQuarterSource,
  (match r.scope.object with
   | .parcel _ => .top
   | .unknown => gap rentQuarterSource "Grundstück als Mietgegenstand"
   | .disputed => fact rentQuarterSource "Grundstück als Mietgegenstand ist streitig" .disputed
   | _ => .bottom),
  .deny (r.shorterLandInterval rentQuarterSource),
  match r.quarterBeginning with
  | some first => r.allocatedQuarter first
  | none => gap rentQuarterSource "Erster Tag des für die Grundstücksmiete maßgeblichen Kalenderquartals"]

private def alignedPaymentCalendar (c : RentCalendar) (r : RentCharge) (source : String) : Guard := .all [
  .check "Zahlungskalender gehört zur Miete und zum konkret bezeichneten örtlichen Kontext"
    (c.period == r.ref && !c.place.isEmpty && !c.countingAssumption.isEmpty),
  fact source "Die belegte kalendarische Werktagsbeurteilung gilt für diese Mietzahlung" c.legallyProperCountingContext]

private def forWorkingDay (c : RentCalendar) (fromDay beforeDay : Date) (already : Nat) (source : String)
    (evaluate : Date → Guard) : Guard :=
  match c.from fromDay beforeDay already c.maxExaminedDays with
  | .found day => evaluate day
  | .undetermined day evidence => fact source s!"Belegte Werktagsbeurteilung für {Deadlines.dateText day}" evidence
  | .exhausted => gap source "Erforderlicher Werktag liegt außerhalb des belegten und untersuchten Kalenders"

def RentCharge.quarterPayment (r : RentCharge) (c : RentCalendar) (test : Date → Guard) : Guard := .all [
  r.quarterlyLand,alignedPaymentCalendar c r rentQuarterSource,
  match r.quarterBeginning with
  | some first =>
    let followingMonth := first.addMonthsClip 3
    forWorkingDay c followingMonth (followingMonth.addMonthsClip 1) 2 rentQuarterSource test
  | none => gap rentQuarterSource "Auf das konkrete Kalenderquartal folgender Monat"]

def RentCharge.roomPayment (r : RentCharge) (c : RentCalendar) (test : Date → Guard) : Guard := .all [
  r.bound rentRoomsSource,alignedPaymentCalendar c r rentRoomsSource,
  (match r.scope.object with
   | .otherRooms _ => .top
   | .unknown => gap rentRoomsSource "Mietvertrag über die konkret bezeichneten Räume"
   | .disputed => fact rentRoomsSource "Räume als Mietgegenstand sind streitig" .disputed
   | _ => .bottom),
  match r.billing with
  | .periodic start next => .all [
      r.coversDates start next rentRoomsSource,
      forWorkingDay c start next 0 rentRoomsSource test]
  | .entireTerm => gap rentRoomsSource "Kalendarischer Beginn und Ende des für die Raummiete maßgeblichen Zeitabschnitts"
  | .unknown => gap rentRoomsSource "Konkret bemessener Zahlungszeitabschnitt"
  | .disputed => fact rentRoomsSource "Zahlungszeitabschnitt für die Raummiete ist streitig" .disputed]

def RentCharge.quarterPaymentDay (r : RentCharge) (c : RentCalendar) : Option Date := do
  if !(r.quarterPayment c fun _ => .top).established then none
  else
    let start ← r.quarterBeginning
    let fromDay := start.addMonthsClip 3
    match c.from fromDay (fromDay.addMonthsClip 1) 2 c.maxExaminedDays with
    | .found day => some day
    | _ => none

def RentCharge.roomLastPaymentDay (r : RentCharge) (c : RentCalendar) : Option Date :=
  if !(r.roomPayment c fun _ => .top).established then none
  else match r.billing with
  | .periodic start next =>
      match c.from start next 0 c.maxExaminedDays with
      | .found day => some day
      | _ => none
  | _ => none

def RentCharge.findings (r : RentCharge) (calendar : Option RentCalendar := none) : List (Branch String) :=
  let subject := r.ref.label
  [emit "579-rent-payable-at-end" [rentEndSource] subject
    "Die Miete ist am rechtlich maßgeblichen Ende der Mietzeit zu entrichten." r.atTermEnd
    r.scope.lease.period.endsBefore,
   emit "579-rent-payable-after-period" [rentPeriodSource] subject
    "Die Miete ist nach Ablauf des konkret bemessenen Zeitabschnitts zu entrichten." r.afterEachPeriod
    r.periodPaymentAt] ++
  calendar.toList.flatMap fun c => [
    emit "579-land-rent-after-quarter" [rentQuarterSource] subject
      (match r.quarterPaymentDay c with
       | some day => s!"Die Grundstücksmiete ist für das bezeichnete Kalenderquartal am {Deadlines.dateText day} zu entrichten."
       | none => "Der erste maßgebliche Werktag nach Ablauf des Kalenderquartals bleibt zu prüfen.")
      (r.quarterPayment c (fun _ => .top)) ((r.quarterPaymentDay c).bind startOfDayTick),
    emit "579-room-rent-section-556b" [rentRoomsSource,LeaseRentPaymentAndRemedies.paymentSource] subject
      (match r.roomLastPaymentDay c with
       | some day => s!"Die Raummiete ist zu Beginn des Zeitabschnitts, spätestens am {Deadlines.dateText day}, zu entrichten."
       | none => "Die rechtlich bestimmte Zahlungszeit für die Raummiete ist nach § 556b Abs. 1 zu prüfen.")
      (r.roomPayment c (fun _ => .top)) ((r.roomLastPaymentDay c).bind startOfDayTick)]

inductive RentMeasure where
  | days | weeks | monthsOrLonger | unknown | disputed
  deriving BEq, Repr

inductive PeriodKind where
  | landRoomDaily | landRoomWeekly | landRoomMonthly | businessRoomQuarterly
  | movableDigitalDaily | movableDigitalLonger
  deriving BEq, Repr

def PeriodKind.source : PeriodKind → String
  | .landRoomDaily => dayLandSource
  | .landRoomWeekly => weekLandSource
  | .landRoomMonthly => monthLandSource
  | .businessRoomQuarterly => businessRoomSource
  | .movableDigitalDaily => dayMovableSource
  | .movableDigitalLonger => longMovableSource

def PeriodKind.extraordinary : PeriodKind → Bool
  | .landRoomMonthly | .businessRoomQuarterly | .movableDigitalLonger => true
  | _ => false

def Scope.landOrNonBusinessRoom (s : Scope) : Guard :=
  match s.object with
  | .parcel _ => .top
  | .otherRooms isBusiness => .deny (fact immovableSource "Der konkret vermietete Raum ist ein Geschäftsraum" isBusiness)
  | .unknown => gap immovableSource "Grundstück oder sonstiger Raum außerhalb der Geschäftsräume"
  | .disputed => fact immovableSource "Grundstück oder sonstiger Raum ist streitig" .disputed
  | _ => .bottom

def Scope.businessRoom (s : Scope) : Guard :=
  match s.object with
  | .otherRooms isBusiness => fact businessRoomSource "Der konkret vermietete Raum ist rechtlich ein Geschäftsraum" isBusiness
  | .unknown => gap businessRoomSource "Geschäftsraum als Mietgegenstand"
  | .disputed => fact businessRoomSource "Art des Raums ist streitig" .disputed
  | _ => .bottom

def Scope.movableOrDigital (s : Scope) : Guard :=
  match s.object with
  | .movable | .digital _ => .top
  | .unknown => gap movableSource "Bewegliche Sache oder digitales Produkt als Mietgegenstand"
  | .disputed => fact movableSource "Bewegliche Sache oder digitales Produkt ist streitig" .disputed
  | _ => .bottom

def Scope.unaffectedDigitalRights (s : Scope) : Guard := .all [
  s.applies s.lease.asOf digitalSource,
  match s.object with
  | .digital consumer => fact digitalSource "Dieser Mietvertrag über das digitale Produkt ist ein Verbrauchervertrag" consumer
  | .unknown => gap digitalSource "Verbrauchervertrag über die Miete digitaler Produkte"
  | .disputed => fact digitalSource "Zuordnung des Verbrauchervertrags über das Digitalprodukt ist streitig" .disputed
  | _ => .bottom]

structure Notice where
  scope : Scope
  statement : Message
  lastDay : Date
  measure : RentMeasure
  calendar : Calendar
  expressesEndingOnStatedDay : Evidence := .unknown
  otherFormRequirementsMet : Evidence := .unknown
  statutoryPeriodApplies : Evidence := .unknown
  ordinarilyTerminable : Evidence := .unknown
  deriving Repr

def Notice.withParties (n : Notice) (issuer recipient source : String) (evaluate : Moment → Tick → Guard) : Guard :=
  let f := n.scope.lease
  .all [
    fact source "Die konkrete Erklärung bringt die Kündigung dieses Mietverhältnisses zum bezeichneten Ablauf zum Ausdruck"
      n.expressesEndingOnStatedDay,
    fact source "Einschlägige eigenständige gesetzliche oder vereinbarte Formanforderungen sind erfüllt"
      n.otherFormRequirementsMet,
    fact source "Für genau diese Kündigung ist die gesetzliche Kündigungsfrist maßgeblich" n.statutoryPeriodApplies,
    n.statement.delivered f.key f.formation.atTime f.asOf issuer recipient source fun receipt time =>
      .all [n.scope.applies time source, f.during time source,
        .check "Die Kündigung geht vor dem bezeichneten Mietablauf zu"
          ((startOfDayTick (n.lastDay.addDays 1)).any (time < ·)),
        evaluate receipt time]]

def Notice.withContractParties (n : Notice) (source : String) (evaluate : Moment → Tick → Guard) : Guard :=
  let f := n.scope.lease.key
  if n.statement.issuer == f.landlord then n.withParties f.landlord f.tenant source evaluate
  else n.withParties f.tenant f.landlord source evaluate

private def Notice.requiresMeasure (n : Notice) (test : RentMeasure → Bool) (source : String) : Guard :=
  match n.measure with
  | .unknown => gap source "Bemessungszeitraum der konkret vereinbarten Miete"
  | .disputed => fact source "Bemessungszeitraum der Miete ist streitig" .disputed
  | known => .check "Bemessung der Miete passt zur geprüften Kündigungsfrist" (test known)

private def firstKnownWorkingDay (c : Calendar) : List Date → Option Date
  | [] => none
  | day :: rest =>
    if day.weekday == .sunday then firstKnownWorkingDay c rest
    else match Deadlines.holidayAt c.holidays c.place day with
    | .no => some day
    | .yes => firstKnownWorkingDay c rest
    | _ => none

def Notice.weeklyDeadline (n : Notice) : Option Date :=
  if n.lastDay.weekday != .saturday then none
  else
    let monday := n.lastDay.addDays (-5)
    firstKnownWorkingDay n.calendar ((List.range 6).map fun offset => monday.addDays (Day.Offset.ofNat offset))

def Notice.parcelMonthEnd (n : Notice) : Guard := .all [
  .check "Der bezeichnete Termin fällt auf das Ende eines Kalendermonats" (n.lastDay == monthEnd n.lastDay),
  match n.scope.object with
  | .parcel commercial =>
    .any [.check "Der Kündigungstermin wahrt das Ende eines Kalendervierteljahres" (quarterEnd n.lastDay),
      .deny (fact quarterRestrictionSource "Das Grundstück ist unbebaut und wird gewerblich genutzt" commercial)]
  | _ => .top]

def Notice.periodAt (n : Notice) (k : PeriodKind) (receipt : Moment) (ordinary : Bool := true) : Guard :=
  let source := k.source
  let daily := .all [n.requiresMeasure (· == .days) source,
    .check "Der Ablauf des folgenden Tages ist seit dem Zugang für das bezeichnete Ende gewahrt"
      (onOrBefore receipt.day (n.lastDay.addDays (-1)))]
  match k with
  | .landRoomDaily => .all [n.scope.landOrNonBusinessRoom,daily]
  | .landRoomWeekly => .all [
      n.scope.landOrNonBusinessRoom,n.requiresMeasure (· == .weeks) source,
      .check "Der bezeichnete Mietablauf fällt auf einen Sonnabend" (n.lastDay.weekday == .saturday),
      n.calendar.scope source,
      match n.weeklyDeadline with
      | some weekday =>
          if weekday == n.lastDay then gap source "Rechtliche Bezugswoche, wenn der erste Werktag bereits der Sonnabend ist"
          else n.calendar.byDay weekday receipt source
      | none => gap source "Erster Werktag der Bezugswoche"]
  | .landRoomMonthly => .all [
      n.scope.landOrNonBusinessRoom,
      (if ordinary then n.requiresMeasure (· == .monthsOrLonger) source else .top),n.parcelMonthEnd,
      n.calendar.third (monthStart (n.lastDay.addMonthsClip (-2))) receipt source]
  | .businessRoomQuarterly => .all [
      n.scope.businessRoom,.check "Der bezeichnete Ablauf ist ein Kalendervierteljahresende" (quarterEnd n.lastDay),
      n.calendar.third ((n.lastDay.addDays 1).addMonthsClip (-6)) receipt source]
  | .movableDigitalDaily => .all [n.scope.movableOrDigital,daily]
  | .movableDigitalLonger => .all [
      n.scope.movableOrDigital,
      (if ordinary then n.requiresMeasure (fun m => m == .weeks || m == .monthsOrLonger) source else .top),
      .check "Der Zugang liegt spätestens am dritten Kalendertag vor dem letzten Miettag"
        (onOrBefore receipt.day (n.lastDay.addDays (-3)))]

def Notice.ordinary (n : Notice) (k : PeriodKind) : Guard := .all [
  fact k.source "Dieses Mietverhältnis kann zu dem bezeichneten Termin ordentlich gekündigt werden" n.ordinarilyTerminable,
  n.withContractParties k.source (fun atTime _ => n.periodAt k atTime)]

def Notice.extraordinaryPeriodAt (n : Notice) (k : PeriodKind) (receipt : Moment) : Guard := .all [
  .check "Nur die in § 580a Abs. 4 bezeichneten Fristen sind außerordentlich mit gesetzlicher Frist anwendbar" k.extraordinary,
  n.periodAt k receipt false]

def Notice.extraordinary (n : Notice) (k : PeriodKind) (ground : String) (legallyAvailable : Evidence) : Guard := .all [
  .check "Andere Rechtsgrundlage des außerordentlichen Rechts ist bezeichnet" !ground.isEmpty,
  fact specialSource "Aus der bezeichneten Rechtsgrundlage besteht ein außerordentliches Kündigungsrecht mit gesetzlicher Frist" legallyAvailable,
  n.withContractParties specialSource (fun atTime _ => n.extraordinaryPeriodAt k atTime)]

structure DeathReview where
  deceased : String
  died : CivilOccurrence
  heir : String
  legallyContinuingAsHeir : Evidence := .unknown
  deriving Repr

inductive DeathParty where
  | heir | landlord
  deriving BEq, Repr

def DeathParty.source : DeathParty → String
  | .heir => deathHeirSource
  | .landlord => deathLandlordSource

structure DeathKnowledge where
  death : String
  party : String
  learned : CivilOccurrence
  actualFirstKnowledge : Evidence := .unknown
  deriving Repr

def DeathReview.bound (d : DeathReview) (n : Notice) (source : String) : Guard := .all [
  .check "Verstorbener Mieter und sein Erbe sind genau dieser fortbestehenden Miete zugeordnet"
    (d.deceased == n.scope.lease.key.tenant && !d.heir.isEmpty && d.heir != d.deceased &&
      d.heir != n.scope.lease.key.landlord),
  n.scope.applies d.died.event.atTime source,n.scope.lease.during d.died.event.atTime source,
  d.died.verifiedThrough n.scope.lease.asOf source "Der Mieter ist im laufenden Mietverhältnis verstorben",
  fact source "Die Erbenstellung und Fortsetzung mit dem konkret bezeichneten Erben sind rechtlich geklärt"
    d.legallyContinuingAsHeir]

def DeathReview.parties (d : DeathReview) (n : Notice) (p : DeathParty) : String × String :=
  match p with
  | .heir => (d.heir,n.scope.lease.key.landlord)
  | .landlord => (n.scope.lease.key.landlord,d.heir)

def DeathReview.exerciseTime (d : DeathReview) (n : Notice) (p : DeathParty) (k : DeathKnowledge)
    (receipt : Moment) (time : Tick) : Guard :=
  let source := p.source
  .all [
    .check "Die Kenntnisakte gehört zum Tod dieses Mieters und zur kündigenden Partei"
      (k.death == d.died.event.name && k.party == (d.parties n p).1),
    (if d.died.event.name == k.learned.event.name || d.died.event.name == n.statement.made.name ||
        k.learned.event.name == n.statement.made.name then
      fact source "Dieselbe Ereigniskennung bezeichnet mehrere Vorgänge aus Tod, Kenntnisnahme und Kündigung" .disputed
    else .top),
    k.learned.verifiedThrough n.scope.lease.asOf source "Konkreter Zeitpunkt der Kenntnis der kündigenden Partei",
    fact source "Der zur Kündigung berechtigten Partei wurde der Tod zu genau dieser Zeit erstmals tatsächlich bekannt"
      k.actualFirstKnowledge,
    .check "Kenntnisnahme liegt ab dem Todeszeitpunkt und spätestens bei Zugang der Kündigung"
      (d.died.event.atTime ≤ k.learned.event.atTime && k.learned.event.atTime ≤ time),
    match (Deadlines.periodEnd k.learned.civil.day .event (.months 1)).toOption with
    | some deadline => n.calendar.byDay deadline.lastDay receipt source
    | none => gap source "Kalendarisches Ende der Monatsfrist ab Kenntnis des Todes"]

def DeathReview.effective (d : DeathReview) (n : Notice) (p : DeathParty) (k : DeathKnowledge) (period : PeriodKind) : Guard :=
  let parties := d.parties n p
  let source := p.source
  .all [d.bound n source,
    n.withParties parties.1 parties.2 source fun receipt time => .all [
      d.exerciseTime n p k receipt time,n.extraordinaryPeriodAt period receipt]]

def Notice.ordinaryFinding (n : Notice) (k : PeriodKind) : Branch String :=
  let sources := match k with
    | .landRoomDaily | .landRoomWeekly => [immovableSource,k.source]
    | .landRoomMonthly => [immovableSource,k.source,quarterRestrictionSource]
    | .businessRoomQuarterly => [k.source]
    | _ => [movableSource,k.source]
  emit "580a-ordinary-notice-period" sources n.scope.lease.key.subject
    "Der rechtlich nachgewiesene Zugang wahrt die für den bezeichneten Mietablauf einschlägige ordentliche Kündigungsfrist."
    (n.ordinary k) (startOfDayTick (n.lastDay.addDays 1))

def Notice.extraordinaryFinding (n : Notice) (k : PeriodKind) (ground : String) (legallyAvailable : Evidence) : Branch String :=
  emit "580a-extraordinary-notice-with-statutory-period" [specialSource,k.source] n.scope.lease.key.subject
    "Das gesetzlich eröffnete außerordentliche Kündigungsrecht ist mit der hierfür bestimmten gesetzlichen Frist ausgeübt."
    (n.extraordinary k ground legallyAvailable) (startOfDayTick (n.lastDay.addDays 1))

def Scope.digitalFinding (s : Scope) : Branch String :=
  emit "580a-digital-consumer-ending-rules-unaffected" [digitalSource] s.lease.key.subject
    "Die für diesen Verbrauchervertrag geltenden Vorschriften über die Beendigung digitaler Produkte bleiben neben den Mietkündigungsfristen unberührt."
    s.unaffectedDigitalRights

def DeathReview.finding (d : DeathReview) (n : Notice) (p : DeathParty) (k : DeathKnowledge) (period : PeriodKind) : Branch String :=
  emit "580-death-notice-with-own-period" [p.source,specialSource,period.source] n.scope.lease.key.subject
    "Die Kündigung durch die bezeichnete Partei wahrt ihre eigene Monatsfrist ab Kenntnis des Todes und die gesetzliche Kündigungsfrist."
    (d.effective n p k period) (startOfDayTick (n.lastDay.addDays 1))

namespace Examples

private def moment (m : Month.Ordinal) (d : Day.Ordinal) (sec : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2031 m d,sec⟩
private def day (m : Month.Ordinal) (d : Day.Ordinal) : Date := (moment m d).day
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def occurrence (label : String) (m : Moment) : Occurrence := ⟨label,tick m,.yes⟩
private def actual (label : String) (m : Moment) : CivilOccurrence := ⟨occurrence label m,m⟩
private def assessed := tick (moment 12 31 86399)
private def key := (⟨"Mietvertrag M39","Objekt L39","Elisa Ober","Marek Voss"⟩ : LeaseObligationsAndRentReduction.LeaseRef)
private def formed := occurrence "Vertragsschluss M39" (moment 1 2)
private def lease (kind : LeaseKind) : LeaseContext :=
  ⟨key,formed,⟨formed.atTime,none,assessed,.yes⟩,assessed,kind,.yes,.yes,.yes⟩
private def parcel : Scope := ⟨lease .otherProperty,.parcel .no⟩
private def commercialParcel : Scope := {parcel with object := .parcel .yes}
private def privateRoom : Scope := ⟨lease .nonResidentialRooms,.otherRooms .no⟩
private def office : Scope := {privateRoom with object := .otherRooms .yes}
private def movable : Scope := ⟨lease .otherProperty,.movable⟩
private def digital : Scope := ⟨lease .otherProperty,.digital .yes⟩
private def finiteMovable : Scope :=
  {movable with lease := {movable.lease with period := {movable.lease.period with endsBefore := some (tick (moment 8 1))}}}
private def calendar : Calendar := ⟨"Bremen",.yes,[
  ⟨day 7 1,"Bremen",.no⟩,⟨day 7 2,"Bremen",.no⟩,⟨day 7 3,"Bremen",.no⟩,
  ⟨day 9 1,"Bremen",.no⟩,⟨day 9 2,"Bremen",.no⟩,⟨day 9 3,"Bremen",.no⟩],.originalDay .yes⟩

private def rentRef : RentRef := ⟨key,"Zahlungsabschnitt Z39","Mietforderung M39-2"⟩
private def wholeRent : RentCharge := ⟨finiteMovable,rentRef,.entireTerm,none,.unknown,.yes,.yes⟩
private def shortParcelRent : RentCharge := ⟨parcel,rentRef,.periodic (day 7 1) (day 8 1),none,.yes,.yes,.yes⟩
private def quarterRent : RentCharge := ⟨parcel,rentRef,.entireTerm,some (day 4 1),.no,.yes,.yes⟩
private def foreignQuarterRent : RentCharge :=
  {quarterRent with billing := .periodic (day 2 1) (day 2 22)}
private def quarterLengthDisputed : RentCharge :=
  {quarterRent with billing := .periodic (day 4 1) (day 7 1), shorterLandPeriods := .yes}
private def roomRent : RentCharge := ⟨office,rentRef,.periodic (day 7 1) (day 8 1),none,.unknown,.yes,.yes⟩
private def payCalendar : RentCalendar :=
  ⟨rentRef,"Bremen","Für diese Zahlung maßgebliche Werktage",.yes,
    [⟨day 7 1,.yes⟩,⟨day 7 2,.yes⟩,⟨day 7 3,.yes⟩],7⟩

private def notice (s : Scope) (measure : RentMeasure) (received : Moment) (last : Date)
    (actor : String := key.landlord) (recipient : String := key.tenant) (label : String := "Kündigung K39") : Notice :=
  let reached := tick received
  let sent := reached - 3600
  ⟨s,⟨key,formed.atTime,⟨label,sent,.yes⟩,actor,recipient,.occurred received,
      some (.assessed ⟨label,recipient,⟨sent,reached,.yes,.yes⟩,.yes⟩)⟩,
    last,measure,calendar,.yes,.yes,.yes,.yes⟩
private def daily := notice privateRoom .days (moment 9 1 23400) (day 9 2)
private def weekly := notice privateRoom .weeks (moment 9 1) (day 9 6)
private def monthly := notice parcel .monthsOrLonger (moment 9 3 86399) (day 11 30)
private def commercialMonthly := notice commercialParcel .monthsOrLonger (moment 10 1) (day 12 31)
private def business := notice office .days (moment 7 3 86399) (day 12 31)
private def device := notice movable .weeks (moment 9 7 86399) (day 9 10)
private def digitalDaily := notice digital .days (moment 9 1 23400) (day 9 2)
private def death : DeathReview := ⟨key.tenant,actual "Tod des Mieters T39" (moment 8 1), "Ada Voss",.yes⟩
private def heirKnows : DeathKnowledge :=
  ⟨death.died.event.name,death.heir,actual "Kenntnis der Erbin" (moment 8 20),.yes⟩
private def landlordKnows : DeathKnowledge :=
  ⟨death.died.event.name,key.landlord,actual "Kenntnis der Vermieterin" (moment 8 1),.yes⟩
private def heirNotice := notice parcel .monthsOrLonger (moment 9 2) (day 11 30) death.heir key.landlord
private def landlordNotice := notice parcel .monthsOrLonger (moment 9 2) (day 11 30) key.landlord death.heir
private def landlordTimely := notice parcel .monthsOrLonger (moment 9 1 86399) (day 11 30) key.landlord death.heir
private def conflictingDeathNotice :=
  notice parcel .monthsOrLonger (moment 9 2) (day 11 30) death.heir key.landlord death.died.event.name
private def conflictingDeathKnowledge := {heirKnows with learned.event.name := death.died.event.name}
private def undecided (g : Guard) : Bool := !(g.established || g.established false)

set_option maxHeartbeats 29000000
set_option maxRecDepth 21000

theorem rents_at_end_by_period_after_quarter_and_for_rooms_are_distinct :
    wholeRent.atTermEnd.established ∧ wholeRent.afterEachPeriod.established false ∧
    shortParcelRent.periodPaymentAt = some (tick (moment 8 1)) ∧
    quarterRent.quarterPaymentDay payCalendar = some (day 7 1) ∧
    quarterRent.atTermEnd.established false ∧
    shortParcelRent.quarterPaymentDay payCalendar = none ∧
    ({quarterRent with quarterBeginning := some (PlainDate.ofYearMonthDayClip 2030 10 1)}.quarterlyLand).established false ∧
    roomRent.roomLastPaymentDay payCalendar = some (day 7 3) ∧
    roomRent.roomLastPaymentDay {payCalendar with calendarDays := []} = none := by decide

theorem immovable_ordinary_periods_use_distinct_time_units_and_business_quarters :
    (daily.ordinary .landRoomDaily).established ∧
    ({daily with lastDay := day 9 1}.ordinary .landRoomDaily).established false ∧
    (weekly.ordinary .landRoomWeekly).established ∧
    ((notice privateRoom .weeks (moment 9 2) (day 9 6)).ordinary .landRoomWeekly).established false ∧
    (monthly.ordinary .landRoomMonthly).established ∧
    ({monthly with scope := commercialParcel}.ordinary .landRoomMonthly).established false ∧
    (commercialMonthly.ordinary .landRoomMonthly).established ∧
    (business.ordinary .businessRoomQuarterly).established ∧
    ({business with lastDay := day 11 30}.ordinary .businessRoomQuarterly).established false := by decide

theorem movable_and_digital_days_preserve_consumer_rights_and_limit_extraordinary_periods :
    (digitalDaily.ordinary .movableDigitalDaily).established ∧
    (device.ordinary .movableDigitalLonger).established ∧
    ((notice movable .weeks (moment 9 8) (day 9 10)).ordinary .movableDigitalLonger).established false ∧
    digital.unaffectedDigitalRights.established ∧
    (digitalDaily.extraordinary .movableDigitalDaily "besonderes Recht" .yes).established false ∧
    ((notice digital .days (moment 9 1) (day 9 4)).extraordinary .movableDigitalLonger "besonderes Recht" .yes).established ∧
    (device.extraordinary .movableDigitalLonger "besonderes Recht" .yes).established ∧
    (business.extraordinary .businessRoomQuarterly "besonderes Recht" .yes).established ∧
    ({monthly with measure := .weeks}.extraordinary .landRoomMonthly "besonderes Recht" .yes).established ∧
    (monthly.extraordinary .landRoomMonthly "besonderes Recht" .no).established false := by decide

theorem each_death_notice_uses_the_issuing_partys_knowledge_and_proper_receipt :
    (death.effective heirNotice .heir heirKnows .landRoomMonthly).established ∧
    (death.effective landlordTimely .landlord landlordKnows .landRoomMonthly).established ∧
    (death.effective landlordNotice .landlord landlordKnows .landRoomMonthly).established false ∧
    (death.effective landlordNotice .landlord heirKnows .landRoomMonthly).established false ∧
    (death.effective heirNotice .heir {heirKnows with actualFirstKnowledge := .unknown} .landRoomMonthly).established = false ∧
    (death.effective heirNotice .heir {heirKnows with actualFirstKnowledge := .unknown} .landRoomMonthly).established false = false ∧
    (death.effective {landlordTimely with statement := {landlordTimely.statement with recipient := key.tenant}}
      .landlord landlordKnows .landRoomMonthly).established false := by decide

theorem quarter_due_date_uses_the_bound_interval_and_calendar_length :
    ({quarterLengthDisputed with shorterLandPeriods := .unknown}.quarterPaymentDay payCalendar) = some (day 7 1) ∧
    foreignQuarterRent.quarterPaymentDay payCalendar = none ∧
    undecided quarterLengthDisputed.afterEachPeriod ∧
    quarterLengthDisputed.quarterPaymentDay payCalendar = none ∧
    ({shortParcelRent with billing := .periodic (day 1 31) (day 4 30), shorterLandPeriods := .unknown}.periodPaymentAt) =
      some (tick (moment 4 30)) := by decide

theorem conflicted_identity_of_death_knowledge_or_notice_leaves_exercise_open :
    undecided (death.effective heirNotice .heir conflictingDeathKnowledge .landRoomMonthly) ∧
    undecided (death.effective conflictingDeathNotice .heir heirKnows .landRoomMonthly) := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"OLT-" ++ id,description,findings,some assessed,[],[]⟩

def cases : List PackageCase := [
  demo "579-BEWEGLICHE-SACHE-MIETENDE" "Die Miete ist für die Mietzeit insgesamt bemessen. Der rechtlich bestimmte Mietablauf ist belegt."
    wholeRent.findings,
  demo "579-GRUNDSTUECK-MONATSABSCHNITT" "Die Grundstücksmiete ist für einen kürzeren Zeitabschnitt als ein Kalenderquartal bemessen."
    (shortParcelRent.findings (some payCalendar)),
  demo "579-GRUNDSTUECK-QUARTALSZAHLUNG" "Für das zweite Kalenderquartal ist keine kürzere Mietbemessung vorgesehen. Die Akte belegt den ersten maßgeblichen Werktag im Juli."
    (quarterRent.findings (some payCalendar)),
  demo "579-FREMDES-QUARTAL" "Die Mietforderung betrifft einen Abschnitt im Februar. Die Akte benennt als Zahlungsquartal dennoch April bis Juni."
    (foreignQuarterRent.findings (some payCalendar)),
  demo "579-BEMESSUNG-WIDERSPRUCH" "Die Miete ist für April bis Juni bemessen. Die Akte bezeichnet genau diesen Abschnitt zugleich als kürzer als ein Vierteljahr."
    (quarterLengthDisputed.findings (some payCalendar)),
  demo "579-RAUM-DRITTER-WERKTAG" "Für einen sonstigen Raum beginnt der vereinbarte Mietabschnitt am 1. Juli. Die ersten drei Zahlungswerktage sind belegt."
    (roomRent.findings (some payCalendar)),
  demo "579-RAUM-KALENDER-OFFEN" "Die Zahlungszeit soll für den sonstigen Raum bestimmt werden. Der örtlich maßgebliche Zahlungswerktagskalender fehlt."
    (roomRent.findings (some {payCalendar with calendarDays := []})),
  demo "580-ERBIN-EIGENE-KENNTNISFRIST" "Die Erbin erfährt später als die Vermieterin vom Tod. Ihre Kündigung geht innerhalb ihrer Monatsfrist nachweislich der Vermieterin zu."
    [death.finding heirNotice .heir heirKnows .landRoomMonthly],
  demo "580-VERMIETERIN-RECHTZEITIG" "Die Vermieterin kündigt gegenüber der Erbin. Der Zugang erfolgt am letzten Tag ihrer eigenen Monatsfrist."
    [death.finding landlordTimely .landlord landlordKnows .landRoomMonthly],
  demo "580-VERMIETERIN-EIGENE-FRIST-VERSTRICHEN" "Die Kündigung der Vermieterin geht am 2. September zu. Ihre Kenntnis ist am 1. August belegt."
    [death.finding landlordNotice .landlord landlordKnows .landRoomMonthly],
  demo "580-ERBIN-KENNTNIS-OFFEN" "Die Kündigung der Erbin liegt vor. Wann sie erstmals tatsächlich vom Tod erfahren hat, bleibt offen."
    [death.finding heirNotice .heir {heirKnows with actualFirstKnowledge := .unknown} .landRoomMonthly],
  demo "580-ERBIN-KENNTNIS-EREIGNISKENNUNG-WIDERSPRUCH" "Tod und spätere Kenntnisnahme der Erbin tragen dieselbe Ereigniskennung."
    [death.finding heirNotice .heir conflictingDeathKnowledge .landRoomMonthly],
  demo "580-ERBIN-KUENDIGUNG-EREIGNISKENNUNG-WIDERSPRUCH" "Tod und spätere Kündigung der Erbin tragen dieselbe Ereigniskennung."
    [death.finding conflictingDeathNotice .heir heirKnows .landRoomMonthly],
  demo "580A-RAUM-TAGESMIETE" "Beim nicht geschäftlichen Raum mit Tagesmiete geht die Kündigung am Tag vor dem gewünschten Ablauf zu."
    [daily.ordinaryFinding .landRoomDaily],
  demo "580A-RAUM-WOCHENMIETE" "Beim nicht geschäftlichen Raum mit Wochenmiete geht die Kündigung am ersten Werktag der Bezugswoche ein."
    [weekly.ordinaryFinding .landRoomWeekly],
  demo "580A-GRUNDSTUECK-MONATSMIETE" "Die Kündigung zum Ablauf des übernächsten Monats geht am dritten bestätigten Werktag des Bezugsmonats zu."
    [monthly.ordinaryFinding .landRoomMonthly],
  demo "580A-GEWERBEGRUNDSTUECK-FALSCHES-ENDE" "Das unbebaute Grundstück wird gewerblich genutzt. Als Ablauf wird ein Monatstermin außerhalb eines Kalenderquartalsendes bezeichnet."
    [{monthly with scope := commercialParcel}.ordinaryFinding .landRoomMonthly],
  demo "580A-GEWERBEGRUNDSTUECK-QUARTALSENDE" "Die Kündigung des gewerblich genutzten unbebauten Grundstücks geht rechtzeitig für das Ende des vierten Kalenderquartals zu."
    [commercialMonthly.ordinaryFinding .landRoomMonthly],
  demo "580A-GESCHAEFTSRAUM-QUARTALSFRIST" "Eine Geschäftsraummiete wird am dritten Werktag des Ausgangsquartals zum Ablauf des nächsten Kalenderquartals gekündigt."
    [business.ordinaryFinding .businessRoomQuarterly],
  demo "580A-DIGITAL-TAGESMIETE" "Die Kündigung der Tagesmiete des digitalen Produkts geht einen Tag vor Ablauf zu. Gesonderte Verbraucherrechte bleiben prüfbar."
    [digitalDaily.ordinaryFinding .movableDigitalDaily,digital.digitalFinding],
  demo "580A-SACHE-DREI-KALENDERTAGE" "Die wöchentlich bemessene Miete der beweglichen Sache wird am dritten Kalendertag vor dem letzten Miettag gekündigt."
    [device.ordinaryFinding .movableDigitalLonger],
  demo "580A-AUSSERORDENTLICHE-GESETZLICHE-FRIST" "Eine eigenständig belegte außerordentliche Kündigung der Wochenmiete ist mit gesetzlicher Frist ausgeübt."
    [device.extraordinaryFinding .movableDigitalLonger "gesetzlicher außerordentlicher Grund" .yes],
  demo "580A-AUSSERORDENTLICH-BEI-TAGESMIETE" "Die Tagesmiete eines digitalen Produkts wird aus einem eigenständig belegten Grund außerordentlich mit gesetzlicher Frist gekündigt."
    [(notice digital .days (moment 9 1) (day 9 4)).extraordinaryFinding .movableDigitalLonger "gesetzlicher außerordentlicher Grund" .yes]]

end Examples

def package : Package := ⟨"other-lease-times","Zahlungszeit, Todesfallkündigung und Fristen anderer Mietverhältnisse (§§ 579–580a BGB)",Examples.cases⟩

end GermanLegalLean.BGB.OtherLeaseTimes
