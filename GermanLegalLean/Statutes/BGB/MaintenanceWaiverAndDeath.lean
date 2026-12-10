import GermanLegalLean.Statutes.BGB.MaintenanceArrears

namespace GermanLegalLean.BGB.MaintenanceWaiverAndDeath

open MaintenancePerformance (DatedClaimEvent atOrBefore)
open MaintenanceArrears (RecoveryKind)
open RelativeSupport (AtClaim Review Measured)
open Deadlines (Date)
open FamilySupport (fact gap)
open Obligations (Datum)

abbrev waiverSource := "bgb.1614.1.1.prohibition-of-waiver-for-future-maintenance"
abbrev advance760Source := "bgb.1614.2.1.renewed-need-prepayment-limited-to-section-760-period"
abbrev chosenPeriodSource := "bgb.1614.2.1.if-debtor-determined-period-only-reasonable-period"
abbrev extinctionSource := "bgb.1615.1.1.maintenance-extinguishes-on-death-of-either-party"
abbrev accruedSource := "bgb.1615.1.1.preserved-past-performance-or-damages"
abbrev matureAdvanceSource := "bgb.1615.1.1.preserved-prepayable-amount-already-due-at-death"
abbrev burialSource := "bgb.1615.2.1.debtor-bears-funeral-costs-to-extent-unrecoverable-from-heir"

structure WaiverAttempt where
  context : AtClaim
  waiver : DatedClaimEvent
  targetDay : Date
  targetCalendarDayBelongsToThisClaim : Evidence := .unknown
  waiverCoversThisVeryPart : Evidence := .unknown
  afterWaiverAtSameTime : Evidence := .unknown
  deriving Repr

def WaiverAttempt.prohibited (a : WaiverAttempt) (r : Review) (b : MaintenancePerformance.Basis) : Guard :=
  if !a.context.matches r then gap waiverSource "Geprüfter Verzicht betrifft genau diesen Anspruchsteil und Zeitpunkt"
  else
    let bound := Guard.all [b.owed r waiverSource,a.waiver.bound r waiverSource "Tatsächlich erklärter oder vereinbarter Verzicht",
      fact waiverSource "Der geprüfte Leistungszeitpunkt ist für diesen Unterhaltsteil dem beurteilten Kalendertag zugeordnet"
        a.targetCalendarDayBelongsToThisClaim,
      fact waiverSource "Die konkrete Verzichtsregel umfasst den genau ausgewiesenen Teil der gesetzlichen Unterhaltspflicht"
        a.waiverCoversThisVeryPart]
    if !bound.established then bound
    else .all [bound,
      if a.waiver.event.atTime == r.claimedAt && a.waiver.date == a.targetDay then
        fact waiverSource "Der rechtliche Zielzeitpunkt liegt bei der gemeinsamen Marke nach dem beurteilten Verzicht" a.afterWaiverAtSameTime
      else .check "Der erfasste Unterhalt liegt bezogen auf den konkret festgestellten Verzicht in der Zukunft"
        (atOrBefore a.waiver.date a.targetDay && a.waiver.event.atTime < r.claimedAt)]

inductive PrepaymentPeriod where
  | ordinaryMoneyRent (firstDay : Date) (usesThreeMonthsFromThisDate : Evidence)
  | ordinaryOtherRent (firstDay lastDay : Date) (basis : String) (periodFollowsFromTheKindAndPurpose : Evidence)
  | debtorDetermined (firstDay lastDay : Date) (determination : DatedClaimEvent)
      (debtorHadToChooseThePeriod : Evidence) (resultingPeriodReasonableHere : Evidence)
  | unknown | disputed
  deriving Repr

structure PrepaymentReview where
  context : AtClaim
  paid : DatedClaimEvent
  renewedNeed : DatedClaimEvent
  claimedDay : Date
  claimedDayLegallyAssigned : Evidence := .unknown
  effectInExactClaimWasPrepayment : Evidence := .unknown
  concretelyCoversThisPortion : Evidence := .unknown
  renewedNeedOfThisRecipient : Evidence := .unknown
  chosenPeriod : PrepaymentPeriod
  deriving Repr

private def PrepaymentReview.withPeriod (a : PrepaymentReview) (r : Review) (next : Date → Date → Guard) : Guard :=
  match a.chosenPeriod with
  | .ordinaryMoneyRent first useRule => .all [
    fact advance760Source "Für die konkret vorausgezahlte Geldrente gilt die gesetzliche Dreimonatsspanne ab dem bestimmten Beginn" useRule,
    match Deadlines.periodEnd first .dayStart (.months 3) with
    | .ok value => next first value.lastDay
    | .error _ => gap advance760Source "Konkretes Ende des kalendarisch zu ermittelnden Dreimonatsabschnitts"]
  | .ordinaryOtherRent first last basis duration => .all [
    .check "Beschaffenheit und Zweck der konkret bezeichneten anderen Rente sind für den Zeitraum geprüft" !basis.isEmpty,
    fact advance760Source "Der konkrete angemessene Zeitraum folgt aus Beschaffenheit und Zweck genau dieser anderen Rente" duration,
    next first last]
  | .debtorDetermined first last determination entrusted reasonable =>
    let exact := determination.bound r chosenPeriodSource "Tatsächliche und zugeordnete Bestimmung des Schuldners über den Vorausleistungszeitraum"
    if !exact.established then exact
    else if determination.event.name == a.paid.event.name &&
        (determination.event.atTime != a.paid.event.atTime || determination.date != a.paid.date) then
      fact chosenPeriodSource "Bestimmung und geleistete Vorauszahlung sind mit derselben Kennung an zeitlich widersprüchlichen Marken belegt" .disputed
    else .all [exact,
      .check "Die Bestimmung betrifft die als Vorausleistung zugeordnete Zahlung und war zum von ihr gewählten Beginn wirksam"
        (atOrBefore determination.date a.paid.date && atOrBefore determination.date first && determination.event.atTime ≤ a.paid.event.atTime),
      fact chosenPeriodSource "Genau dieser unterhaltspflichtigen Person stand die Bestimmung des konkreten Zeitabschnitts zu" entrusted,
      fact chosenPeriodSource "Der konkret bestimmte Zeitabschnitt ist unter den rechtlich geprüften Umständen angemessen" reasonable,
      next first last]
  | .unknown => gap advance760Source "Rechtlich benennbare Art und Dauer des Vorausleistungsabschnitts"
  | .disputed => fact advance760Source "Rechtlich bestimmender Vorausleistungsabschnitt ist streitig" .disputed

def PrepaymentReview.stillDischarges (a : PrepaymentReview) (r : Review) (b : MaintenancePerformance.Basis) : Guard :=
  if !a.context.matches r then gap advance760Source "Vorausleistung und erneuter Bedarf sind für denselben Unterhaltsteil zu prüfen"
  else
    let base := Guard.all [b.owed r advance760Source,
      a.paid.bound r advance760Source "Tatsächlich erbrachte konkret zugeordnete Vorausleistung",
      a.renewedNeed.bound r advance760Source "Tatsächliche erneute Bedürftigkeit des konkret Berechtigten",
      fact advance760Source "Die geleistete Zahlung oder Zuwendung ist rechtlich gerade eine Vorausleistung für diesen Unterhaltsanspruch"
        a.effectInExactClaimWasPrepayment,
      fact advance760Source "Die tatsächlich geleistete Vorausleistung erfasst diesen konkret beurteilten Unterhaltsteil" a.concretelyCoversThisPortion,
      fact advance760Source "Die Bedürftigkeit ist für genau diese berechtigte Person erneut entstanden" a.renewedNeedOfThisRecipient,
      fact advance760Source "Der geprüfte Kalendertag gehört zu genau diesem Unterhaltsteil" a.claimedDayLegallyAssigned]
    if !base.established then base
    else if a.paid.event.name == a.renewedNeed.event.name then
      fact advance760Source "Vorausleistung und spätere erneute Bedürftigkeit sind mit derselben Ereigniskennung belegt" .disputed
    else .all [base,
      .check "Die tatsächliche Vorausleistung liegt vor der erneuten Bedürftigkeit und diese vor oder beim geprüften Unterhaltsteil"
        (a.paid.event.atTime < a.renewedNeed.event.atTime && a.renewedNeed.event.atTime ≤ r.claimedAt &&
          atOrBefore a.paid.date a.renewedNeed.date && atOrBefore a.renewedNeed.date a.claimedDay),
      a.withPeriod r fun first last =>
        .check "Der für genau den konkreten Anspruch beurteilte Tag liegt innerhalb des rechtlich einschlägigen Vorausleistungsabschnitts"
          (atOrBefore a.paid.date first && atOrBefore first a.claimedDay && atOrBefore a.claimedDay last)]

inductive DeceasedParty where | claimant | debtor
  deriving BEq, Repr

structure PartyDeath where
  context : AtClaim
  side : DeceasedParty
  person : String
  death : DatedClaimEvent
  establishedDeathOfThisParty : Evidence := .unknown
  deriving Repr

def PartyDeath.occurred (d : PartyDeath) (r : Review) (source : String) : Guard :=
  if !d.context.matches r then gap source "Todesfall ist genau diesem konkret geprüften Unterhaltsanspruch zugeordnet"
  else .all [r.bound source,d.death.bound r source "Konkret überprüfter Sterbefall",
    .check "Die verstorbene Person ist in der rechtlich bezeichneten Rolle Partei dieses Unterhaltsanspruchs"
      (d.person == (if d.side == .claimant then r.key.creditor else r.key.debtor)),
    fact source "Die konkret betrachtete Partei ist tatsächlich zu diesem Zeitpunkt verstorben" d.establishedDeathOfThisParty]

structure PastPortion where
  context : AtClaim
  portionDay : Date
  kind : RecoveryKind
  owedPerformanceOrDamagesForThisEarlierPart : Evidence := .unknown
  legallyPastByDeathAtSharedMarker : Evidence := .unknown
  deriving Repr

structure PayableInAdvance where
  context : AtClaim
  dueDay : Date
  dutyInAdvanceForExactlyThisPortion : Evidence := .unknown
  dueAtTheMomentOfDeathIfSameDay : Evidence := .unknown
  noSeparatePreservedPastClaimForThisPart : Evidence := .unknown
  deriving Repr

inductive StatusAtDeath where
  | ordinaryFuture (context : AtClaim) (payingTime : Date) (outsideBothPreservationRules : Evidence)
  | past (arrears : PastPortion)
  | dueInAdvance (advance : PayableInAdvance)
  | unknown | disputed
  deriving Repr

def StatusAtDeath.preserves (s : StatusAtDeath) (d : PartyDeath) (r : Review) : Guard :=
  match s with
  | .ordinaryFuture context day outside =>
    if !context.matches r then gap extinctionSource "Der nicht erhaltene Unterhaltsteil ist dem konkreten Sterbefall zugeordnet"
    else
      let deceased := d.occurred r extinctionSource
      if !deceased.established then deceased
      else if day == d.death.date || !atOrBefore d.death.date day then
        gap extinctionSource "Der beurteilte Leistungstag bestätigt die angegebene Einordnung als künftiger Anspruchsteil noch nicht"
      else match outside with
        | .yes => .all [deceased,.check "Eine der beiden konkret geprüften Erhaltungsregeln besteht für diesen künftigen Unterhaltsteil" false]
        | .disputed => fact extinctionSource "Die tatsächliche Einordnung in die gesetzlichen Erhaltungsregeln ist streitig" .disputed
        | _ => gap extinctionSource "Es ist für genau diesen Unterhaltsteil noch zu ermitteln, ob eine der gesetzlichen Erhaltungsregeln gilt"
  | .past p =>
    if !p.context.matches r then gap accruedSource "Vergangenheitsposition gehört gerade zu diesem Unterhalt und Sterbefall"
    else .all [d.occurred r accruedSource,
      if p.portionDay == d.death.date then
        fact accruedSource "Die nach Datum gleiche Teilposition war beim tatsächlichen Todesereignis bereits ein Anspruch für die Vergangenheit"
          p.legallyPastByDeathAtSharedMarker
      else .check "Die konkret zugeordnete Unterhaltsposition gehört zur Zeit vor dem tatsächlichen Todesereignis" (atOrBefore p.portionDay d.death.date),
      fact accruedSource (match p.kind with
        | .performance => "Die erfasste Erfüllungsforderung für die Zeit vor dem Tod besteht konkret noch"
        | .damagesForNonPerformance => "Der konkret zugeordnete Anspruch auf Ersatz wegen Nichterfüllung für die Vergangenheit besteht noch")
        p.owedPerformanceOrDamagesForThisEarlierPart]
  | .dueInAdvance a =>
    if !a.context.matches r then gap matureAdvanceSource "Fällige Vorausleistung ist an genau diese Unterhaltsposition und den Sterbefall gebunden"
    else .all [d.occurred r matureAdvanceSource,
      fact matureAdvanceSource "Genau der beurteilte Unterhaltsteil gehört zu den rechtlich im Voraus zu bewirkenden Leistungen"
        a.dutyInAdvanceForExactlyThisPortion,
      if a.dueDay == d.death.date then
        fact matureAdvanceSource "Die beurteilte Vorausleistung war zum tatsächlichen Todeszeitpunkt am gleichen Kalendertag bereits fällig"
          a.dueAtTheMomentOfDeathIfSameDay
      else .check "Die konkret beurteilte Vorausleistung ist schon vor dem Tod rechtlich fällig geworden" (atOrBefore a.dueDay d.death.date)]
  | .unknown => gap extinctionSource "Rechtliche Einordnung des konkreten Anspruchsteils beim Tod"
  | .disputed => fact extinctionSource "Rechtliche Einordnung des konkreten Anspruchsteils beim Tod ist streitig" .disputed

def StatusAtDeath.extinguishes (s : StatusAtDeath) (d : PartyDeath) (r : Review) (b : MaintenancePerformance.Basis) : Guard :=
  let established := Guard.all [d.occurred r extinctionSource,b.owed r extinctionSource]
  if !established.established then established
  else
    match s with
    | .ordinaryFuture .. => .all [established,.deny (s.preserves d r)]
    | .past _ =>
      let saved := s.preserves d r
      if saved.established then .deny saved
      else if saved.established false then gap extinctionSource "Andere Erhaltungsgründe sind für die nicht bestätigte Vergangenheitsposition zu prüfen"
      else saved
    | .dueInAdvance a =>
      let saved := s.preserves d r
      if saved.established then .deny saved
      else if a.dutyInAdvanceForExactlyThisPortion == .yes && saved.established false then .all [established,.deny saved,
        fact extinctionSource "Neben der bei Tod noch nicht fälligen Vorausleistung besteht für diesen Teil keine eigenständig erhaltene Vergangenheitsforderung"
          (if a.noSeparatePreservedPastClaimForThisPart == .no then .unknown else a.noSeparatePreservedPastClaimForThisPart)]
      else if saved.established false then gap extinctionSource "Weiterer möglicher Erhaltungsgrund neben der konkret nicht passenden Vorausleistung"
      else saved
    | .unknown | .disputed => s.preserves d r

structure FuneralGap where
  context : AtClaim
  deceased : String
  assignedFuneral : String
  applicableCosts : Measured
  recoverableFromHeir : Measured
  confirmedObtainingTheseCostsFromTheActualHeir : Evidence := .unknown
  sameCostsAndExactPersonForBothParts : Evidence := .unknown
  deriving Repr

def FuneralGap.withUnobtainable (a : FuneralGap) (r : Review) (deceased source : String) (next : Nat → Guard) : Guard :=
  if !a.context.matches r || a.deceased != deceased then gap source "Beerdigung und vom Erben erlangbare Zahlung betreffen genau den beurteilten Sterbefall"
  else
    let base := Guard.all [
      .check "Die konkrete Bestattung ist als eigener Vorgang bezeichnet" !a.assignedFuneral.isEmpty,
      a.applicableCosts.checked r source "Rechtlich erfasste Kosten genau dieser Beerdigung",
      a.recoverableFromHeir.checked r source "Rechtlich und tatsächlich von dem Erben zu erlangender Teil derselben Bestattungskosten",
      fact source "Die im geprüften Fall zu erlangende Zahlung des für diese Bestattung rechtlich maßgeblichen Erben ist überprüft"
        a.confirmedObtainingTheseCostsFromTheActualHeir,
      fact source "Kosten und erlangbarer Teil betreffen dieselbe konkrete Beerdigung und den gleichen Schuldumfang"
        a.sameCostsAndExactPersonForBothParts]
    if !base.established then base
    else if a.recoverableFromHeir.cents > a.applicableCosts.cents then
      fact source "Vom Erben zu erlangende Zahlung liegt über den tatsächlich geprüften Kosten derselben Beerdigung" .disputed
    else .all [base,next (a.applicableCosts.cents - a.recoverableFromHeir.cents)]

def PartyDeath.withBurialCostDuty (d : PartyDeath) (a : FuneralGap) (r : Review) (b : MaintenancePerformance.Basis) (next : Nat → Guard) : Guard :=
  .all [d.occurred r burialSource,b.owed r burialSource,
    .check "Die konkret berechtigte Person ist verstorben" (d.side == .claimant),
    a.withUnobtainable r d.person burialSource fun residual => .all [
      .check "Ein rechtlich einschlägiger Teil der Bestattungskosten ist vom Erben nicht zu erlangen" (residual > 0),next residual]]

end GermanLegalLean.BGB.MaintenanceWaiverAndDeath
