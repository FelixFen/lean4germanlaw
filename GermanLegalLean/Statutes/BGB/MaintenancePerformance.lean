import GermanLegalLean.Statutes.BGB.RelativeSupport
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.MaintenancePerformance

open Deadlines (Date)
open Std.Time (PlainDate)
open RelativeSupport (AtClaim Review Kinship NeedReview CapacityReview AgeEvidence Measured)
open FamilySupport (fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev cashSource := "bgb.1612.1.1.periodic-maintenance-in-money"
abbrev alternativeSource := "bgb.1612.1.2.debtor-can-request-other-performance-for-special-reasons"
abbrev parentSource := "bgb.1612.2.1.parents-determine-method-and-advance-period-for-unmarried-child"
abbrev householdSource := "bgb.1612.2.2.parent-without-personal-custody-only-for-child-in-parent-household"
abbrev advanceSource := "bgb.1612.3.1.periodic-money-maintenance-monthly-in-advance"
abbrev deathMonthSource := "bgb.1612.3.2.full-month-still-owed-if-recipient-dies-in-it"

def monthBeginning (d : Date) : Date := PlainDate.ofYearMonthDayClip d.year d.month 1

def sameMonth (a b : Date) : Bool := a.year == b.year && a.month == b.month

def atOrBefore (a b : Date) : Bool := (compare a b).isLE

structure DatedClaimEvent where
  context : AtClaim
  event : Occurrence
  date : Date
  establishedCalendarDateOfThisEvent : Evidence := .unknown
  deriving Repr

def DatedClaimEvent.bound (d : DatedClaimEvent) (r : Review) (source label : String) : Guard :=
  if !d.context.matches r then gap source (label ++ " betrifft genau diesen Unterhaltsanspruch und seine Bezugszeit")
  else .all [
    .check (label ++ " ist konkret identifiziert") !d.event.name.isEmpty,
    d.event.observed r.examinedAt (label ++ " hat tatsächlich stattgefunden") [source],
    fact source (label ++ " ist dem festgestellten Kalendertag zugeordnet") d.establishedCalendarDateOfThisEvent]

structure ClaimMonth where
  context : AtClaim
  insideMonth : Date
  confirmedCalendarAssignment : Evidence := .unknown
  deriving Repr

def ClaimMonth.bound (m : ClaimMonth) (r : Review) (source : String) : Guard :=
  if !m.context.matches r then gap source "Kalendermonat gehört zu genau diesem Anspruchsteil und Bezugszeitpunkt"
  else fact source "Genau dieser Monat ist rechtlich der beurteilte Leistungsmonat" m.confirmedCalendarAssignment

inductive Basis where
  | relative (k : Kinship) (need : NeedReview) (capacity : CapacityReview)
      (thisPositivePartFollowsFromTheseOrdinaryRequirements : Evidence)
  | determined (context : AtClaim) (legalBasis : String) (positivelyAdjudicatedOrOtherwiseLegallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

def Basis.owed (b : Basis) (r : Review) (source : String) : Guard := .all [r.bound source,
  match b with
  | .relative k n a connects => .all [n.needy k r,
    (match a.ordinaryPayable n k r with
     | some cents => .check "Der beurteilte Teil führt nach der geprüften gewöhnlichen Leistungsfähigkeit zu positivem Unterhalt" (cents > 0)
     | none => gap source "Unterhaltsrelevante Leistungsfähigkeit und bezifferbarer positiver Teil sind für diese Akte offen"),
    fact source "Die durch die ausgeführten Bedarfs- und Leistungsfähigkeitsvoraussetzungen belegte Pflicht betrifft genau diesen Unterhaltsteil" connects]
  | .determined a reason legally => if !a.matches r || reason.isEmpty then
      gap source "Eigenständige rechtliche Feststellung betrifft entweder eine andere Position oder hat noch keinen bestimmbaren Rechtsgrund"
    else fact source s!"Genau der beurteilte Unterhalt wurde auf der bezeichneten Rechtsgrundlage ({reason}) rechtlich festgestellt" legally
  | .unknown => gap source "Konkrete gesetzliche Unterhaltspflicht dem Grunde nach ist offen"
  | .disputed => fact source "Konkrete gesetzliche Unterhaltspflicht dem Grunde nach ist streitig" .disputed]

inductive PerformanceMethod where
  | periodicCash | other (specification : String)
  deriving BEq, Repr

def PerformanceMethod.identified : PerformanceMethod → Bool
  | .periodicCash => true
  | .other description => !description.isEmpty

structure AlternativeRequest where
  context : AtClaim
  applicant : String
  method : PerformanceMethod
  reason : String
  specialGroundsJustifyExactlyThisDeviation : Evidence := .unknown
  deriving Repr

def AlternativeRequest.mayDemandPermission (q : AlternativeRequest) (r : Review) (b : Basis) : Guard :=
  if !q.context.matches r then gap alternativeSource "Abweichungsverlangen ist diesem Recht und Zeitpunkt zugeordnet"
  else .all [b.owed r alternativeSource,
    .check "Verlangen stammt vom Pflichtigen und bezeichnet einen bestimmten Grund und eine bestimmte andere Unterhaltsart"
      (q.applicant == r.key.debtor && q.method != .periodicCash && q.method.identified && !q.reason.isEmpty),
    fact alternativeSource "Der konkret benannte besondere Grund rechtfertigt gerade die verlangte andere Art der Unterhaltsgewährung"
      q.specialGroundsJustifyExactlyThisDeviation]

inductive CustodyRoute where
  | entitledToPersonalCustody (rightForThisChildAtDetermination : Evidence)
  | noPersonalCustody (childTakenIntoThisParentsHousehold : Evidence) (allDaysOfChosenPeriodAreCovered : Evidence)
  | unknown | disputed
  deriving Repr

structure ParentDetermination where
  context : AtClaim
  authority : Kinship
  parent : String
  determination : DatedClaimEvent
  method : PerformanceMethod
  firstDay : Date
  lastDay : Date
  childWasUnmarriedAtDetermination : Evidence := .unknown
  childsInterestsProperlyConsidered : Evidence := .unknown
  ageAtDetermination : Nat
  ageAtDeterminationLegallyEstablished : Evidence := .unknown
  custody : CustodyRoute
  legallyPrescribesThisKindAndPeriod : Evidence := .unknown
  deriving Repr

private def ParentDetermination.coversChild (d : ParentDetermination) : Guard :=
  if d.ageAtDeterminationLegallyEstablished != .yes then
    fact householdSource "Alter des Kindes beim tatsächlich ausgeübten Bestimmungsrecht ist rechtlich geklärt"
      (if d.ageAtDeterminationLegallyEstablished == .disputed then .disputed else .unknown)
  else if d.ageAtDetermination ≥ 18 then .top
  else match d.custody with
    | .entitledToPersonalCustody custody => fact householdSource "Für das minderjährige Kind besteht bei diesem Elternteil die Personensorge" custody
    | .noPersonalCustody admitted period => .all [
      fact householdSource "Das minderjährige Kind wurde rechtlich festgestellt in den Haushalt dieses Elternteils aufgenommen" admitted,
      fact householdSource "Der beurteilte Bestimmungszeitraum ist vollständig durch diese rechtlich wirksame Haushaltsaufnahme erfasst" period]
    | .unknown => gap householdSource "Personensorge und daher gegebenenfalls notwendige konkrete Haushaltsaufnahme"
    | .disputed => fact householdSource "Personensorge oder konkret maßgebliche Haushaltsaufnahme ist streitig" .disputed

def ParentDetermination.mayChoose (d : ParentDetermination) (r : Review) (b : Basis) : Guard :=
  if !d.context.matches r then gap parentSource "Bestimmung betrifft genau diesen Anspruchsteil im bezeichneten Leistungszeitraum"
  else .all [b.owed r parentSource,d.authority.parentDebtor r parentSource,
    .check "Bestimmender ist der tatsächlich unterhaltspflichtige Elternteil und die künftige Leistungsart ist bestimmt"
      (d.parent == r.key.debtor && d.method.identified),
    d.determination.bound r parentSource "Konkret ausgeübte Bestimmung zur Art und Dauer der Leistung",
    fact parentSource "Das konkret betroffene unterhaltsberechtigte Kind war bei der Bestimmung unverheiratet" d.childWasUnmarriedAtDetermination,
    fact parentSource "Auf die rechtlich beachtlichen Belange gerade dieses Kindes wurde bei der Bestimmung geboten Rücksicht genommen"
      d.childsInterestsProperlyConsidered,
    d.coversChild,
    (if (d.determination.bound r parentSource "Bestimmung").established then
      .check "Der bestimmte Zeitraum liegt von seinem Beginn an in der beim Bestimmungszeitpunkt beurteilten Zukunft"
        (atOrBefore d.determination.date d.firstDay && atOrBefore d.firstDay d.lastDay)
    else .top),
    fact parentSource "Die festgestellte Bestimmung ist für die konkret geprüfte Leistungsart und Zeit rechtlich wirksam"
      d.legallyPrescribesThisKindAndPeriod]

def ParentDetermination.authorized (d : ParentDetermination) (r : Review) (b : Basis) (m : ClaimMonth) : Guard :=
  let monthly := m.bound r parentSource
  .all [d.mayChoose r b,monthly,
    if monthly.established then
      let last := (Deadlines.interpretMonthTerm m.insideMonth.year m.insideMonth.month .last).lastDay
      .check "Die wirksame Bestimmung erfasst alle Tage des beurteilten Leistungsmonats"
        (atOrBefore d.firstDay (monthBeginning m.insideMonth) && atOrBefore last d.lastDay)
    else .top]

inductive MethodRule where
  | ordinary (allOtherAuthoritativePerformanceModesChecked : Evidence)
  | byParent (d : ParentDetermination)
  | authorizedDeviation (request : AlternativeRequest) (permission : DatedClaimEvent)
      (itPermitsThisExactMethodForThisMonth : Evidence)
  | unknown | disputed
  deriving Repr

def MethodRule.requires (k : MethodRule) (r : Review) (b : Basis) (m : ClaimMonth) (q : PerformanceMethod) : Guard :=
  match k with
  | .ordinary complete => .all [b.owed r cashSource,m.bound r cashSource,
    fact cashSource "Für den beurteilten Unterhaltsteil ist die gesetzliche Entgeltform unter den konkret anwendbaren Rechtsgrundlagen einschlägig" complete,
    .check "Die gesetzliche Unterhaltsart ist eine Geldrente" (q == .periodicCash)]
  | .byParent d => .all [d.authorized r b m,
    .check "Die abgefragte Unterhaltsart ist die wirksam bestimmte Leistungsform" (d.method == q)]
  | .authorizedDeviation request permission scope => .all [
    request.mayDemandPermission r b,m.bound r alternativeSource,
    permission.bound r alternativeSource "Erteilte rechtliche Gestattung zur abweichenden Leistung",
    (if (permission.bound r alternativeSource "Gestattung").established && (m.bound r alternativeSource).established then
      .check "Die bestätigte Gestattung galt spätestens für den beurteilten Leistungsmonat"
        (atOrBefore permission.date (monthBeginning m.insideMonth))
    else .top),
    fact alternativeSource "Diese rechtlich zurechenbare Gestattung betrifft genau die genannte Leistungsart und den beurteilten Monat" scope,
    .check "Die abgefragte Leistung ist die von dieser Gestattung erfasste Art" (request.method == q)]
  | .unknown => gap cashSource "Wirksame Bestimmung der zu erbringenden Unterhaltsart"
  | .disputed => fact cashSource "Wirksame Bestimmung der zu erbringenden Unterhaltsart ist streitig" .disputed

structure MonthlyGrant where
  context : AtClaim
  month : ClaimMonth
  basis : Basis
  method : MethodRule
  fullMonthAmount : Datum Measured := .unknown
  deriving Repr

def MonthlyGrant.rentInAdvance (g : MonthlyGrant) (r : Review) : Guard :=
  if !g.context.matches r then gap advanceSource "Geldrente ist genau diesem Leistungsmonat und Anspruchsteil zugeordnet"
  else .all [g.month.bound r advanceSource,g.method.requires r g.basis g.month .periodicCash]

structure MonthlyDueDate where
  context : AtClaim
  forMonth : Date
  effectiveDueDay : Date
  calendarAdjustmentsDeterminedForThisDebt : Evidence := .unknown
  deriving Repr

def MonthlyGrant.firstDueDay (g : MonthlyGrant) (r : Review) (d : MonthlyDueDate) (next : Date → Guard) : Guard :=
  .all [g.rentInAdvance r,
    if !d.context.matches r || !sameMonth d.forMonth g.month.insideMonth then
      gap advanceSource "Fälligkeitsprüfung betrifft den gesetzlich beurteilten Leistungsmonat"
    else .all [
      fact advanceSource "Aus monatlichem Vorauszahlungsgrundsatz und konkret wirksamen Terminregeln ist der Fälligkeitstag bestimmt"
        d.calendarAdjustmentsDeterminedForThisDebt,
      .check "Der bei der gesetzlichen Vorauszahlung rechtlich geprüfte Termin fällt in den zugehörigen Leistungsmonat"
        (sameMonth d.effectiveDueDay d.forMonth),
      next d.effectiveDueDay]]

structure RecipientDeath where
  affected : String
  death : DatedClaimEvent
  actualDeathOfNamedPerson : Evidence := .unknown
  deriving Repr

def RecipientDeath.coveredByMonth (d : RecipientDeath) (r : Review) (m : ClaimMonth) : Guard :=
  let source := deathMonthSource
  let bound := Guard.all [
    d.death.bound r source "Tatsächlicher Tod des zugeordneten Berechtigten",m.bound r source,
    .check "Sterbefall betrifft genau den geprüften Unterhaltsberechtigten" (d.affected == r.key.creditor),
    fact source "Der konkrete Sterbefall betrifft diese Person tatsächlich" d.actualDeathOfNamedPerson]
  if !bound.established then bound
  else .check "Der Berechtigte ist im konkret beurteilten Zahlungsmonat gestorben" (sameMonth d.death.date m.insideMonth)

def MonthlyGrant.fullMonthDespiteDeath (g : MonthlyGrant) (r : Review) (d : RecipientDeath) : Guard :=
  .all [g.rentInAdvance r,d.coveredByMonth r g.month]

def MonthlyGrant.fullAmountDespiteDeath (g : MonthlyGrant) (r : Review) (d : RecipientDeath) (next : Nat → Guard) : Guard :=
  .all [g.fullMonthDespiteDeath r d,
    g.fullMonthAmount.checked "Belegter voller Monatsbetrag vor dem Sterbefall" [deathMonthSource] fun a => .all [
      a.checked r deathMonthSource "Volle rechtlich ermittelte Geldrente dieses konkreten Leistungsmonats",
      if (a.checked r deathMonthSource "Geldrente").established then next a.cents else .top]]

end GermanLegalLean.BGB.MaintenancePerformance
