import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.MaritimeLimitation

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev freightPeriod := "hgb.605.1.1.freight-contract-and-bill-of-lading-claims-prescribe-in-one-year"
abbrev leasePeriod := "hgb.605.1.2.ship-lease-claims-prescribe-in-one-year"
abbrev averagePeriod := "hgb.605.1.3.general-average-contributions-prescribe-in-one-year"
abbrev reederPeriod := "hgb.605.1.4.claims-between-reeders-prescribe-in-one-year"
abbrev passengerPeriod := "hgb.606.1.1.passenger-injury-death-and-luggage-claims-prescribe-in-two-years"
abbrev collisionPeriod := "hgb.606.1.2.collision-claims-prescribe-in-two-years"
abbrev salvagePeriod := "hgb.606.1.3.salvage-claims-prescribe-in-two-years"
abbrev wreckPeriod := "hgb.606.1.4.wreck-removal-claims-prescribe-in-two-years"
abbrev freightStart := "hgb.607.1.1.1.freight-period-starts-on-delivery-or-due-delivery"
abbrev voyageStart := "hgb.607.1.2.1.voyage-charter-looks-to-cargo-at-end-of-last-voyage"
abbrev recourseStart := "hgb.607.2.1.recourse-period-starts-with-final-judgment-or-satisfaction"
abbrev recourseExceptionStart := "hgb.607.2.2.recourse-rule-fails-without-notice-within-three-months"
abbrev leaseStart := "hgb.607.3.1.lease-period-starts-at-end-of-year-of-origin"
abbrev charterRecourseStart := "hgb.607.3.2.time-charter-recourse-follows-recourse-rule"
abbrev yearEndStart := "hgb.607.4.1.average-and-reeder-claims-start-at-end-of-year-of-origin"
abbrev injuryStart := "hgb.607.5.1.1.passenger-injury-starts-on-disembarkation"
abbrev deathStart := "hgb.607.5.2.1.passenger-death-starts-on-due-disembarkation-or-death"
abbrev luggageStart := "hgb.607.5.3.1.luggage-starts-on-later-of-actual-and-due-disembarkation"
abbrev collisionStart := "hgb.607.6.1.collision-period-starts-with-damaging-event"
abbrev salvageStart := "hgb.607.7.1.salvage-and-wreck-period-starts-when-measures-end"
abbrev salvageRecourseStart := "hgb.607.7.2.salvage-recourse-follows-recourse-rule"
abbrev suspensionSource := "hgb.608.1.1.demand-suspends-until-refusal"
abbrev suspensionFormSource := "hgb.608.1.2.demand-and-refusal-need-text-form"
abbrev noRenewedSuspensionSource := "hgb.608.1.3.further-declaration-does-not-suspend-again"
abbrev cargoAgreementSource := "hgb.609.1.1.cargo-limitation-only-by-individually-negotiated-agreement"
abbrev billOfLadingSource := "hgb.609.1.2.bill-of-lading-easing-void-against-third-parties"
abbrev extensionSource := "hgb.609.2.1.passenger-limitation-only-extended-by-carrier-or-later-agreement"
abbrev extensionFormSource := "hgb.609.2.2.extension-needs-text-form"
abbrev noEasingSource := "hgb.609.2.3.easing-of-passenger-limitation-is-inadmissible"
abbrev concurrenceSource := "hgb.610.1.1.noncontractual-claims-follow-the-section"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

private def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt
private def later (a b : PlainDate) : PlainDate := if onOrBefore a b then b else a
private def earlier (a b : PlainDate) : PlainDate := if onOrBefore a b then a else b

/-- Letzter Tag einer in Jahren bemessenen Frist, deren erster Tag `start` ist (§ 187 Abs. 2, § 188 Abs. 2 BGB). -/
def lastDay (start : PlainDate) (years : Nat) : PlainDate :=
  (start.addYearsClip (Int.ofNat years)).subDays 1

/-- Erster Tag nach dem Schluss des Jahres, in dem `d` liegt. -/
def afterYearEnd (d : PlainDate) : PlainDate :=
  (PlainDate.ofYearMonthDayClip (d.year + 1) 1 1)

private def dayCount (a b : PlainDate) : Nat := (b.toDaysSinceUNIXEpoch.val - a.toDaysSinceUNIXEpoch.val).toNat

/-! ### §§ 605 bis 608: Fristen, Beginn und Hemmung -/

inductive Kind where
  | freight | lease | averageContribution | reederRecourse
  | passengerInjury | passengerDeath | luggage | collision | salvage | wreck
  deriving BEq, DecidableEq, Repr

def Kind.years : Kind → Nat
  | .freight | .lease | .averageContribution | .reederRecourse => 1
  | _ => 2

def Kind.periodSource : Kind → String
  | .freight => freightPeriod | .lease => leasePeriod | .averageContribution => averagePeriod
  | .reederRecourse => reederPeriod
  | .passengerInjury | .passengerDeath | .luggage => passengerPeriod
  | .collision => collisionPeriod | .salvage => salvagePeriod | .wreck => wreckPeriod

/-- Rückgriffsregel des § 607 Abs. 2 gilt für Frachtverträge, Zeitcharter (Abs. 3) und Bergung/Wrackbeseitigung (Abs. 7). -/
def Kind.allowsRecourse : Kind → Bool
  | .freight | .lease | .salvage | .wreck => true
  | _ => false

inductive Hold where
  | none | open_ | days (n : Nat)
  deriving BEq, DecidableEq, Repr

structure Claim where
  creditor : String
  debtor : String
  kind : Kind
  atTime : Moment
  recourse : Bool := false
  voyageContract : Evidence := .unknown
  delivered : Option PlainDate := none
  dueDelivery : Option PlainDate := none
  arisen : Option PlainDate := none
  judgmentFinal : Option PlainDate := none
  satisfied : Option PlainDate := none
  noticeWithinThreeMonths : Evidence := .unknown
  disembarked : Option PlainDate := none
  dueDisembarkation : Option PlainDate := none
  death : Option PlainDate := none
  event : Option PlainDate := none
  measuresEnd : Option PlainDate := none
  demand : Option PlainDate := none
  demandTextForm : Evidence := .unknown
  refusal : Option PlainDate := none
  refusalTextForm : Evidence := .unknown
  furtherDemand : Option PlainDate := none
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Claim.scope (a : Claim) (source : String) : Guard := .all [
  .check "Gläubiger und Schuldner sind bezeichnet" (!a.creditor.isEmpty && !a.debtor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

/-- Der Rückgriffsbeginn des § 607 Abs. 2 gilt nur bei rechtzeitiger Unterrichtung. -/
def Claim.recourseApplies (a : Claim) : Bool := a.recourse && a.kind.allowsRecourse

def Claim.ordinaryStart (a : Claim) : Option PlainDate :=
  match a.kind with
  | .freight => a.delivered.orElse fun _ => a.dueDelivery
  | .lease | .averageContribution | .reederRecourse => a.arisen.map afterYearEnd
  | .passengerInjury => a.disembarked
  | .passengerDeath =>
    match a.disembarked, a.death with
    | some d, some t => if compare t d == .gt then some (earlier t (d.addYearsClip 1)) else a.dueDisembarkation
    | _, _ => a.dueDisembarkation
  | .luggage =>
    match a.disembarked, a.dueDisembarkation with
    | some d, some s => some (later d s)
    | d, s => d.orElse fun _ => s
  | .collision => a.event
  | .salvage | .wreck => a.measuresEnd

def Claim.start (a : Claim) : Option PlainDate :=
  if a.recourseApplies then
    match a.noticeWithinThreeMonths with
    | .yes => a.judgmentFinal.orElse fun _ => a.satisfied
    | .no => a.ordinaryStart
    | _ => none
  else a.ordinaryStart

def Claim.baseEnd (a : Claim) : Option PlainDate := a.start.map (lastDay · a.kind.years)

/-- Hemmung nach § 608: nur bei textförmlicher Erklärung vor Fristablauf; sie endet mit der textförmlichen Ablehnung. -/
def Claim.hold (a : Claim) : Hold :=
  match a.baseEnd, a.demand with
  | some e, some d =>
    if a.demandTextForm == .yes && onOrBefore d e then
      match a.refusal with
      | some r => if a.refusalTextForm == .yes then .days (dayCount d r) else .open_
      | none => .open_
    else .none
  | _, _ => .none

def Claim.lastDay? (a : Claim) : Option PlainDate :=
  match a.baseEnd, a.hold with
  | some e, .none => some e
  | some e, .days n => some (e.addDays (.ofNat n))
  | _, _ => none

def Claim.expired (a : Claim) : Guard :=
  match a.lastDay? with
  | some e => .check "Das Fristende liegt vor dem Prüftag" (compare e a.atTime.day == .lt)
  | none => .fact "Das Fristende steht fest" .unknown [a.kind.periodSource]

private def known {α : Type} (source : String) (o : Option α) : Guard :=
  .fact "Der maßgebliche Tag ist belegt" (if o.isSome then .yes else .unknown) [source]

def Claim.kindIs (a : Claim) (source : String) (ks : List Kind) : Guard := .all [
  a.scope source, .check "Die Anspruchsart ist einschlägig" (ks.contains a.kind)]

def Claim.ordinaryRule (a : Claim) : Guard := .any [
  .check "Kein Rückgriffsanspruch" (!a.recourseApplies),
  .deny (.fact "Der Rückgriffsschuldner wurde innerhalb von drei Monaten unterrichtet" a.noticeWithinThreeMonths [recourseExceptionStart])]

def Claim.recourseRule (a : Claim) (source : String) : Guard := .all [
  .check "Es liegt ein Rückgriffsanspruch vor" a.recourseApplies,
  .fact "Der Rückgriffsschuldner wurde innerhalb von drei Monaten unterrichtet" a.noticeWithinThreeMonths [source]]

def Claim.startsOrdinary (a : Claim) (source : String) (ks : List Kind) : Guard :=
  .all [a.kindIs source ks, a.ordinaryRule, known source a.start]

def Claim.startsRecourse (a : Claim) (source : String) (ks : List Kind) : Guard :=
  .all [a.kindIs source ks, a.recourseRule source, known source a.start]

def Claim.voyageStarts (a : Claim) : Guard :=
  .all [a.startsOrdinary voyageStart [.freight],
    .fact "Es handelt sich um einen Reisefrachtvertrag" a.voyageContract [voyageStart]]

def Claim.noticeMissing (a : Claim) : Guard := .all [
  a.kindIs recourseExceptionStart [.freight], .check "Es liegt ein Rückgriffsanspruch vor" a.recourseApplies,
  .deny (.fact "Der Rückgriffsschuldner wurde innerhalb von drei Monaten unterrichtet" a.noticeWithinThreeMonths [recourseExceptionStart]),
  known recourseExceptionStart a.start]

def Claim.demandInTime (a : Claim) : Bool :=
  match a.baseEnd, a.demand with
  | some e, some d => onOrBefore d e
  | _, _ => false

def Claim.suspended (a : Claim) : Guard := .all [
  a.scope suspensionSource,
  .fact "Der Gläubiger hat Ersatzansprüche in Textform erhoben" a.demandTextForm [suspensionSource],
  .check "Die Erklärung ging innerhalb der laufenden Frist zu" a.demandInTime]

def Claim.refusalEndsSuspension (a : Claim) : Guard := .all [
  a.suspended,
  .check "Eine Ablehnung des Schuldners liegt vor" a.refusal.isSome,
  .fact "Die Ablehnung erfolgte in Textform" a.refusalTextForm [suspensionFormSource]]

def Claim.noRenewal (a : Claim) : Guard := .all [
  a.suspended, .check "Eine weitere Erklärung zum selben Anspruch liegt vor" a.furtherDemand.isSome]

def Claim.endText (a : Claim) : String :=
  match a.lastDay? with
  | some e => s!"letzter Tag {BGB.Deadlines.dateText e}"
  | none => "Fristende offen"

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch (a.creditor ++ " gegen " ++ a.debtor) a.atTime.tick?
  let period (kind : Kind) (source : String) :=
    b ("period-" ++ source) [source]
      s!"Der Anspruch verjährt in {kind.years} Jahr(en); {a.endText}"
      (a.kindIs source (if source == passengerPeriod then [.passengerInjury, .passengerDeath, .luggage] else [kind]))
  let started (id : String) (source : String) (g : Guard) :=
    b id [source] (match a.start with
      | some s => s!"Die Verjährungsfrist beginnt am {BGB.Deadlines.dateText s}"
      | none => "Der Fristbeginn steht nicht fest") g
  [period .freight freightPeriod, period .lease leasePeriod, period .averageContribution averagePeriod,
   period .reederRecourse reederPeriod, period .passengerInjury passengerPeriod,
   period .collision collisionPeriod, period .salvage salvagePeriod, period .wreck wreckPeriod,
   started "start-freight" freightStart (a.startsOrdinary freightStart [.freight]),
   started "start-voyage" voyageStart a.voyageStarts,
   started "start-recourse" recourseStart (a.startsRecourse recourseStart [.freight]),
   started "start-recourse-exception" recourseExceptionStart a.noticeMissing,
   started "start-lease" leaseStart (a.startsOrdinary leaseStart [.lease]),
   started "start-time-charter-recourse" charterRecourseStart (a.startsRecourse charterRecourseStart [.lease]),
   started "start-year-end" yearEndStart (a.startsOrdinary yearEndStart [.averageContribution, .reederRecourse]),
   started "start-injury" injuryStart (a.startsOrdinary injuryStart [.passengerInjury]),
   started "start-death" deathStart (a.startsOrdinary deathStart [.passengerDeath]),
   started "start-luggage" luggageStart (a.startsOrdinary luggageStart [.luggage]),
   started "start-collision" collisionStart (a.startsOrdinary collisionStart [.collision]),
   started "start-salvage" salvageStart (a.startsOrdinary salvageStart [.salvage, .wreck]),
   started "start-salvage-recourse" salvageRecourseStart (a.startsRecourse salvageRecourseStart [.salvage, .wreck]),
   b "suspended-by-demand" [suspensionSource]
     s!"Die Verjährung ist durch die Erklärung gehemmt; {a.endText}" a.suspended,
   b "suspension-ends-with-refusal" [suspensionFormSource]
     s!"Die Hemmung endet mit der textförmlichen Ablehnung; {a.endText}" a.refusalEndsSuspension,
   b "no-renewed-suspension" [noRenewedSuspensionSource]
     s!"Eine weitere Erklärung hemmt nicht erneut; {a.endText}" a.noRenewal,
   b "time-barred" [a.kind.periodSource] "Der Anspruch ist am Prüftag verjährt" (.all [a.scope a.kind.periodSource, a.expired])]

/-! ### § 609: Vereinbarungen -/

inductive Subject where
  | cargoDamage | passenger | other
  deriving BEq, DecidableEq, Repr

structure Agreement where
  parties : String
  atTime : Moment
  subject : Subject
  /-- Wahr, wenn die Verjährung erleichtert (verkürzt) wird; falsch bei Verlängerung oder Erschwerung. -/
  eases : Bool
  individuallyNegotiated : Evidence := .unknown
  inBillOfLading : Evidence := .unknown
  againstThirdParty : Evidence := .unknown
  carrierDeclaration : Evidence := .unknown
  afterArising : Evidence := .unknown
  textForm : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Agreement.scope (a : Agreement) (source : String) : Guard := .all [
  .check "Die Vertragsparteien sind bezeichnet" (!a.parties.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Agreement.cargoEffective (a : Agreement) : Guard := .all [
  a.scope cargoAgreementSource,
  .check "Es geht um Schadensersatz wegen Verlust oder Beschädigung von Gut" (a.subject == .cargoDamage),
  .fact "Die Vereinbarung ist im Einzelnen ausgehandelt" a.individuallyNegotiated [cargoAgreementSource]]

def Agreement.billVoid (a : Agreement) : Guard := .all [
  a.scope billOfLadingSource,
  .check "Es geht um Schadensersatz wegen Verlust oder Beschädigung von Gut" (a.subject == .cargoDamage),
  .check "Die Bestimmung erleichtert die Verjährung" a.eases,
  .fact "Die Bestimmung steht im Konnossement" a.inBillOfLading [billOfLadingSource],
  .fact "Die Bestimmung wird einem Dritten entgegengehalten" a.againstThirdParty [billOfLadingSource]]

def Agreement.extensionAdmissible (a : Agreement) : Guard := .all [
  a.scope extensionSource,
  .check "Es geht um Personen-, Gepäck- oder Verspätungsschäden eines Fahrgasts" (a.subject == .passenger),
  .check "Die Verjährung wird verlängert" (!a.eases),
  .any [.fact "Der Beförderer hat die Verlängerung erklärt" a.carrierDeclaration [extensionSource],
    .fact "Die Parteien haben nach Entstehung des Anspruchsgrunds vereinbart" a.afterArising [extensionSource]]]

def Agreement.extensionFormal (a : Agreement) : Guard := .all [
  a.extensionAdmissible, .fact "Erklärung oder Vereinbarung liegt in Textform vor" a.textForm [extensionFormSource]]

def Agreement.easingInadmissible (a : Agreement) : Guard := .all [
  a.scope noEasingSource,
  .check "Es geht um Personen-, Gepäck- oder Verspätungsschäden eines Fahrgasts" (a.subject == .passenger),
  .check "Die Verjährung wird erleichtert" a.eases]

def Agreement.findings (a : Agreement) : List (Branch String) :=
  let b := branch a.parties a.atTime.tick?
  [b "cargo-agreement-effective" [cargoAgreementSource]
     "Die Vereinbarung über die Verjährung des Güterschadensanspruchs ist zulässig" a.cargoEffective,
   b "bill-easing-void" [billOfLadingSource]
     "Die erleichternde Konnossementsbestimmung ist Dritten gegenüber unwirksam" a.billVoid,
   b "extension-admissible" [extensionSource]
     "Die Verlängerung der Verjährung des Fahrgastanspruchs ist zulässig" a.extensionAdmissible,
   b "extension-formal" [extensionFormSource]
     "Die Verlängerung ist in der gebotenen Textform erfolgt" a.extensionFormal,
   b "easing-inadmissible" [noEasingSource]
     "Die Erleichterung der Verjährung des Fahrgastanspruchs ist unzulässig" a.easingInadmissible]

/-! ### § 610: Konkurrierende Ansprüche -/

structure Concurrence where
  contractual : Claim
  subjectToSection : Evidence := .unknown
  noncontractualClaim : Evidence := .unknown
  deriving Repr

def Concurrence.follows (c : Concurrence) : Guard := .all [
  c.contractual.scope concurrenceSource,
  .fact "Der vertragliche Schadensersatzanspruch unterliegt den Vorschriften dieses Abschnitts"
    c.subjectToSection [concurrenceSource],
  .fact "Ein außervertraglicher Schadensersatzanspruch trifft mit ihm zusammen" c.noncontractualClaim [concurrenceSource]]

def Concurrence.findings (c : Concurrence) : List (Branch String) :=
  [branch (c.contractual.creditor ++ " gegen " ++ c.contractual.debtor) c.contractual.atTime.tick?
    "noncontractual-claim-follows-section" [concurrenceSource]
    s!"Der außervertragliche Anspruch verjährt wie der vertragliche; {c.contractual.endText}" c.follows]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"),0⟩
private def stichtag (d : PlainDate) : Moment := ⟨d, 0⟩

def freightDelivered : Claim :=
  { creditor := "Nordhandel GmbH", debtor := "Hanse Reederei GmbH", kind := .freight,
    atTime := stichtag date("2027-03-09"), delivered := some date("2026-03-10"), dueDelivery := some date("2026-03-01"),
    pinnedVersionApplies := .yes }

def freightExpired : Claim := { freightDelivered with atTime := stichtag date("2027-03-10") }
def freightLost : Claim :=
  { freightDelivered with
    voyageContract := .yes, delivered := none, dueDelivery := some date("2026-03-01"), atTime := stichtag date("2027-03-01") }
def recourseNoticed : Claim :=
  { freightDelivered with
    recourse := true, noticeWithinThreeMonths := .yes, judgmentFinal := some date("2026-06-01"),
    atTime := stichtag date("2027-03-10") }
def recourseNoNotice : Claim := { recourseNoticed with noticeWithinThreeMonths := .no }
def lease : Claim :=
  { freightDelivered with
    kind := .lease, delivered := none, dueDelivery := none, arisen := some date("2026-05-20"),
    atTime := stichtag date("2027-12-31") }
def average : Claim :=
  { lease with kind := .averageContribution, arisen := some date("2025-12-31"), atTime := stichtag date("2027-01-01") }
def injury : Claim :=
  { freightDelivered with
    kind := .passengerInjury, delivered := none, dueDelivery := none,
    disembarked := some date("2025-02-28"), atTime := stichtag date("2027-02-27") }
def death : Claim :=
  { injury with
    kind := .passengerDeath, disembarked := some date("2025-06-30"), death := some date("2026-09-15"),
    dueDisembarkation := some date("2025-06-30"), atTime := stichtag date("2028-06-30") }
def luggage : Claim :=
  { injury with
    kind := .luggage, disembarked := some date("2026-04-01"), dueDisembarkation := some date("2026-04-05"),
    atTime := stichtag date("2028-04-04") }
def collision : Claim :=
  { injury with
    kind := .collision, disembarked := none, event := some date("2025-08-14"), atTime := stichtag date("2027-10-01"),
    demand := some date("2026-12-01"), demandTextForm := .yes, refusal := some date("2027-02-01"), refusalTextForm := .yes,
    furtherDemand := some date("2027-01-10") }
def salvage : Claim :=
  { collision with
    kind := .salvage, event := none, measuresEnd := some date("2025-11-30"), demand := none,
    refusal := none, furtherDemand := none, atTime := stichtag date("2027-12-01") }
def timeCharterRecourse : Claim :=
  { lease with
    recourse := true, noticeWithinThreeMonths := .yes, satisfied := some date("2026-09-15"),
    atTime := stichtag date("2027-09-14") }
def reederClaim : Claim :=
  { lease with
    kind := .reederRecourse, arisen := some date("2026-08-15"), atTime := stichtag date("2027-12-31") }
def wreckRecourse : Claim :=
  { salvage with
    kind := .wreck, recourse := true, noticeWithinThreeMonths := .yes, satisfied := some date("2026-02-01"),
    atTime := stichtag date("2028-01-31") }
def openDemand : Claim := { collision with refusal := none, refusalTextForm := .unknown, furtherDemand := none }
def formlessDemand : Claim := { collision with demandTextForm := .no, furtherDemand := none }
def noDates : Claim := { freightDelivered with delivered := none, dueDelivery := none }

theorem periods_run_one_year_for_freight_and_two_years_for_collision_with_boundary_days :
    freightDelivered.lastDay? = some date("2027-03-09") ∧ freightDelivered.expired.established false ∧
    freightExpired.expired.established ∧ freightLost.lastDay? = some date("2027-02-28") ∧
    collision.baseEnd = some date("2027-08-13") ∧ injury.lastDay? = some date("2027-02-27") ∧
    injury.expired.established false ∧ salvage.lastDay? = some date("2027-11-29") ∧ salvage.expired.established ∧
    !noDates.expired.established ∧ !noDates.expired.established false := by decide +kernel

theorem start_rules_follow_the_claim_type :
    lease.start = some date("2027-01-01") ∧ timeCharterRecourse.start = some date("2026-09-15") ∧
    reederClaim.lastDay? = some date("2027-12-31") ∧ freightLost.voyageStarts.established ∧ !freightDelivered.voyageStarts.established ∧ lease.lastDay? = some date("2027-12-31") ∧ lease.expired.established false ∧
    average.start = some date("2026-01-01") ∧ average.lastDay? = some date("2026-12-31") ∧ average.expired.established ∧
    death.start = some date("2026-06-30") ∧ death.lastDay? = some date("2028-06-29") ∧ death.expired.established ∧
    luggage.start = some date("2026-04-05") ∧ luggage.expired.established false ∧
    ({ death with death := some date("2025-09-01") } : Claim).start = some date("2025-09-01") ∧
    ({ death with disembarked := none, dueDisembarkation := some date("2025-07-02") } : Claim).start =
      some date("2025-07-02") ∧
    collision.start = some date("2025-08-14") := by decide +kernel

theorem recourse_starts_late_unless_the_debtor_was_not_notified :
    recourseNoticed.start = some date("2026-06-01") ∧ recourseNoticed.expired.established false ∧
    recourseNoNotice.start = some date("2026-03-10") ∧ recourseNoNotice.expired.established ∧
    ({ recourseNoticed with judgmentFinal := none, satisfied := some date("2026-07-15") } : Claim).start =
      some date("2026-07-15") ∧
    wreckRecourse.start = some date("2026-02-01") ∧
    ({ recourseNoticed with kind := .collision, event := some date("2025-08-14") } : Claim).start =
      some date("2025-08-14") ∧
    ({ recourseNoticed with noticeWithinThreeMonths := .unknown } : Claim).start = none := by decide +kernel

theorem demand_suspends_until_a_text_form_refusal_and_only_once :
    collision.hold = Hold.days 62 ∧ collision.lastDay? = some date("2027-10-14") ∧ collision.expired.established false ∧
    ({ collision with demandTextForm := .no } : Claim).expired.established ∧
    openDemand.hold = Hold.open_ ∧ openDemand.lastDay? = none ∧ !openDemand.expired.established ∧
    ({ collision with refusalTextForm := .no } : Claim).hold = Hold.open_ ∧
    ({ collision with demand := some date("2027-09-01") } : Claim).hold = Hold.none ∧
    collision.noRenewal.established ∧ formlessDemand.suspended.established false := by decide +kernel

def cargoAgreement : Agreement :=
  { parties := "Nordhandel GmbH und Hanse Reederei GmbH", atTime := evaluation, subject := .cargoDamage,
    eases := true, individuallyNegotiated := .yes, pinnedVersionApplies := .yes }
def billClause : Agreement := { cargoAgreement with inBillOfLading := .yes, againstThirdParty := .yes }
def passengerExtension : Agreement := { cargoAgreement with
  subject := .passenger, eases := false, carrierDeclaration := .yes,
  afterArising := .no, textForm := .yes }

theorem agreements_may_ease_cargo_claims_only_individually_but_never_passenger_claims :
    cargoAgreement.cargoEffective.established ∧
    ({ cargoAgreement with individuallyNegotiated := .no } : Agreement).cargoEffective.established false ∧
    !({ cargoAgreement with individuallyNegotiated := .unknown } : Agreement).cargoEffective.established ∧
    billClause.billVoid.established ∧ ({ billClause with againstThirdParty := .no } : Agreement).billVoid.established false ∧
    passengerExtension.extensionFormal.established ∧
    ({ passengerExtension with textForm := .no } : Agreement).extensionFormal.established false ∧
    ({ passengerExtension with textForm := .no } : Agreement).extensionAdmissible.established ∧
    ({ passengerExtension with carrierDeclaration := .no, afterArising := .no } : Agreement).extensionAdmissible.established false ∧
    ({ passengerExtension with eases := true } : Agreement).easingInadmissible.established ∧
    passengerExtension.easingInadmissible.established false := by decide +kernel

def concurrent : Concurrence :=
  { contractual := freightDelivered, subjectToSection := .yes, noncontractualClaim := .yes }

theorem noncontractual_claims_follow_the_section_only_when_both_claims_concur :
    concurrent.follows.established ∧
    ({ concurrent with noncontractualClaim := .no } : Concurrence).follows.established false ∧
    ({ concurrent with subjectToSection := .no } : Concurrence).follows.established false ∧
    !({ concurrent with subjectToSection := .unknown } : Concurrence).follows.established ∧
    !({ concurrent with subjectToSection := .unknown } : Concurrence).follows.established false := by decide +kernel

private def claimCase (id description : String) (a : Claim) : PackageCase :=
  ⟨"hgb-maritime-limitation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Fristen der §§ 605 und 606, der Fristbeginn nach § 607 und die Hemmung nach § 608. Tage werden nach den §§ 187, 188 BGB gezählt; die Hemmung verlängert das Fristende um die Tage zwischen Erklärung und Ablehnung."]⟩

private def agreementCase (id description : String) (a : Agreement) : PackageCase :=
  ⟨"hgb-maritime-limitation-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist allein die Zulässigkeit der Vereinbarung nach § 609. Ob sie ausgehandelt wurde, wird als Beleg eingegeben."]⟩

private def concurrenceCase (id description : String) (c : Concurrence) : PackageCase :=
  ⟨"hgb-maritime-limitation-" ++ id, description, c.findings, c.contractual.atTime.tick?, [],
    ["Geprüft ist die Erstreckung der Vorschriften nach § 610. Die Verjährung des außervertraglichen Anspruchs folgt der Frist des vertraglichen."]⟩

def cases : List PackageCase := [
  claimCase "freight-last-day" "Gut wird am 10. März 2026 abgeliefert; der Prüftag ist der 9. März 2027, der letzte Tag der einjährigen Frist." freightDelivered,
  claimCase "freight-day-after" "Gleicher Fall, Prüftag ist der 10. März 2027, der Tag nach Fristende." freightExpired,
  claimCase "freight-not-delivered" "Das Gut wurde nicht abgeliefert; die Frist beginnt mit dem Tag, an dem es hätte abgeliefert werden müssen." freightLost,
  claimCase "recourse-with-notice" "Rückgriff des Frachtschuldners; Unterrichtung innerhalb von drei Monaten, Frist beginnt mit Rechtskraft des Urteils." recourseNoticed,
  claimCase "recourse-without-notice" "Rückgriff des Frachtschuldners ohne Unterrichtung; die allgemeine Ablieferungsregel gilt." recourseNoNotice,
  claimCase "ship-lease-year-end" "Anspruch aus Schiffsüberlassung entsteht im Mai 2026; die Frist beginnt erst am 1. Januar 2027." lease,
  claimCase "average-year-end-expired" "Beitrag zur Großen Haverei entsteht am 31. Dezember 2025; Fristende am 31. Dezember 2026, Prüftag 1. Januar 2027." average,
  claimCase "passenger-injury" "Fahrgast wird am 28. Februar 2025 ausgeschifft und verletzt; die zweijährige Frist endet am 27. Februar 2027." injury,
  claimCase "passenger-death-capped" "Der Fahrgast stirbt mehr als ein Jahr nach der Ausschiffung; der Fristbeginn wird auf ein Jahr nach der Ausschiffung begrenzt." death,
  claimCase "luggage-later-date" "Gepäck: Die Frist beginnt mit dem späteren Tag aus tatsächlicher und geschuldeter Ausschiffung." luggage,
  claimCase "collision-suspended" "Zusammenstoß; Erklärung in Textform und textförmliche Ablehnung hemmen die Verjährung, eine weitere Erklärung nicht erneut." collision,
  claimCase "collision-open-demand" "Zusammenstoß; die Erklärung liegt vor, der Schuldner hat noch nicht abgelehnt." openDemand,
  claimCase "collision-formless-demand" "Zusammenstoß; die Erklärung erfolgte nicht in Textform und hemmt nicht." formlessDemand,
  claimCase "salvage-expired" "Bergelohn; die Frist beginnt mit dem Ende der Bergungsmaßnahmen und ist am Prüftag abgelaufen." salvage,
  claimCase "time-charter-recourse" "Rückgriff des Zeitcharterschuldners; die Frist beginnt mit der Befriedigung des Gläubigers." timeCharterRecourse,
  claimCase "reeder-claim-year-end" "Anspruch unter Reedern aus § 571 Abs. 2; die Frist beginnt zum Jahresende." reederClaim,
  claimCase "wreck-recourse" "Rückgriff wegen Wrackbeseitigung; die Frist beginnt mit der Befriedigung des Gläubigers." wreckRecourse,
  claimCase "freight-dates-open" "Für den Frachtanspruch fehlen Ablieferungs- und Sollablieferungstag." noDates,
  agreementCase "cargo-agreement-negotiated" "Ausgehandelte Verkürzung der Verjährung eines Güterschadensanspruchs." cargoAgreement,
  agreementCase "cargo-agreement-standard-terms" "Verkürzung in Allgemeinen Geschäftsbedingungen, nicht im Einzelnen ausgehandelt."
    { cargoAgreement with
  individuallyNegotiated := .no },
  agreementCase "cargo-agreement-open" "Ob die Verkürzung ausgehandelt wurde, ist offen." { cargoAgreement with
  individuallyNegotiated := .unknown },
  agreementCase "bill-of-lading-against-third" "Erleichternde Konnossementsbestimmung gegen den Empfänger als Dritten." billClause,
  agreementCase "bill-of-lading-between-parties" "Erleichternde Konnossementsbestimmung zwischen den ursprünglichen Parteien."
    { billClause with
  againstThirdParty := .no },
  agreementCase "passenger-extension-in-text-form" "Der Beförderer erklärt in Textform die Verlängerung der Verjährung." passengerExtension,
  agreementCase "passenger-extension-without-form" "Verlängerung durch Erklärung des Beförderers ohne Textform." { passengerExtension with
  textForm := .no },
  agreementCase "passenger-extension-agreed-too-early" "Verlängerung vereinbart, bevor der Anspruchsgrund entstand, ohne Erklärung des Beförderers."
    { passengerExtension with
  carrierDeclaration := .no, afterArising := .no },
  agreementCase "passenger-easing" "Verkürzung der Verjährungsfrist für Personenschäden eines Fahrgasts."
    { passengerExtension with
  eases := true, carrierDeclaration := .unknown },
  concurrenceCase "concurrent-tort-claim" "Der Ladungsbeteiligte stützt neben dem Frachtvertrag auch einen Deliktsanspruch." concurrent,
  concurrenceCase "no-concurrent-claim" "Es besteht nur der vertragliche Anspruch." { concurrent with
  noncontractualClaim := .no },
  concurrenceCase "contract-outside-section" "Der vertragliche Anspruch unterliegt nicht den Vorschriften dieses Abschnitts."
    { concurrent with
  subjectToSection := .no },
  concurrenceCase "section-scope-open" "Ob der vertragliche Anspruch unter den Abschnitt fällt, ist offen."
    { concurrent with subjectToSection := .unknown }
]

end Examples

def package : Package := ⟨"maritime-limitation","Verjährung im Seehandel nach §§ 605–610 HGB",Examples.cases⟩

end GermanLegalLean.HGB.MaritimeLimitation
