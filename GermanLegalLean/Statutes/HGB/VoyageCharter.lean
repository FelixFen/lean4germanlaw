import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.VoyageCharter

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 527
abbrev carrierSource := "hgb.527.1.1.carrier-carries-on-named-ship-and-voyages"
abbrev writtenSource := "hgb.527.1.2.either-party-may-demand-a-written-record"
abbrev referenceSource := "hgb.527.2.1.sections-481-to-525-apply-unless-528-to-535-differ"
-- § 528
abbrev berthSource := "hgb.528.1.1.carrier-berths-at-the-loading-place"
abbrev safeSource := "hgb.528.2.1.shipper-picks-a-safe-loading-place-with-due-care"
-- § 529
abbrev readySource := "hgb.529.1.1.carrier-notifies-readiness-at-the-loading-place"
abbrev readyEarlySource := "hgb.529.1.2.carrier-may-notify-on-reaching-the-port"
abbrev hoursSource := "hgb.529.2.1.notice-is-due-in-local-business-hours"
abbrev deemedSource := "hgb.529.2.2.late-notice-is-received-at-the-next-business-hour"
-- § 530
abbrev startSource := "hgb.530.1.1.laytime-starts-on-the-day-after-the-notice"
abbrev noPaySource := "hgb.530.2.1.no-special-pay-for-laytime"
abbrev demurrageSource := "hgb.530.3.1.demurrage-for-waiting-beyond-laytime"
abbrev consigneeLoadSource := "hgb.530.3.2.consignee-owes-demurrage-if-the-amount-was-notified"
abbrev periodSource := "hgb.530.4.1.period-by-agreement-otherwise-reasonable"
abbrev countSource := "hgb.530.4.2.days-count-continuously-with-sundays-and-holidays"
abbrev blockedSource := "hgb.530.4.3.days-blocked-by-carrier-risk-do-not-count"
-- § 531
abbrev loadsSource := "hgb.531.1.1.shipper-loads-unless-circumstances-or-custom-differ"
abbrev seaworthySource := "hgb.531.1.2.carriers-seaworthiness-duty-for-the-laden-ship-stays"
abbrev transshipSource := "hgb.531.2.1.carrier-may-not-transship"
-- § 532
abbrev terminateSource := "hgb.532.1.1.shipper-may-terminate-at-any-time"
abbrev terminateDemurrageSource := "hgb.532.2.1.demurrage-on-top-of-the-actual-claim"
-- § 533
abbrev partDemandSource := "hgb.533.1.1.shipper-may-demand-carriage-of-part-only"
abbrev partClaimSource := "hgb.533.1.2.full-freight-demurrage-and-expenses"
abbrev partSubstituteSource := "hgb.533.1.3.substitute-freight-is-deducted"
abbrev partSecuritySource := "hgb.533.1.4.other-security-on-demand"
abbrev partRiskSource := "hgb.533.1.5.carrier-risk-limits-claim-to-goods-carried"
abbrev graceSource := "hgb.533.2.1.carrier-sets-a-grace-period"
abbrev carryPartSource := "hgb.533.2.2.carrier-carries-the-loaded-part"
abbrev noGraceSource := "hgb.533.2.3.refusal-lifts-the-grace-period"
-- § 534
abbrev carrierTerminatesSource := "hgb.534.1.1.carrier-terminates-and-claims-if-nothing-is-loaded"
abbrev earlyTerminatesSource := "hgb.534.2.1.carrier-terminates-early-if-loading-is-obviously-not-coming"
-- § 535
abbrev analogSource := "hgb.535.1.1.528-to-531-apply-to-discharge"
abbrev consigneeDischargeSource := "hgb.535.1.2.consignee-owes-demurrage-even-if-the-amount-was-not-notified"
abbrev publicNoticeSource := "hgb.535.2.1.public-notice-if-the-consignee-is-unknown"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

/-! ### § 527: Reisefrachtvertrag, entsprechende Anwendung -/

inductive Extent where
  | whole | share | space | unspecified
  deriving BEq, DecidableEq, Repr

structure Contract where
  subject : String
  atTime : Moment
  /-- Das Gut füllt das Schiff, einen verhältnismäßigen Teil oder einen bezeichneten Raum. -/
  extent : Extent := .whole
  bySea : Bool := true
  namedShip : Evidence := .unknown
  namedVoyages : Evidence := .unknown
  carriesAndDelivers : Evidence := .unknown
  partyDemandsWriting : Evidence := .unknown
  /-- Nummer der Vorschrift, deren entsprechende Anwendung geprüft wird. -/
  norm : Nat := 481
  /-- Die §§ 528 bis 535 bestimmen für die geprüfte Frage etwas anderes. -/
  displaced : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Verwiesen wird auf die §§ 481 bis 511 und 513 bis 525. -/
def Contract.referenced (n : Nat) : Bool := (481 ≤ n && n ≤ 511) || (513 ≤ n && n ≤ 525)

def Contract.carrier (a : Contract) : Guard := .all [
  sc a.subject a.pinnedVersionApplies carrierSource,
  .check "Das Gut wird mit einem Schiff über See befördert" a.bySea,
  .fact "Das Schiff ist bestimmt" a.namedShip [carrierSource],
  .fact "Die Reise oder die Reisen sind bestimmt" a.namedVoyages [carrierSource],
  .check "Das Gut geht im Ganzen, mit einem verhältnismäßigen Teil oder in einem bestimmt bezeichneten Raum" (a.extent != Extent.unspecified),
  .fact "Der Verfrachter schuldet Beförderung zum Bestimmungsort und Ablieferung an den Empfänger" a.carriesAndDelivers [carrierSource]]

def Contract.written (a : Contract) : Guard := .all [
  a.carrier,
  sc a.subject a.pinnedVersionApplies writtenSource,
  .fact "Eine Partei verlangt die schriftliche Beurkundung" a.partyDemandsWriting [writtenSource]]

def Contract.applies (a : Contract) : Guard := .all [
  a.carrier,
  sc a.subject a.pinnedVersionApplies referenceSource,
  .check "Die Vorschrift liegt in den §§ 481 bis 511 oder 513 bis 525" (Contract.referenced a.norm),
  .deny (.fact "Die §§ 528 bis 535 bestimmen etwas anderes" a.displaced [referenceSource])]

def Contract.findings (a : Contract) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "carrier" [carrierSource] "Der Verfrachter schuldet die Beförderung mit dem bestimmten Schiff auf der bestimmten Reise" a.carrier,
   b "written" [writtenSource] "Die schriftliche Beurkundung kann verlangt werden" a.written,
   b "applies" [referenceSource] "Die Vorschrift gilt für den Reisefrachtvertrag entsprechend" a.applies]

/-! ### § 528: Ladehafen, Ladeplatz -/

structure Place where
  subject : String
  atTime : Moment
  namedInContract : Evidence := .unknown
  /-- Der Befrachter hat Hafen oder Platz nach Vertragsschluss benannt. -/
  namedLater : Evidence := .unknown
  /-- Hafen oder Platz sind im Vertrag nicht benannt, der Befrachter hat sie nach Vertragsschluss zu benennen. -/
  shipperToName : Evidence := .unknown
  berthed : Evidence := .unknown
  chosenWithDueCare : Evidence := .unknown
  safe : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Place.duty (a : Place) : Guard := .all [
  sc a.subject a.pinnedVersionApplies berthSource,
  .any [.fact "Der Ladeplatz ist im Vertrag benannt" a.namedInContract [berthSource],
        .fact "Der Befrachter hat den Ladeplatz nach Vertragsschluss benannt" a.namedLater [berthSource]]]

def Place.berthing (a : Place) : Guard := .all [a.duty, .fact "Der Verfrachter hat das Schiff an den Ladeplatz gelegt" a.berthed [berthSource]]

def Place.berthBreach (a : Place) : Guard := .all [a.duty, .deny (.fact "Der Verfrachter hat das Schiff an den Ladeplatz gelegt" a.berthed [berthSource])]

def Place.toName (a : Place) : Guard := .all [
  sc a.subject a.pinnedVersionApplies safeSource,
  .deny (.fact "Der Ladeplatz ist im Vertrag benannt" a.namedInContract [safeSource]),
  .fact "Der Befrachter hat Hafen oder Platz nach Vertragsschluss zu benennen" a.shipperToName [safeSource]]

def Place.safeChoice (a : Place) : Guard := .all [
  a.toName,
  .fact "Der Befrachter hat mit der gebotenen Sorgfalt gewählt" a.chosenWithDueCare [safeSource],
  .fact "Der gewählte Hafen oder Platz ist sicher" a.safe [safeSource]]

def Place.unsafeChoice (a : Place) : Guard := .all [
  a.toName,
  .any [.deny (.fact "Der Befrachter hat mit der gebotenen Sorgfalt gewählt" a.chosenWithDueCare [safeSource]),
        .deny (.fact "Der gewählte Hafen oder Platz ist sicher" a.safe [safeSource])]]

def Place.findings (a : Place) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "berth-duty" [berthSource] "Der Verfrachter hat das Schiff an den Ladeplatz zu legen" a.duty,
   b "berthed" [berthSource] "Der Verfrachter hat das Schiff an den Ladeplatz gelegt" a.berthing,
   b "berth-breach" [berthSource] "Der Verfrachter hat das Schiff nicht an den Ladeplatz gelegt" a.berthBreach,
   b "safe-choice" [safeSource] "Der Befrachter hat einen sicheren Ladehafen oder Ladeplatz mit gebotener Sorgfalt gewählt" a.safeChoice,
   b "unsafe-choice" [safeSource] "Der Befrachter hat seine Auswahlpflicht verletzt" a.unsafeChoice]

/-! ### § 529: Anzeige der Ladebereitschaft -/

structure Notice where
  subject : String
  atTime : Moment
  shipReadyAtPlace : Evidence := .unknown
  /-- Der Befrachter hat den Ladeplatz noch zu benennen. -/
  placeStillToName : Evidence := .unknown
  reachedPort : Evidence := .unknown
  notified : Evidence := .unknown
  /-- Stunde der Anzeige (0 bis 23). -/
  noticeHour : Nat := 10
  /-- Ortsübliche Geschäftsstunden: Beginn und Ende (Stunde). -/
  hoursFrom : Nat := 8
  hoursTo : Nat := 17
  /-- Tage bis zum Beginn der nächsten ortsüblichen Geschäftsstunde, wenn die Anzeige nach Geschäftsschluss erfolgt. -/
  daysToNextOpening : Nat := 1
  claimedDay : Nat := 0
  claimedHour : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Notice.inHours (a : Notice) : Bool := a.hoursFrom ≤ a.noticeHour && a.noticeHour < a.hoursTo

/-- Zugang bei Anzeige außerhalb der Geschäftsstunden: Tage nach dem Anzeigetag. -/
def Notice.deemedDay (a : Notice) : Nat := if a.noticeHour < a.hoursFrom then 0 else a.daysToNextOpening

def Notice.ready (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies readySource,
  .fact "Das Schiff ist am Ladeplatz zur Einnahme des Gutes bereit" a.shipReadyAtPlace [readySource],
  .fact "Der Verfrachter hat die Ladebereitschaft angezeigt" a.notified [readySource]]

def Notice.early (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies readyEarlySource,
  .fact "Der Befrachter hat den Ladeplatz noch zu benennen" a.placeStillToName [readyEarlySource],
  .fact "Das Schiff hat den Ladehafen erreicht" a.reachedPort [readyEarlySource],
  .fact "Der Verfrachter hat die Ladebereitschaft angezeigt" a.notified [readyEarlySource]]

def Notice.inBusinessHours (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies hoursSource,
  .fact "Der Verfrachter hat die Ladebereitschaft angezeigt" a.notified [hoursSource],
  .check "Die Anzeige fällt in die ortsüblichen Geschäftsstunden" a.inHours]

def Notice.deemed (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies deemedSource,
  .fact "Der Verfrachter hat die Ladebereitschaft angezeigt" a.notified [deemedSource],
  .check "Die Anzeige fällt außerhalb der ortsüblichen Geschäftsstunden" (!a.inHours),
  .check "Die Anzeige gilt mit Beginn der folgenden Geschäftsstunde als zugegangen" (a.claimedDay == a.deemedDay && a.claimedHour == a.hoursFrom)]

def Notice.findings (a : Notice) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "ready" [readySource] "Der Verfrachter hat die Ladebereitschaft am Ladeplatz angezeigt" a.ready,
   b "early" [readyEarlySource] "Der Verfrachter durfte die Ladebereitschaft schon bei Erreichen des Hafens anzeigen" a.early,
   b "in-hours" [hoursSource] "Die Anzeige erfolgte in den Geschäftsstunden" a.inBusinessHours,
   b "deemed" [deemedSource] "Die Anzeige gilt mit Beginn der nächsten Geschäftsstunde als zugegangen" a.deemed]

/-! ### §§ 530, 535 Absatz 1 Satz 2: Ladezeit, Überliegezeit, Liegegeld -/

inductive Phase where
  | load | discharge
  deriving BEq, DecidableEq, Repr

structure Laytime where
  subject : String
  atTime : Moment
  phase : Phase := .load
  noticed : Evidence := .unknown
  /-- Laufende Tagesnummer des Zugangs der Anzeige. -/
  noticeDay : Nat := 0
  claimedStart : Nat := 0
  periodAgreed : Evidence := .unknown
  agreedDays : Nat := 0
  reasonableDays : Nat := 0
  claimedPeriod : Nat := 0
  extraPayAgreed : Evidence := .unknown
  claimedLaytimePay : Nat := 0
  /-- Kalendertage vom Beginn der Ladezeit bis zum Ende des Wartens. -/
  elapsedDays : Nat := 0
  /-- Die Zählung weicht durch Vereinbarung von § 530 Absatz 4 Satz 2 ab. -/
  countedOtherwise : Evidence := .unknown
  daysCounted : Nat := 0
  /-- Tage, an denen Verladen aus Gründen im Risikobereich des Verfrachters unmöglich war. -/
  blockedDays : Nat := 0
  claimedUsed : Nat := 0
  waitAgreed : Evidence := .unknown
  /-- Das Warten über die Ladezeit hinaus beruht auf Gründen im Risikobereich des Verfrachters. -/
  carrierRisk : Evidence := .unknown
  dailyRate : Nat := 0
  claimedDemurrage : Nat := 0
  consigneeAsserts : Evidence := .unknown
  amountNotified : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Dauer der Ladezeit (Tage): Vereinbarung, sonst angemessene Frist. -/
def Laytime.period (a : Laytime) : Nat := if a.periodAgreed == Evidence.yes then a.agreedDays else a.reasonableDays

/-- Anzurechnende Tage: alle Kalendertage ohne die vom Verfrachter zu vertretenden Sperrtage. -/
def Laytime.used (a : Laytime) : Nat := a.elapsedDays - a.blockedDays

/-- Überliegezeit in Tagen. -/
def Laytime.over (a : Laytime) : Nat := a.used - a.period

/-- Liegegeld; shortcut: angemessene Vergütung als Tagessatz in ganzen Euro eingegeben. -/
def Laytime.demurrageDue (a : Laytime) : Nat := a.over * a.dailyRate

def Laytime.start (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies startSource,
  .fact "Die Ladebereitschaft ist angezeigt" a.noticed [startSource],
  .check "Die Ladezeit beginnt am Tag nach der Anzeige" (a.claimedStart == a.noticeDay + 1)]

def Laytime.noPay (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noPaySource,
  .deny (.fact "Eine besondere Vergütung für die Ladezeit ist vereinbart" a.extraPayAgreed [noPaySource]),
  .check "Für die Ladezeit wird keine besondere Vergütung verlangt" (a.claimedLaytimePay == 0)]

def Laytime.periodRule (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies periodSource,
  .check "Die Ladezeit entspricht der Vereinbarung, sonst der den Umständen angemessenen Frist" (a.claimedPeriod == a.period)]

def Laytime.counting (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies countSource,
  .deny (.fact "Eine abweichende Zählung ist vereinbart" a.countedOtherwise [countSource]),
  .check "Die Tage werden fortlaufend einschließlich der Sonntage und Feiertage gezählt" (a.daysCounted == a.elapsedDays)]

def Laytime.blocked (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies blockedSource,
  .check "Es gibt Tage, an denen Verladen aus Gründen im Risikobereich des Verfrachters unmöglich war" (0 < a.blockedDays && a.blockedDays ≤ a.elapsedDays),
  .check "Die Sperrtage kommen nicht in Ansatz" (a.claimedUsed == a.used)]

def Laytime.demurrage (a : Laytime) : Guard := .all [
  sc a.subject a.pinnedVersionApplies demurrageSource,
  .check "Der Verfrachter wartet über die Ladezeit hinaus" (0 < a.over),
  .any [.fact "Das Warten beruht auf vertraglicher Vereinbarung" a.waitAgreed [demurrageSource],
        .deny (.fact "Das Warten beruht auf Gründen im Risikobereich des Verfrachters" a.carrierRisk [demurrageSource])],
  .check "Das Liegegeld entspricht der Überliegezeit zum angemessenen Tagessatz" (a.claimedDemurrage == a.demurrageDue)]

def Laytime.consigneeLoad (a : Laytime) : Guard := .all [
  a.demurrage,
  sc a.subject a.pinnedVersionApplies consigneeLoadSource,
  .check "Es geht um die Ladezeit" (a.phase == Phase.load),
  .fact "Der Empfänger macht nach Ankunft am Löschplatz sein Recht nach § 494 Absatz 1 Satz 1 geltend" a.consigneeAsserts [consigneeLoadSource],
  .fact "Der geschuldete Betrag wurde dem Empfänger bei Ablieferung mitgeteilt" a.amountNotified [consigneeLoadSource]]

def Laytime.consigneeDischarge (a : Laytime) : Guard := .all [
  a.demurrage,
  sc a.subject a.pinnedVersionApplies consigneeDischargeSource,
  .check "Es geht um die Löschzeit" (a.phase == Phase.discharge),
  .fact "Der Empfänger macht nach Ankunft am Löschplatz sein Recht nach § 494 Absatz 1 Satz 1 geltend" a.consigneeAsserts [consigneeDischargeSource]]

def Laytime.findings (a : Laytime) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "start" [startSource] "Die Ladezeit beginnt am Tag nach der Anzeige" a.start,
   b "no-pay" [noPaySource] "Für die Ladezeit steht keine besondere Vergütung zu" a.noPay,
   b "period" [periodSource] "Die Ladezeit bemisst sich nach Vereinbarung, sonst nach angemessener Frist" a.periodRule,
   b "counting" [countSource] "Die Tage zählen fortlaufend mit Sonn- und Feiertagen" a.counting,
   b "blocked" [blockedSource] "Sperrtage aus dem Risikobereich des Verfrachters kommen nicht in Ansatz" a.blocked,
   b "demurrage" [demurrageSource] "Der Verfrachter erhält Liegegeld für die Überliegezeit" a.demurrage,
   b "consignee-load" [consigneeLoadSource] "Der Empfänger schuldet das Liegegeld, weil ihm der Betrag mitgeteilt wurde" a.consigneeLoad,
   b "consignee-discharge" [consigneeDischargeSource] "Der Empfänger schuldet das Liegegeld für die Löschzeit auch ohne Mitteilung" a.consigneeDischarge]

/-! ### § 531, § 535: Verladen, Löschen -/

structure Handling where
  subject : String
  atTime : Moment
  /-- Umstände oder Verkehrssitte ergeben, dass der Verfrachter verlädt. -/
  otherwise : Evidence := .unknown
  shipLoaded : Evidence := .unknown
  carrierTransships : Evidence := .unknown
  /-- Nummer der Vorschrift, deren Anwendung auf das Löschen geprüft wird. -/
  norm : Nat := 528
  onDischarge : Bool := true
  consigneeKnown : Evidence := .unknown
  publicNotice : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Handling.shipperLoads (a : Handling) : Guard := .all [
  sc a.subject a.pinnedVersionApplies loadsSource,
  .deny (.fact "Umstände oder Verkehrssitte ergeben etwas anderes" a.otherwise [loadsSource])]

def Handling.seaworthy (a : Handling) : Guard := .all [
  sc a.subject a.pinnedVersionApplies seaworthySource,
  .fact "Das Gut ist verladen" a.shipLoaded [seaworthySource]]

def Handling.transshipBarred (a : Handling) : Guard := .all [
  sc a.subject a.pinnedVersionApplies transshipSource,
  .fact "Der Verfrachter will oder hat das Gut umgeladen" a.carrierTransships [transshipSource]]

def Handling.analog (a : Handling) : Guard := .all [
  sc a.subject a.pinnedVersionApplies analogSource,
  .check "Es geht um Löschhafen, Löschplatz, Löschbereitschaft, Löschzeit oder Löschen" a.onDischarge,
  .check "Die Vorschrift liegt in den §§ 528 bis 531" (528 ≤ a.norm && a.norm ≤ 531)]

def Handling.publicNoticeDue (a : Handling) : Guard := .all [
  sc a.subject a.pinnedVersionApplies publicNoticeSource,
  .deny (.fact "Der Empfänger ist dem Verfrachter bekannt" a.consigneeKnown [publicNoticeSource]),
  .fact "Die Anzeige der Löschbereitschaft erfolgte durch öffentliche Bekanntmachung in ortsüblicher Weise" a.publicNotice [publicNoticeSource]]

def Handling.findings (a : Handling) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "shipper-loads" [loadsSource] "Der Befrachter hat das Gut zu verladen" a.shipperLoads,
   b "seaworthy" [seaworthySource] "Der Verfrachter bleibt für die Seetüchtigkeit des beladenen Schiffes verantwortlich" a.seaworthy,
   b "transship" [transshipSource] "Der Verfrachter ist nicht befugt umzuladen" a.transshipBarred,
   b "analog" [analogSource] "Die Vorschrift gilt entsprechend für das Löschen" a.analog,
   b "public-notice" [publicNoticeSource] "Die Löschbereitschaft ist öffentlich bekannt zu machen" a.publicNoticeDue]

/-! ### §§ 532 bis 534: Kündigung, Teilbeförderung, Kündigung durch den Verfrachter -/

inductive Election where
  | actual | deadFreight
  deriving BEq, DecidableEq, Repr

structure Default where
  subject : String
  atTime : Moment
  terminated : Evidence := .unknown
  election : Election := .actual
  freight : Nat := 0
  expenses : Nat := 0
  saved : Nat := 0
  liegegeld : Nat := 0
  /-- Fracht für anderes Gut, das mit demselben Schiff anstelle des nicht verladenen befördert wird. -/
  substitute : Nat := 0
  claimed : Nat := 0
  partDemanded : Evidence := .unknown
  substituteAllowed : Evidence := .unknown
  substituteUsed : Evidence := .unknown
  securityLost : Evidence := .unknown
  securityDemanded : Evidence := .unknown
  carrierRisk : Evidence := .unknown
  carried : Nat := 0
  total : Nat := 1
  /-- Ladezeit, vereinbarte Überliegezeit und gezählte Tage. -/
  periodDays : Nat := 0
  agreedOverlay : Nat := 0
  countedDays : Nat := 0
  fullyLoaded : Evidence := .unknown
  nothingLoaded : Evidence := .unknown
  partlyLoaded : Evidence := .unknown
  graceSet : Evidence := .unknown
  graceExpired : Evidence := .unknown
  nothingInGrace : Evidence := .unknown
  refusal : Evidence := .unknown
  unreasonable : Evidence := .unknown
  obviouslyNone : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Ladezeit samt vereinbarter Überliegezeit ist überschritten. -/
def Default.exceeded (a : Default) : Bool := a.periodDays + a.agreedOverlay < a.countedDays

/-- § 489 Absatz 2 Satz 1 Nummer 1 mit § 532 Absatz 2; shortcut: ganze Euro, Anrechnung nicht unter null. -/
def Default.actual (a : Default) : Nat := (a.freight + a.expenses - a.saved) + a.liegegeld

/-- Nummer 2: Fautfracht, abgerundet. -/
def Default.dead (a : Default) : Nat := a.freight / 3

def Default.claimAmount (a : Default) : Nat := if a.election == Election.actual then a.actual else a.dead

/-- Satz 2: volle Fracht, Liegegeld und Aufwendungen für das Fehlen des Gutes. -/
def Default.fullAmount (a : Default) : Nat := a.freight + a.liegegeld + a.expenses

/-- Satz 3: von der vollen Fracht die Ersatzfracht abgezogen. -/
def Default.netAmount (a : Default) : Nat := (a.freight - a.substitute) + a.liegegeld + a.expenses

/-- Satz 5: Anspruch nur insoweit, als tatsächlich Gut befördert wird (abgerundet nach Menge). -/
def Default.limitedAmount (a : Default) : Nat := a.fullAmount * a.carried / a.total

def Default.right (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies terminateSource,
  .fact "Der Befrachter kündigt den Reisefrachtvertrag" a.terminated [terminateSource]]

def Default.afterTermination (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies terminateDemurrageSource,
  .fact "Der Befrachter hat gekündigt" a.terminated [terminateDemurrageSource],
  .check "Der Verfrachter macht den Anspruch nach § 489 Absatz 2 Satz 1 Nummer 1 geltend" (a.election == Election.actual),
  .check "Der Anspruch umfasst Fracht und Aufwendungen abzüglich Ersparnis zuzüglich Liegegeld" (a.claimed == a.actual)]

def Default.partDemand (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partDemandSource,
  .fact "Der Befrachter verlangt, nur einen Teil des Gutes zu befördern" a.partDemanded [partDemandSource]]

def Default.partClaim (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partClaimSource,
  .fact "Der Befrachter verlangt, nur einen Teil des Gutes zu befördern" a.partDemanded [partClaimSource],
  .check "Die unvollständige Ladung beruht nicht auf Gründen im Risikobereich des Verfrachters" (a.carrierRisk != Evidence.yes),
  .check "Der Anspruch umfasst volle Fracht, Liegegeld und Aufwendungen" (a.claimed == a.fullAmount)]

def Default.partSubstitute (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partSubstituteSource,
  .fact "Der Befrachter verlangt, nur einen Teil des Gutes zu befördern" a.partDemanded [partSubstituteSource],
  .fact "Der Vertrag erlaubt, mit demselben Schiff anderes Gut zu befördern" a.substituteAllowed [partSubstituteSource],
  .fact "Der Verfrachter befördert anderes Gut anstelle des nicht verladenen" a.substituteUsed [partSubstituteSource],
  .check "Die Ersatzfracht übersteigt die Fracht nicht" (a.substitute ≤ a.freight),
  .check "Von der vollen Fracht ist die Ersatzfracht abgezogen" (a.claimed == a.netAmount)]

def Default.partSecurity (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partSecuritySource,
  .fact "Der Befrachter verlangt, nur einen Teil des Gutes zu befördern" a.partDemanded [partSecuritySource],
  .fact "Dem Verfrachter entgeht die Sicherheit für die volle Fracht" a.securityLost [partSecuritySource],
  .fact "Der Verfrachter fordert eine anderweitige Sicherheit" a.securityDemanded [partSecuritySource]]

def Default.partRisk (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partRiskSource,
  .fact "Die Beförderung der vollständigen Ladung unterbleibt aus Gründen im Risikobereich des Verfrachters" a.carrierRisk [partRiskSource],
  .check "Die Gesamtmenge ist bestimmt" (0 < a.total),
  .check "Der Anspruch besteht nur für das tatsächlich beförderte Gut" (a.claimed == a.limitedAmount)]

/-- Das Gut ist nicht oder nicht vollständig innerhalb von Ladezeit und vereinbarter Überliegezeit verladen. -/
def Default.late (a : Default) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .check "Ladezeit und vereinbarte Überliegezeit sind abgelaufen" a.exceeded,
  .deny (.fact "Das Gut ist vollständig verladen" a.fullyLoaded [source])]

def Default.grace (a : Default) : Guard := a.late graceSource

def Default.carryPart (a : Default) : Guard := .all [
  a.late carryPartSource,
  .fact "Der Verfrachter hat eine angemessene Frist gesetzt" a.graceSet [carryPartSource],
  .fact "Die Frist ist abgelaufen" a.graceExpired [carryPartSource],
  .fact "Das Gut wurde nur teilweise verladen" a.partlyLoaded [carryPartSource],
  .check "Der Anspruch umfasst volle Fracht abzüglich Ersatzfracht, Liegegeld und Aufwendungen" (a.claimed == a.netAmount)]

/-- § 490 Absatz 4 Satz 1 gilt entsprechend; Satz 2 betrifft nur die Kündigung und bleibt außer Betracht. -/
def Default.noGrace (a : Default) : Guard := .all [
  a.late noGraceSource,
  .fact "Das Gut wurde nur teilweise verladen" a.partlyLoaded [noGraceSource],
  .fact "Der Befrachter oder der Dritte verweigert die Verladung ernsthaft und endgültig" a.refusal [noGraceSource]]

def Default.terminable (a : Default) (source : String) : Guard := .all [
  a.late source,
  .fact "Innerhalb der Zeit wurde kein Gut verladen" a.nothingLoaded [source],
  .check "Das Gut wird nicht aus Gründen im Risikobereich des Verfrachters nicht verladen" (a.carrierRisk != Evidence.yes),
  .any [.all [.fact "Der Verfrachter hat eine angemessene Frist gesetzt" a.graceSet [source],
              .fact "Die Frist ist abgelaufen" a.graceExpired [source],
              .fact "Innerhalb der Frist wurde kein Gut verladen" a.nothingInGrace [source]],
        .fact "Der Befrachter oder der Dritte verweigert die Verladung ernsthaft und endgültig" a.refusal [source],
        .fact "Besondere Umstände machen die Fortsetzung unzumutbar" a.unreasonable [source]]]

def Default.carrierTerminates (a : Default) : Guard := a.terminable carrierTerminatesSource

def Default.carrierClaims (a : Default) : Guard := .all [
  a.terminable carrierTerminatesSource,
  .check "Der Anspruch entspricht Fracht und Aufwendungen abzüglich Ersparnis zuzüglich Liegegeld oder der Fautfracht" (a.claimed == a.claimAmount)]

def Default.early (a : Default) : Guard := .all [
  sc a.subject a.pinnedVersionApplies earlyTerminatesSource,
  .check "Ladezeit und Überliegezeit sind noch nicht abgelaufen" (!a.exceeded),
  .fact "Es ist offensichtlich, dass das Gut nicht verladen oder abgeladen wird" a.obviouslyNone [earlyTerminatesSource],
  .check "Das Gut wird nicht aus Gründen im Risikobereich des Verfrachters nicht verladen" (a.carrierRisk != Evidence.yes)]

def Default.findings (a : Default) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "right" [terminateSource] "Der Befrachter hat den Vertrag wirksam gekündigt" a.right,
   b "after-termination" [terminateDemurrageSource] "Der Verfrachter erhält zusätzlich das Liegegeld" a.afterTermination,
   b "part-demand" [partDemandSource] "Der Befrachter kann die Beförderung eines Teils verlangen" a.partDemand,
   b "part-claim" [partClaimSource] "Dem Verfrachter gebühren volle Fracht, Liegegeld und Aufwendungen" a.partClaim,
   b "part-substitute" [partSubstituteSource] "Die Ersatzfracht wird von der vollen Fracht abgezogen" a.partSubstitute,
   b "part-security" [partSecuritySource] "Der Verfrachter kann eine anderweitige Sicherheit verlangen" a.partSecurity,
   b "part-risk" [partRiskSource] "Der Anspruch besteht nur für das tatsächlich beförderte Gut" a.partRisk,
   b "grace" [graceSource] "Der Verfrachter kann eine angemessene Frist setzen" a.grace,
   b "carry-part" [carryPartSource] "Der Verfrachter kann den verladenen Teil befördern und die Ansprüche nach Absatz 1 geltend machen" a.carryPart,
   b "no-grace" [noGraceSource] "Der Verfrachter übt die Rechte ohne Fristsetzung aus" a.noGrace,
   b "terminates" [carrierTerminatesSource] "Der Verfrachter kann kündigen" a.carrierTerminates,
   b "claims" [carrierTerminatesSource] "Der Verfrachter kann die Ansprüche nach § 489 Absatz 2 mit § 532 Absatz 2 geltend machen" a.carrierClaims,
   b "early" [earlyTerminatesSource] "Der Verfrachter kann schon vor Ablauf der Zeit kündigen" a.early]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def contract : Contract :=
  { subject := "Kohle von Rotterdam nach Genua im Ganzen", atTime := evaluation, extent := .whole, namedShip := .yes, namedVoyages := .yes,
    carriesAndDelivers := .yes, partyDemandsWriting := .yes, norm := 486, displaced := .no, pinnedVersionApplies := .yes }

def place : Place :=
  { subject := "Ladeplatz in Rotterdam", atTime := evaluation, namedInContract := .yes, namedLater := .no, shipperToName := .no, berthed := .yes,
    pinnedVersionApplies := .yes }

def notice : Notice :=
  { subject := "Ladebereitschaft in Rotterdam", atTime := evaluation, shipReadyAtPlace := .yes, placeStillToName := .no, reachedPort := .yes,
    notified := .yes, noticeHour := 10, hoursFrom := 8, hoursTo := 17, pinnedVersionApplies := .yes }

/-- Anzeige am Tag 100, Beginn am Tag 101; fünf Tage Ladezeit, neun Kalendertage, davon zwei Sperrtage: zwei Tage Überliegezeit zu 800. -/
def laytime : Laytime :=
  { subject := "Kohleladung in Rotterdam", atTime := evaluation, phase := .load, noticed := .yes, noticeDay := 100, claimedStart := 101,
    periodAgreed := .no, agreedDays := 0, reasonableDays := 5, claimedPeriod := 5, extraPayAgreed := .no, claimedLaytimePay := 0,
    elapsedDays := 9, countedOtherwise := .no, daysCounted := 9, blockedDays := 2, claimedUsed := 7, waitAgreed := .no, carrierRisk := .no,
    dailyRate := 800, claimedDemurrage := 1600, consigneeAsserts := .yes, amountNotified := .yes, pinnedVersionApplies := .yes }

def handling : Handling :=
  { subject := "Kohle wird in Genua gelöscht", atTime := evaluation, otherwise := .no, shipLoaded := .yes, carrierTransships := .yes,
    norm := 530, onDischarge := true, consigneeKnown := .no, publicNotice := .yes, pinnedVersionApplies := .yes }

def default : Default :=
  { subject := "Befrachter lädt nicht vollständig", atTime := evaluation, terminated := .yes, election := .actual, freight := 9000,
    expenses := 400, saved := 1000, liegegeld := 1600, substitute := 0, claimed := 10000, partDemanded := .yes, substituteAllowed := .no,
    substituteUsed := .no, securityLost := .yes, securityDemanded := .yes, carrierRisk := .no, carried := 1, total := 3, periodDays := 5,
    agreedOverlay := 2, countedDays := 9, fullyLoaded := .no, nothingLoaded := .yes, partlyLoaded := .no, graceSet := .yes, graceExpired := .yes,
    nothingInGrace := .yes, refusal := .no, unreasonable := .no, obviouslyNone := .no, pinnedVersionApplies := .yes }

theorem voyage_contract_applies_the_cargo_rules_except_section_512_and_displaced_ones_and_the_carrier_berths_and_chooses_safely :
    contract.carrier.established ∧ contract.written.established ∧ contract.applies.established ∧
    !({ contract with norm := 512 } : Contract).applies.established ∧
    !({ contract with norm := 526 } : Contract).applies.established ∧
    !({ contract with norm := 530, displaced := .yes } : Contract).applies.established ∧
    !({ contract with extent := .unspecified } : Contract).carrier.established ∧
    !({ contract with namedShip := .no } : Contract).applies.established ∧
    !({ contract with partyDemandsWriting := .no } : Contract).written.established ∧
    place.duty.established ∧ place.berthing.established ∧ !place.berthBreach.established ∧
    ({ place with berthed := .no } : Place).berthBreach.established ∧
    ({ place with namedInContract := .no, namedLater := .no } : Place).duty.established = false ∧
    ({ place with namedInContract := .no, namedLater := .yes, shipperToName := .yes, chosenWithDueCare := .yes, safe := .yes } : Place).safeChoice.established ∧
    ({ place with namedInContract := .no, shipperToName := .yes, chosenWithDueCare := .yes, safe := .no } : Place).unsafeChoice.established ∧
    !({ place with shipperToName := .yes, chosenWithDueCare := .yes, safe := .no } : Place).unsafeChoice.established := by
  decide +kernel

theorem notice_is_effective_in_business_hours_and_otherwise_received_at_the_next_opening :
    notice.ready.established ∧ notice.inBusinessHours.established ∧ !notice.deemed.established ∧
    !({ notice with shipReadyAtPlace := .no } : Notice).ready.established ∧
    ({ notice with placeStillToName := .yes, shipReadyAtPlace := .no } : Notice).early.established ∧
    !({ notice with placeStillToName := .no } : Notice).early.established ∧
    ({ notice with noticeHour := 19, claimedDay := 1, claimedHour := 8 } : Notice).deemed.established ∧
    !({ notice with noticeHour := 19, claimedDay := 1, claimedHour := 8 } : Notice).inBusinessHours.established ∧
    ({ notice with noticeHour := 6, claimedDay := 0, claimedHour := 8 } : Notice).deemed.established ∧
    !({ notice with noticeHour := 19, claimedDay := 0, claimedHour := 8 } : Notice).deemed.established ∧
    !({ notice with noticeHour := 17 } : Notice).inBusinessHours.established := by
  decide +kernel

theorem laytime_counts_continuously_less_carrier_risk_days_and_the_overtime_is_paid_by_the_consignee_if_notified :
    laytime.period = 5 ∧ laytime.used = 7 ∧ laytime.over = 2 ∧ laytime.demurrageDue = 1600 ∧
    laytime.start.established ∧ laytime.noPay.established ∧ laytime.periodRule.established ∧ laytime.counting.established ∧
    laytime.blocked.established ∧ laytime.demurrage.established ∧ laytime.consigneeLoad.established ∧
    !({ laytime with amountNotified := .no } : Laytime).consigneeLoad.established ∧
    !({ laytime with claimedStart := 100 } : Laytime).start.established ∧
    !({ laytime with extraPayAgreed := .yes } : Laytime).noPay.established ∧
    ({ laytime with periodAgreed := .yes, agreedDays := 7, claimedPeriod := 7, claimedDemurrage := 0 } : Laytime).period = 7 ∧
    !({ laytime with periodAgreed := .yes, agreedDays := 7 } : Laytime).periodRule.established ∧
    !({ laytime with daysCounted := 7 } : Laytime).counting.established ∧
    ({ laytime with countedOtherwise := .yes, daysCounted := 7 } : Laytime).counting.established = false ∧
    !({ laytime with claimedUsed := 9 } : Laytime).blocked.established ∧
    !({ laytime with blockedDays := 0, claimedUsed := 9 } : Laytime).blocked.established ∧
    !({ laytime with carrierRisk := .yes } : Laytime).demurrage.established ∧
    ({ laytime with carrierRisk := .yes, waitAgreed := .yes } : Laytime).demurrage.established ∧
    !({ laytime with elapsedDays := 7 } : Laytime).demurrage.established ∧
    !({ laytime with claimedDemurrage := 2000 } : Laytime).demurrage.established := by
  decide +kernel

theorem the_shipper_loads_the_carrier_never_transships_and_discharge_follows_the_loading_rules_with_a_stricter_consignee :
    handling.shipperLoads.established ∧ handling.seaworthy.established ∧ handling.transshipBarred.established ∧
    !({ handling with otherwise := .yes } : Handling).shipperLoads.established ∧
    !({ handling with shipLoaded := .no } : Handling).seaworthy.established ∧
    !({ handling with carrierTransships := .no } : Handling).transshipBarred.established ∧
    handling.analog.established ∧ !({ handling with norm := 532 } : Handling).analog.established ∧
    !({ handling with norm := 528, onDischarge := false } : Handling).analog.established ∧
    handling.publicNoticeDue.established ∧ !({ handling with consigneeKnown := .yes } : Handling).publicNoticeDue.established ∧
    ({ laytime with phase := .discharge, amountNotified := .no } : Laytime).consigneeDischarge.established ∧
    !({ laytime with phase := .discharge, amountNotified := .no } : Laytime).consigneeLoad.established ∧
    !({ laytime with amountNotified := .no } : Laytime).consigneeDischarge.established ∧
    !({ laytime with phase := .discharge, consigneeAsserts := .no } : Laytime).consigneeDischarge.established := by
  decide +kernel

theorem termination_and_part_carriage_pay_demurrage_and_net_of_substitute_freight_but_carrier_risk_limits_the_claim :
    default.actual = 10000 ∧ default.dead = 3000 ∧ default.fullAmount = 11000 ∧ default.limitedAmount = 3666 ∧
    default.right.established ∧ default.afterTermination.established ∧
    !({ default with election := .deadFreight } : Default).afterTermination.established ∧
    !({ default with liegegeld := 0 } : Default).afterTermination.established ∧
    default.partDemand.established ∧ default.partSecurity.established ∧
    ({ default with claimed := 11000 } : Default).partClaim.established ∧ !default.partClaim.established ∧
    !({ default with claimed := 11000, carrierRisk := .yes } : Default).partClaim.established ∧
    ({ default with claimed := 3666, carrierRisk := .yes } : Default).partRisk.established ∧
    !({ default with claimed := 11000, carrierRisk := .no } : Default).partRisk.established ∧
    ({ default with substituteAllowed := .yes, substituteUsed := .yes, substitute := 2000, claimed := 9000 } : Default).partSubstitute.established ∧
    !({ default with substituteAllowed := .yes, substituteUsed := .yes, substitute := 2000, claimed := 11000 } : Default).partSubstitute.established ∧
    !({ default with substituteAllowed := .no, substituteUsed := .yes, substitute := 2000, claimed := 9000 } : Default).partSubstitute.established ∧
    !({ default with securityDemanded := .no } : Default).partSecurity.established ∧
    default.grace.established ∧ !({ default with countedDays := 7 } : Default).grace.established ∧
    !({ default with fullyLoaded := .yes } : Default).grace.established ∧
    ({ default with partlyLoaded := .yes, nothingLoaded := .no, claimed := 11000 } : Default).carryPart.established ∧
    !({ default with partlyLoaded := .yes, graceExpired := .no, claimed := 11000 } : Default).carryPart.established ∧
    ({ default with partlyLoaded := .yes, graceSet := .no, refusal := .yes } : Default).noGrace.established ∧
    !({ default with partlyLoaded := .yes, graceSet := .no, unreasonable := .yes } : Default).noGrace.established := by
  decide +kernel

theorem the_carrier_terminates_after_the_grace_period_or_on_refusal_and_claims_net_or_dead_freight_unless_the_fault_lies_with_him :
    default.carrierTerminates.established ∧ !({ default with claimed := 9999 } : Default).carrierClaims.established ∧
    ({ default with claimed := 10000 } : Default).carrierClaims.established ∧
    ({ default with election := .deadFreight, claimed := 3000 } : Default).carrierClaims.established ∧
    !({ default with election := .deadFreight, claimed := 10000 } : Default).carrierClaims.established ∧
    !({ default with carrierRisk := .yes } : Default).carrierTerminates.established ∧
    !({ default with graceExpired := .no } : Default).carrierTerminates.established ∧
    ({ default with graceSet := .no, refusal := .yes } : Default).carrierTerminates.established ∧
    ({ default with graceSet := .no, unreasonable := .yes } : Default).carrierTerminates.established ∧
    !({ default with nothingLoaded := .no } : Default).carrierTerminates.established ∧
    !({ default with countedDays := 6 } : Default).carrierTerminates.established ∧
    ({ default with countedDays := 6, obviouslyNone := .yes } : Default).early.established ∧
    !default.early.established ∧
    !({ default with countedDays := 6, obviouslyNone := .yes, carrierRisk := .yes } : Default).early.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-voyage-charter-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Vereinbarungen, Risikobereich, Kenntnis und Verschulden werden als Belege eingegeben; Zeiten sind in Stunden und Tagen, Beträge in ganzen Euro, der angemessene Tagessatz des Liegegeldes ist als Betrag eingegeben."]⟩

def cases : List PackageCase := [
  mk "contract" "Reisefrachtvertrag über Kohle im Ganzen auf bestimmter Reise; § 486 gilt entsprechend." evaluation contract.findings,
  mk "contract-512" "Die Vorschrift liegt außerhalb der Verweisung (§ 512); das Schiff ist nicht bestimmt, der Raum unbezeichnet."
    evaluation ({ contract with norm := 512, extent := .unspecified, namedShip := .no, partyDemandsWriting := .no } : Contract).findings,
  mk "contract-displaced" "Die §§ 528 bis 535 bestimmen für die Frage etwas anderes; die Verweisung greift nicht."
    evaluation ({ contract with norm := 490, displaced := .yes } : Contract).findings,
  mk "place" "Der Ladeplatz ist im Vertrag benannt, der Verfrachter legt das Schiff dorthin." evaluation place.findings,
  mk "place-later" "Der Befrachter benennt den Hafen nach Vertragsschluss, wählt unsicher; das Schiff liegt nicht am Platz."
    evaluation ({ place with namedInContract := .no, namedLater := .yes, shipperToName := .yes, chosenWithDueCare := .no, safe := .no, berthed := .no } : Place).findings,
  mk "place-careful" "Der Befrachter wählt den noch zu benennenden Ladeplatz sorgfältig und sicher."
    evaluation ({ place with namedInContract := .no, namedLater := .yes, shipperToName := .yes, chosenWithDueCare := .yes, safe := .yes } : Place).findings,
  mk "notice" "Anzeige um zehn Uhr bei Geschäftsstunden von acht bis siebzehn Uhr." evaluation notice.findings,
  mk "notice-late" "Anzeige um neunzehn Uhr; sie gilt am nächsten Tag um acht Uhr als zugegangen; der Ladeplatz ist noch zu benennen."
    evaluation ({ notice with noticeHour := 19, claimedDay := 1, claimedHour := 8, shipReadyAtPlace := .no, placeStillToName := .yes } : Notice).findings,
  mk "laytime" "Fünf Tage Ladezeit, neun Kalendertage mit zwei Sperrtagen: zwei Tage Liegegeld zu 800; dem Empfänger wurde der Betrag mitgeteilt."
    evaluation laytime.findings,
  mk "laytime-agreed" "Ladezeit von sieben Tagen vereinbart, Sonntage ausgenommen, Sondervergütung vereinbart; keine Mitteilung an den Empfänger."
    evaluation ({ laytime with periodAgreed := .yes, agreedDays := 7, claimedPeriod := 7, extraPayAgreed := .yes, claimedLaytimePay := 300, countedOtherwise := .yes, daysCounted := 7, blockedDays := 0, claimedUsed := 9, claimedDemurrage := 1600, amountNotified := .no } : Laytime).findings,
  mk "laytime-discharge" "Löschzeit überschritten; dem Empfänger wurde der Betrag nicht mitgeteilt, er schuldet das Liegegeld dennoch."
    evaluation ({ laytime with phase := .discharge, amountNotified := .no } : Laytime).findings,
  mk "handling" "Der Befrachter verlädt, der Verfrachter will umladen; die Löschbereitschaft wird öffentlich bekannt gemacht."
    evaluation handling.findings,
  mk "handling-other" "Die Verkehrssitte weist dem Verfrachter das Verladen zu; § 532 gilt nicht für das Löschen; der Empfänger ist bekannt."
    evaluation ({ handling with otherwise := .yes, shipLoaded := .no, carrierTransships := .no, norm := 532, consigneeKnown := .yes, publicNotice := .no } : Handling).findings,
  mk "default-terminated" "Der Befrachter kündigt; der Verfrachter fordert Fracht und Aufwendungen abzüglich Ersparnis und das Liegegeld."
    evaluation default.findings,
  mk "default-dead-freight" "Der Verfrachter wählt die Fautfracht; sie umfasst kein Liegegeld."
    evaluation ({ default with election := .deadFreight, claimed := 3000 } : Default).findings,
  mk "default-part" "Der Befrachter lässt nur einen Teil befördern; mit demselben Schiff wird anderes Gut befördert."
    evaluation ({ default with substituteAllowed := .yes, substituteUsed := .yes, substitute := 2000, claimed := 9000, partlyLoaded := .yes, nothingLoaded := .no } : Default).findings,
  mk "default-part-full" "Der Befrachter lässt nur einen Teil befördern; der Verfrachter verlangt die volle Fracht und fordert eine anderweitige Sicherheit."
    evaluation ({ default with claimed := 11000, terminated := .no, partlyLoaded := .yes, nothingLoaded := .no } : Default).findings,
  mk "default-carrier-risk" "Das Gut wird aus Gründen im Risikobereich des Verfrachters nicht vollständig befördert; der Anspruch beschränkt sich auf das Beförderte."
    evaluation ({ default with carrierRisk := .yes, claimed := 3666, terminated := .no, partlyLoaded := .yes, nothingLoaded := .no, substitute := 0 } : Default).findings,
  mk "default-refusal" "Der Befrachter verweigert die Verladung endgültig; der Verfrachter handelt ohne Fristsetzung."
    evaluation ({ default with graceSet := .no, graceExpired := .no, nothingInGrace := .no, refusal := .yes, partlyLoaded := .yes, nothingLoaded := .no, claimed := 11000 } : Default).findings,
  mk "default-early" "Es ist offensichtlich, dass nicht verladen wird; die Zeit ist noch nicht abgelaufen."
    evaluation ({ default with countedDays := 6, obviouslyNone := .yes, graceSet := .no, graceExpired := .no, nothingInGrace := .no } : Default).findings
]

end Examples

def package : Package :=
  ⟨"voyage-charter", "Reisefrachtvertrag nach §§ 527–535 HGB", Examples.cases⟩

end GermanLegalLean.HGB.VoyageCharter
