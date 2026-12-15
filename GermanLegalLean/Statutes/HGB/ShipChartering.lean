import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.ShipChartering

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev bbDutySource := "hgb.553.1.1.bareboat-lessor-hands-over-crewless-ship"
abbrev bbRentSource := "hgb.553.2.1.bareboat-tenant-pays-rent"
abbrev bbAdvanceSource := "hgb.553.2.2.bareboat-rent-half-monthly-in-advance"
abbrev bbScopeSource := "hgb.553.3.1.subsection-applies-to-operation-for-sea-trade"
abbrev bbSupplementSource := "hgb.553.3.2.bareboat-first-section-of-book-four-supplements"
abbrev bbDeliverySource := "hgb.554.1.1.lessor-delivers-in-suitable-condition"
abbrev bbMaintainSource := "hgb.554.2.1.tenant-maintains-ship"
abbrev bbReturnSource := "hgb.554.2.2.tenant-returns-ship-in-same-condition"
abbrev bbSecureSource := "hgb.555.1.tenant-secures-lessors-rights-against-third-parties"
abbrev bbNoticeSource := "hgb.556.1.indefinite-bareboat-notice-to-saturday"
abbrev bbQuarterSource := "hgb.556.2.rent-by-months-notice-to-quarter-end"
abbrev tcDutySource := "hgb.557.1.1.time-charter-lessor-provides-crewed-ship"
abbrev tcFreightSource := "hgb.557.2.1.charterer-pays-time-freight"
abbrev tcScopeSource := "hgb.557.3.1.subsection-applies-to-operation-for-sea-trade"
abbrev tcSupplementSource := "hgb.557.3.2.time-charter-first-section-of-book-four-supplements"
abbrev writtenSource := "hgb.558.1.either-party-may-demand-written-record"
abbrev provisionSource := "hgb.559.1.1.ship-provided-at-agreed-time-and-place-in-suitable-condition"
abbrev withdrawalSource := "hgb.559.2.1.withdrawal-without-grace-period"
abbrev upkeepSource := "hgb.560.1.lessor-keeps-ship-in-contractual-condition"
abbrev seaworthySource := "hgb.560.2.lessor-ensures-seaworthiness-and-cargoworthiness"
abbrev employmentSource := "hgb.561.1.1.charterer-decides-on-employment"
abbrev safePortSource := "hgb.561.1.2.charterer-chooses-safe-port-with-due-care"
abbrev navigationSource := "hgb.561.2.1.lessor-responsible-for-navigation-and-operation"
abbrev subCharterSource := "hgb.561.3.1.charterer-may-sub-charter"
abbrev informSource := "hgb.562.1.mutual-duty-to-inform"
abbrev loadingSource := "hgb.563.1.1.charterer-loads-and-discharges"
abbrev loadingSafeSource := "hgb.563.2.1.loading-must-not-impair-seaworthiness"
abbrev fixedCostSource := "hgb.564.1.1.lessor-bears-fixed-operating-costs"
abbrev variableCostSource := "hgb.564.2.1.charterer-bears-variable-operating-costs"
abbrev fuelSource := "hgb.564.2.2.charterer-procures-fuel-of-commercial-quality"
abbrev advanceSource := "hgb.565.1.1.time-freight-half-monthly-in-advance"
abbrev offHireSource := "hgb.565.2.1.freight-lapses-while-ship-unavailable-in-lessors-risk"
abbrev reducedSource := "hgb.565.2.2.reduced-use-reduces-freight"
abbrev lienGoodsSource := "hgb.566.1.1.lien-on-goods-on-board-owned-by-charterer"
abbrev lienNoGoodFaithSource := "hgb.566.1.2.no-good-faith-acquisition-of-the-lien"
abbrev lienFreightSource := "hgb.566.2.1.lien-on-freight-claims-fulfilled-with-the-ship"
abbrev lienDebtorSource := "hgb.566.2.2.debtor-with-knowledge-pays-only-the-lessor"
abbrev lienDepositSource := "hgb.566.2.3.debtor-may-deposit-until-notified"
abbrev lienFutureSource := "hgb.566.3.1.no-lien-for-future-damages-or-undue-freight"
abbrev breachSource := "hgb.567.1.breach-follows-the-general-rules-of-the-civil-code"
abbrev retentionSource := "hgb.568.1.lessor-may-withhold-performance-while-freight-is-due-and-unpaid"
abbrev returnSource := "hgb.569.1.1.return-at-agreed-place"
abbrev returnExtraSource := "hgb.569.2.1.return-where-the-ship-is-on-extraordinary-termination"
abbrev damagesSource := "hgb.569.2.2.party-responsible-for-the-ground-compensates-early-end"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

inductive Kind where
  | bareboat | timeCharter | other
  deriving BEq, DecidableEq, Repr

inductive Phase where
  | delivery | running | ended
  deriving BEq, DecidableEq, Repr

/-- Rolle der handelnden Partei: Vermieter beziehungsweise Zeitvercharterer, Mieter beziehungsweise Zeitcharterer. -/
inductive Party where
  | lessor | charterer | other
  deriving BEq, DecidableEq, Repr

def Party.text : Party → String
  | .lessor => "der Vermieter (Zeitvercharterer)"
  | .charterer => "der Mieter (Zeitcharterer)"
  | .other => "ein Dritter"

inductive Cost where
  | crew | equipment | upkeep | hullInsurance | portDues | pilotage | tug | extraInsurance | fuel | other
  deriving BEq, DecidableEq, Repr

/-- Feste Kosten des Schiffsbetriebs (§ 564 Absatz 1). -/
def Cost.isFixed : Cost → Bool
  | .crew | .equipment | .upkeep | .hullInsurance => true
  | _ => false

/-- Variable Kosten des Schiffsbetriebs (§ 564 Absatz 2 Satz 1). -/
def Cost.isVariable : Cost → Bool
  | .portDues | .pilotage | .tug | .extraInsurance => true
  | _ => false

inductive LienClaim where
  | freight | damages | other
  deriving BEq, DecidableEq, Repr

structure Charter where
  party : String
  atTime : Moment
  kind : Kind
  phase : Phase := .running
  actor : Party := .other
  pinnedVersionApplies : Evidence := .unknown
  /-- Der Mieter oder Zeitcharterer schließt den Vertrag, um das Schiff zum Erwerb durch Seefahrt zu betreiben. -/
  forSeaTrade : Evidence := .unknown
  seagoingShip : Evidence := .unknown
  crewed : Evidence := .unknown
  /-- Handelsgewerbe nach § 1 Absatz 2 oder Eintragung der Firma nach § 2. -/
  commercialTrader : Evidence := .unknown
  /-- Nummer des HGB-Paragraphen, dessen ergänzende Anwendung geprüft wird. -/
  norm : Nat := 0
  timeAsAgreed : Evidence := .unknown
  placeAsAgreed : Evidence := .unknown
  suitable : Evidence := .unknown
  maintained : Evidence := .unknown
  returnedSameState : Evidence := .unknown
  rightsSecured : Evidence := .unknown
  /-- Miete je Halbmonat beziehungsweise Zeitfracht je Tag. -/
  rent : Nat := 0
  ratePerDay : Nat := 0
  otherAgreement : Evidence := .unknown
  periodStart : Option PlainDate := none
  periodDays : Nat := 15
  paidOn : Option PlainDate := none
  indefinite : Evidence := .unknown
  rentByMonths : Evidence := .unknown
  noticeDay : Option PlainDate := none
  endDay : Option PlainDate := none
  fixedDateAgreed : Evidence := .unknown
  unfulfilled : Evidence := .unknown
  obviousBreach : Evidence := .unknown
  seaworthy : Evidence := .unknown
  cargoUse : Evidence := .unknown
  cargoworthy : Evidence := .unknown
  loadingImpairs : Evidence := .unknown
  portInstructed : Evidence := .unknown
  dueCare : Evidence := .unknown
  subCharter : Evidence := .unknown
  informed : Evidence := .unknown
  cost : Cost := .other
  fuelQuality : Evidence := .unknown
  /-- Zeitfracht, die für den Zeitraum verlangt wird. -/
  freightClaimed : Nat := 0
  offHireRisk : Evidence := .unknown
  offFrom : Option PlainDate := none
  offTo : Option PlainDate := none
  reducedUse : Evidence := .unknown
  usagePercent : Nat := 100
  lienClaim : LienClaim := .freight
  claimFromContract : Evidence := .unknown
  onBoard : Evidence := .unknown
  ownedByCharterer : Evidence := .unknown
  lessorGoodFaith : Evidence := .unknown
  subClaim : Evidence := .unknown
  debtorKnows : Evidence := .unknown
  notified : Evidence := .unknown
  damagesFuture : Evidence := .unknown
  claimDueOn : Option PlainDate := none
  dutyBreached : Evidence := .unknown
  specialProvision : Evidence := .unknown
  agreedPlace : String := ""
  returnPlace : String := ""
  shipPlace : String := ""
  extraordinary : Evidence := .unknown
  attributable : Evidence := .unknown
  deriving Repr

/-- Umkehrung eines Belegs; unbekannt bleibt unbekannt. -/
private def flip : Evidence → Evidence
  | .yes => .no
  | .no => .yes
  | e => e

private def dayNo (d : PlainDate) : Int := d.toDaysSinceUNIXEpoch.val

/-- Wochentag mit Montag = 0 (der 1. Januar 1970 war ein Donnerstag). -/
def weekdayNo (d : PlainDate) : Int := (dayNo d + 3) % 7

/-- Frühestes Ende nach § 556 Satz 1: Kündigung spätestens am Montag (erster Werktag der Woche) zum Ablauf des folgenden Sonnabends. -/
def earliestEnd (d : PlainDate) : PlainDate :=
  let w := weekdayNo d
  d.addDays (.ofNat (if w == 0 then 5 else (12 - w).toNat))

/-- Letzter Tag eines Kalendervierteljahrs. -/
def isQuarterEnd (d : PlainDate) : Bool :=
  let n := d.addDays 1
  n.day.val == 1 && [1, 4, 7, 10].contains n.month.val

private def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt

def Charter.scope (a : Charter) (source : String) (k : Kind) : Guard := .all [
  .check "Die Partei ist bezeichnet" (!a.party.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .check "Es liegt ein Vertrag der in der Vorschrift genannten Art vor" (a.kind == k),
  .fact "Der Vertrag wird abgeschlossen, um das Schiff zum Erwerb durch Seefahrt zu betreiben" a.forSeaTrade [source]]

def Charter.phaseIs (p : Phase) (a : Charter) : Guard :=
  .check "Das Vertragsverhältnis befindet sich in der von der Vorschrift erfassten Phase" (a.phase == p)

def Charter.delivered (a : Charter) : Guard := .all [
  .fact "Das Schiff steht zur vereinbarten Zeit bereit" a.timeAsAgreed [],
  .fact "Das Schiff steht am vereinbarten Ort bereit" a.placeAsAgreed [],
  .fact "Das Schiff ist in einem zum vertragsgemäßen Gebrauch geeigneten Zustand" a.suitable []]

/-! ### Schiffsmiete: §§ 553 bis 556 -/

def Charter.bbLessor (a : Charter) : Guard := .all [
  a.scope bbDutySource .bareboat,
  .fact "Das Schiff ist ein bestimmtes Seeschiff" a.seagoingShip [bbDutySource],
  .fact "Das Schiff wird ohne Besatzung überlassen" (flip a.crewed) [bbDutySource]]

def Charter.bbRent (a : Charter) : Guard := .all [
  a.scope bbRentSource .bareboat,
  .check "Eine Miete ist vereinbart" (a.rent > 0)]

def Charter.bbAdvance (a : Charter) : Guard := .all [
  a.scope bbAdvanceSource .bareboat,
  .check "Eine Miete ist vereinbart" (a.rent > 0),
  .deny (.fact "Die Parteien haben eine andere Fälligkeit vereinbart" a.otherAgreement [bbAdvanceSource]),
  .check "Der Beginn des Halbmonatszeitraums ist angegeben" a.periodStart.isSome]

def Charter.bbScope (a : Charter) : Guard := a.scope bbScopeSource .bareboat

def Charter.supplements (a : Charter) (source : String) (k : Kind) : Guard := .all [
  a.scope source k,
  .fact "Der Mieter betreibt ein Handelsgewerbe oder seine Firma ist eingetragen" (flip a.commercialTrader) [source],
  .check "Die §§ 348 bis 350 sind ausgenommen" (!(348 ≤ a.norm && a.norm ≤ 350))]

def Charter.bbSupplement (a : Charter) : Guard := a.supplements bbSupplementSource .bareboat

def Charter.tcSupplement (a : Charter) : Guard := a.supplements tcSupplementSource .timeCharter

def Charter.bbDelivery (a : Charter) : Guard := .all [
  a.scope bbDeliverySource .bareboat, a.phaseIs .delivery, a.delivered]

def Charter.bbMaintain (a : Charter) : Guard := .all [
  a.scope bbMaintainSource .bareboat, a.phaseIs .running,
  .fact "Der Mieter hält das Schiff in einem zum vertragsgemäßen Gebrauch geeigneten Zustand" a.maintained [bbMaintainSource]]

def Charter.bbReturn (a : Charter) : Guard := .all [
  a.scope bbReturnSource .bareboat, a.phaseIs .ended,
  .fact "Das Schiff wird im selben Zustand abzüglich vertragsgemäßer Abnutzung zurückgegeben" a.returnedSameState [bbReturnSource]]

def Charter.bbSecure (a : Charter) : Guard := .all [
  a.scope bbSecureSource .bareboat, a.phaseIs .running,
  .fact "Der Mieter sichert die Rechte des Vermieters gegenüber Dritten" a.rightsSecured [bbSecureSource]]

def Charter.noticeText (a : Charter) : String :=
  match a.noticeDay with
  | some d => s!"frühestes Ende {BGB.Deadlines.dateText (earliestEnd d)}"
  | none => "frühestes Ende offen"

def Charter.bbNotice (a : Charter) : Guard := .all [
  a.scope bbNoticeSource .bareboat,
  .fact "Das Mietverhältnis ist auf unbestimmte Zeit eingegangen" a.indefinite [bbNoticeSource],
  .deny (.fact "Die Miete ist nach Monaten oder längeren Zeitabschnitten bemessen" a.rentByMonths [bbNoticeSource]),
  match a.noticeDay, a.endDay with
  | some n, some e => .all [
      .check "Das Vertragsende ist ein Sonnabend" (weekdayNo e == 5),
      .check "Das Vertragsende liegt nicht vor dem Ablauf des auf den ersten Werktag folgenden Sonnabends"
        (onOrBefore (earliestEnd n) e)]
  | _, _ => .check "Kündigungstag und Vertragsende sind angegeben" false]

def Charter.bbQuarter (a : Charter) : Guard := .all [
  a.scope bbQuarterSource .bareboat,
  .fact "Die Miete ist nach Monaten oder längeren Zeitabschnitten bemessen" a.rentByMonths [bbQuarterSource],
  .check "Das Vertragsende ist angegeben" a.endDay.isSome,
  .check "Das Vertragsende ist der Ablauf eines Kalendervierteljahrs" (a.endDay.any isQuarterEnd)]

/-! ### Zeitcharter: §§ 557 bis 569 -/

def Charter.tcLessor (a : Charter) : Guard := .all [
  a.scope tcDutySource .timeCharter,
  .fact "Das Schiff ist ein bestimmtes Seeschiff" a.seagoingShip [tcDutySource],
  .fact "Das Schiff wird mit Besatzung überlassen" a.crewed [tcDutySource]]

def Charter.tcFreight (a : Charter) : Guard := .all [
  a.scope tcFreightSource .timeCharter,
  .check "Eine Zeitfracht ist vereinbart" (a.ratePerDay > 0)]

def Charter.tcScope (a : Charter) : Guard := a.scope tcScopeSource .timeCharter

def Charter.partyOfContract (a : Charter) : Bool := a.actor != .other

def Charter.written (a : Charter) : Guard := .all [
  a.scope writtenSource .timeCharter,
  .check "Die verlangende Person ist Partei des Zeitchartervertrags" a.partyOfContract]

def Charter.tcProvision (a : Charter) : Guard := .all [
  a.scope provisionSource .timeCharter, a.phaseIs .delivery, a.delivered]

def Charter.withdrawal (a : Charter) : Guard := .all [
  a.scope withdrawalSource .timeCharter,
  .fact "Die Bereitstellung zu einem bestimmten Termin oder innerhalb einer bestimmten Frist ist vereinbart" a.fixedDateAgreed [withdrawalSource],
  .any [.fact "Die Vereinbarung wird nicht erfüllt" a.unfulfilled [withdrawalSource],
        .fact "Es ist offensichtlich, dass die Vereinbarung nicht erfüllt werden wird" a.obviousBreach [withdrawalSource]]]

def Charter.upkeep (a : Charter) : Guard := .all [
  a.scope upkeepSource .timeCharter, a.phaseIs .running,
  .fact "Der Zeitvercharterer hält das Schiff in einem zum vertragsgemäßen Gebrauch geeigneten Zustand" a.maintained [upkeepSource]]

def Charter.seaworthyDuty (a : Charter) : Guard := .all [
  a.scope seaworthySource .timeCharter, a.phaseIs .running,
  .fact "Das Schiff ist seetüchtig" a.seaworthy [seaworthySource],
  .any [.fact "Das Schiff wird nicht zur Beförderung von Gütern verwendet" (flip a.cargoUse) [seaworthySource],
        .fact "Das Schiff ist ladungstüchtig" a.cargoworthy [seaworthySource]]]

def Charter.employment (a : Charter) : Guard := .all [
  a.scope employmentSource .timeCharter,
  .check "Der Zeitcharterer bestimmt über die Verwendung des Schiffes" (a.actor == .charterer)]

def Charter.safePort (a : Charter) : Guard := .all [
  a.scope safePortSource .timeCharter,
  .check "Der Zeitcharterer ist die handelnde Partei" (a.actor == .charterer),
  .fact "Der Zeitcharterer weist an, einen bestimmten Hafen oder Liegeplatz anzulaufen" a.portInstructed [safePortSource],
  .fact "Der Hafen oder Liegeplatz wurde mit der gebotenen Sorgfalt als sicher ausgewählt" a.dueCare [safePortSource]]

def Charter.navigation (a : Charter) : Guard := .all [
  a.scope navigationSource .timeCharter,
  .check "Der Zeitvercharterer führt und bedient das Schiff" (a.actor == .lessor)]

def Charter.subChartering (a : Charter) : Guard := .all [
  a.scope subCharterSource .timeCharter,
  .check "Der Zeitcharterer ist die handelnde Partei" (a.actor == .charterer),
  .fact "Das Schiff wird an einen Dritten verchartert" a.subCharter [subCharterSource]]

def Charter.inform (a : Charter) : Guard := .all [
  a.scope informSource .timeCharter,
  .check "Die handelnde Partei ist Zeitvercharterer oder Zeitcharterer" a.partyOfContract,
  .fact "Die andere Partei ist über alle bedeutsamen Umstände unterrichtet" a.informed [informSource]]

def Charter.loading (a : Charter) : Guard := .all [
  a.scope loadingSource .timeCharter,
  .fact "Das Schiff wird zur Beförderung von Gütern verwendet" a.cargoUse [loadingSource],
  .check "Der Zeitcharterer verlädt und löscht" (a.actor == .charterer)]

def Charter.loadingSafe (a : Charter) : Guard := .all [
  a.scope loadingSafeSource .timeCharter,
  .fact "Das Schiff wird zur Beförderung von Gütern verwendet" a.cargoUse [loadingSafeSource],
  .deny (.fact "Die Verladung beeinträchtigt die Seetüchtigkeit des Schiffes" a.loadingImpairs [loadingSafeSource])]

def Charter.fixedCosts (a : Charter) : Guard := .all [
  a.scope fixedCostSource .timeCharter,
  .check "Es handelt sich um feste Kosten des Schiffsbetriebs" a.cost.isFixed,
  .check "Der Zeitvercharterer trägt die Kosten" (a.actor == .lessor)]

def Charter.variableCosts (a : Charter) : Guard := .all [
  a.scope variableCostSource .timeCharter,
  .check "Es handelt sich um variable Kosten des Schiffsbetriebs" a.cost.isVariable,
  .check "Der Zeitcharterer trägt die Kosten" (a.actor == .charterer)]

def Charter.fuel (a : Charter) : Guard := .all [
  a.scope fuelSource .timeCharter,
  .check "Es geht um den Treibstoff" (a.cost == .fuel),
  .check "Der Zeitcharterer beschafft den Treibstoff" (a.actor == .charterer),
  .fact "Der Treibstoff hat handelsübliche Qualität" a.fuelQuality [fuelSource]]

def Charter.advance (a : Charter) : Guard := .all [
  a.scope advanceSource .timeCharter,
  .check "Eine Zeitfracht ist vereinbart" (a.ratePerDay > 0),
  .deny (.fact "Die Parteien haben eine andere Fälligkeit vereinbart" a.otherAgreement [advanceSource]),
  .check "Der Beginn des Halbmonatszeitraums ist angegeben" a.periodStart.isSome]

/-- Tage des Zeitraums, in denen das Schiff nicht zur Verfügung stand (beide Endtage eingeschlossen). -/
def Charter.offDays (a : Charter) : Nat :=
  match a.offFrom, a.offTo with
  | some f, some t => if onOrBefore f t then (dayNo t - dayNo f).toNat + 1 else 0
  | _, _ => 0

/-- Tage, für die wegen Risikos des Zeitvercharterers keine Zeitfracht geschuldet ist. -/
def Charter.lapsedDays (a : Charter) : Nat := if a.offHireRisk == .yes then min a.offDays a.periodDays else 0

/-- Geschuldete Zeitfracht des Zeitraums nach § 565 Absatz 2. -/
def Charter.payable (a : Charter) : Nat :=
  a.ratePerDay * (a.periodDays - a.lapsedDays) * (if a.reducedUse == .yes then a.usagePercent else 100) / 100

def Charter.offHire (a : Charter) : Guard := .all [
  a.scope offHireSource .timeCharter,
  .fact "Das Schiff stand dem Zeitcharterer wegen Umständen aus dem Risikobereich des Zeitvercharterers nicht zur Verfügung" a.offHireRisk [offHireSource],
  .check "Die Ausfalltage sind angegeben" (a.offDays > 0),
  .check "Die verlangte Zeitfracht entspricht der Zeitfracht abzüglich der Ausfalltage" (a.freightClaimed == a.payable)]

def Charter.reduced (a : Charter) : Guard := .all [
  a.scope reducedSource .timeCharter,
  .fact "Die vertragsgemäße Verwendung des Schiffes war gemindert" a.reducedUse [reducedSource],
  .check "Der Grad der Verwendbarkeit liegt unter 100 Prozent" (a.usagePercent < 100),
  .check "Die verlangte Zeitfracht entspricht der herabgesetzten Zeitfracht" (a.freightClaimed == a.payable)]

def Charter.freightText (a : Charter) : String :=
  s!"geschuldet {a.payable} für {a.periodDays - a.lapsedDays} Tage"

/-- Ausschluss des Pfandrechts nach § 566 Absatz 3. -/
def Charter.futureClaim (a : Charter) : Guard := .all [
  a.scope lienFutureSource .timeCharter,
  .any [.all [.check "Es geht um eine Entschädigungsforderung" (a.lienClaim == .damages),
              .fact "Die Entschädigungsforderung ist noch nicht entstanden" a.damagesFuture [lienFutureSource]],
        .all [.check "Es geht um Zeitfracht" (a.lienClaim == .freight),
              .check "Die Zeitfracht ist noch nicht fällig"
                (a.claimDueOn.any fun d => compare a.atTime.day d == .lt)]]]

def Charter.lienGoods (a : Charter) : Guard := .all [
  a.scope lienGoodsSource .timeCharter,
  .fact "Die Forderung folgt aus dem Zeitchartervertrag" a.claimFromContract [lienGoodsSource],
  .fact "Die Sache befindet sich an Bord des Schiffes (auch Treibstoff)" a.onBoard [lienGoodsSource],
  .fact "Die Sache steht im Eigentum des Zeitcharterers" a.ownedByCharterer [lienGoodsSource],
  .deny a.futureClaim]

def Charter.lienNoGoodFaith (a : Charter) : Guard := .all [
  a.scope lienNoGoodFaithSource .timeCharter,
  .fact "Die Sache an Bord steht nicht im Eigentum des Zeitcharterers" (flip a.ownedByCharterer) [lienNoGoodFaithSource],
  .fact "Der Zeitvercharterer hielt den Zeitcharterer für den Eigentümer" a.lessorGoodFaith [lienNoGoodFaithSource]]

def Charter.lienFreight (a : Charter) : Guard := .all [
  a.scope lienFreightSource .timeCharter,
  .fact "Die Forderung folgt aus dem Zeitchartervertrag" a.claimFromContract [lienFreightSource],
  .fact "Die Forderung des Zeitcharterers folgt aus einem Fracht- oder Unterzeitchartervertrag, der mit dem Schiff erfüllt wird" a.subClaim [lienFreightSource],
  .deny a.futureClaim]

def Charter.lienDebtor (a : Charter) : Guard := .all [
  a.lienFreight,
  .fact "Der Schuldner kennt das Pfandrecht" a.debtorKnows [lienDebtorSource]]

def Charter.lienDeposit (a : Charter) : Guard := .all [
  a.lienDebtor,
  .deny (.fact "Der Zeitcharterer hat dem Schuldner das Pfandrecht angezeigt" a.notified [lienDepositSource])]

def Charter.breach (a : Charter) : Guard := .all [
  a.scope breachSource .timeCharter,
  .fact "Eine Partei hat eine Pflicht aus dem Zeitchartervertrag verletzt" a.dutyBreached [breachSource],
  .deny (.fact "Der Unterabschnitt trifft eine Sonderregelung für die Pflichtverletzung" a.specialProvision [breachSource])]

/-- Fällig ist die Zeitfracht am ersten Tag des Halbmonatszeitraums. -/
def Charter.freightDue (a : Charter) : Bool := a.periodStart.any fun d => onOrBefore d a.atTime.day

def Charter.retention (a : Charter) : Guard := .all [
  a.scope retentionSource .timeCharter,
  .check "Ein Anspruch auf Zeitfracht ist fällig" a.freightDue,
  .check "Die fällige Zeitfracht ist nicht gezahlt" a.paidOn.isNone]

def Charter.returnAgreed (a : Charter) : Guard := .all [
  a.scope returnSource .timeCharter, a.phaseIs .ended,
  .deny (.fact "Das Vertragsverhältnis endet durch außerordentliche Kündigung" a.extraordinary [returnSource]),
  .check "Rückgabeort und vereinbarter Ort sind angegeben" (!a.agreedPlace.isEmpty),
  .check "Das Schiff wird am vereinbarten Ort zurückgegeben" (a.returnPlace == a.agreedPlace)]

def Charter.returnWhereItIs (a : Charter) : Guard := .all [
  a.scope returnExtraSource .timeCharter, a.phaseIs .ended,
  .fact "Das Vertragsverhältnis endet durch außerordentliche Kündigung" a.extraordinary [returnExtraSource],
  .check "Der Aufenthaltsort des Schiffes ist angegeben" (!a.shipPlace.isEmpty),
  .check "Das Schiff wird dort zurückgegeben, wo es sich bei Wirksamwerden der Kündigung befindet" (a.returnPlace == a.shipPlace)]

def Charter.compensates (a : Charter) : Guard := .all [
  a.scope damagesSource .timeCharter,
  .fact "Das Vertragsverhältnis endet durch außerordentliche Kündigung" a.extraordinary [damagesSource],
  .check "Die Partei, die den Grund zu vertreten hat, ist bestimmt" a.partyOfContract,
  .fact "Die Partei hat den Grund der Kündigung zu vertreten" a.attributable [damagesSource]]

def Charter.findings (a : Charter) : List (Branch String) :=
  let b := branch a.party a.atTime.tick?
  [b "bb-duty" [bbDutySource] "Der Vermieter hat dem Mieter das bestimmte Seeschiff ohne Besatzung zu überlassen und den Gebrauch zu gewähren" a.bbLessor,
   b "bb-rent" [bbRentSource] "Der Mieter schuldet die vereinbarte Miete" a.bbRent,
   b "bb-advance" [bbAdvanceSource]
     s!"Die Miete ist halbmonatlich im Voraus zu entrichten; fällig am {a.periodStart.elim "offen" BGB.Deadlines.dateText}" a.bbAdvance,
   b "bb-scope" [bbScopeSource] "Der Unterabschnitt gilt für den Schiffsmietvertrag" a.bbScope,
   b "bb-supplement" [bbSupplementSource]
     "Die Vorschriften des Ersten Abschnitts des Vierten Buches gelten ergänzend, nicht aber die §§ 348 bis 350"
     a.bbSupplement,
   b "bb-delivery" [bbDeliverySource] "Der Vermieter hat das Schiff vertragsgemäß übergeben" a.bbDelivery,
   b "bb-maintain" [bbMaintainSource] "Der Mieter hat das Schiff in einem zum vertragsgemäßen Gebrauch geeigneten Zustand erhalten" a.bbMaintain,
   b "bb-return" [bbReturnSource] "Der Mieter hat das Schiff im selben Zustand zurückgegeben" a.bbReturn,
   b "bb-secure" [bbSecureSource] "Der Mieter hat die Rechte des Vermieters gegenüber Dritten gesichert" a.bbSecure,
   b "bb-notice" [bbNoticeSource] s!"Die Kündigung ist zum Ablauf des Sonnabends zulässig; {a.noticeText}" a.bbNotice,
   b "bb-quarter" [bbQuarterSource] "Die Kündigung ist zum Ablauf des Kalendervierteljahrs zulässig" a.bbQuarter,
   b "tc-duty" [tcDutySource] "Der Zeitvercharterer hat dem Zeitcharterer das bestimmte Seeschiff mit Besatzung auf Zeit zu überlassen" a.tcLessor,
   b "tc-freight" [tcFreightSource] "Der Zeitcharterer schuldet die vereinbarte Zeitfracht" a.tcFreight,
   b "tc-scope" [tcScopeSource] "Der Unterabschnitt gilt für den Zeitchartervertrag" a.tcScope,
   b "tc-supplement" [tcSupplementSource]
     "Die Vorschriften des Ersten Abschnitts des Vierten Buches gelten ergänzend, nicht aber die §§ 348 bis 350"
     a.tcSupplement,
   b "written" [writtenSource] "Die Partei kann die schriftliche Beurkundung des Zeitchartervertrags verlangen" a.written,
   b "provision" [provisionSource] "Das Schiff wurde vertragsgemäß bereitgestellt" a.tcProvision,
   b "withdrawal" [withdrawalSource] "Der Zeitcharterer kann ohne Fristsetzung vom Vertrag zurücktreten" a.withdrawal,
   b "upkeep" [upkeepSource] "Der Zeitvercharterer hat das Schiff in vertragsgemäßem Zustand erhalten" a.upkeep,
   b "seaworthy" [seaworthySource] "Das Schiff ist seetüchtig und gegebenenfalls ladungstüchtig" a.seaworthyDuty,
   b "employment" [employmentSource] "Der Zeitcharterer bestimmt über die Verwendung des Schiffes" a.employment,
   b "safe-port" [safePortSource] "Der Zeitcharterer hat einen sicheren Hafen oder Liegeplatz mit der gebotenen Sorgfalt ausgewählt" a.safePort,
   b "navigation" [navigationSource] "Der Zeitvercharterer ist für die Führung und sonstige Bedienung des Schiffes verantwortlich" a.navigation,
   b "sub-charter" [subCharterSource] "Der Zeitcharterer darf das Schiff an einen Dritten verchartern" a.subChartering,
   b "inform" [informSource] "Die Parteien haben sich über alle bedeutsamen Umstände unterrichtet" a.inform,
   b "loading" [loadingSource] "Der Zeitcharterer hat die Güter zu verladen und zu löschen" a.loading,
   b "loading-safe" [loadingSafeSource] "Die Verladung hat die Seetüchtigkeit des Schiffes nicht beeinträchtigt" a.loadingSafe,
   b "fixed-costs" [fixedCostSource] "Der Zeitvercharterer trägt die festen Kosten des Schiffsbetriebs" a.fixedCosts,
   b "variable-costs" [variableCostSource] "Der Zeitcharterer trägt die variablen Kosten des Schiffsbetriebs" a.variableCosts,
   b "fuel" [fuelSource] "Der Zeitcharterer hat den Treibstoff in handelsüblicher Qualität zu beschaffen" a.fuel,
   b "advance" [advanceSource]
     s!"Die Zeitfracht ist halbmonatlich im Voraus zu zahlen; fällig am {a.periodStart.elim "offen" BGB.Deadlines.dateText}" a.advance,
   b "off-hire" [offHireSource] s!"Für die Ausfallzeit ist keine Zeitfracht zu zahlen; {a.freightText}" a.offHire,
   b "reduced" [reducedSource] s!"Wegen geminderter Verwendbarkeit ist eine herabgesetzte Zeitfracht zu zahlen; {a.freightText}" a.reduced,
   b "lien-goods" [lienGoodsSource] "Der Zeitvercharterer hat ein Pfandrecht an den Sachen an Bord im Eigentum des Zeitcharterers" a.lienGoods,
   b "lien-no-good-faith" [lienNoGoodFaithSource]
     "An fremden Sachen an Bord entsteht das Pfandrecht nicht kraft guten Glaubens" a.lienNoGoodFaith,
   b "lien-freight" [lienFreightSource] "Der Zeitvercharterer hat ein Pfandrecht an den Forderungen des Zeitcharterers aus Fracht- und Unterzeitchartern" a.lienFreight,
   b "lien-debtor" [lienDebtorSource] "Der Schuldner der Forderung kann nur noch an den Zeitvercharterer leisten" a.lienDebtor,
   b "lien-deposit" [lienDepositSource] "Der Schuldner darf hinterlegen, solange ihm das Pfandrecht nicht angezeigt ist" a.lienDeposit,
   b "lien-future" [lienFutureSource] "Für künftige Entschädigungsforderungen und nicht fällige Zeitfracht besteht kein Pfandrecht" a.futureClaim,
   b "breach" [breachSource] "Die Rechtsfolgen der Pflichtverletzung richten sich nach den allgemeinen Vorschriften des Bürgerlichen Gesetzbuchs" a.breach,
   b "retention" [retentionSource] "Der Zeitvercharterer darf seine Leistungen verweigern, solange die fällige Zeitfracht nicht gezahlt ist" a.retention,
   b "return" [returnSource] "Der Zeitcharterer hat das Schiff am vereinbarten Ort zurückgegeben" a.returnAgreed,
   b "return-where-it-is" [returnExtraSource] "Der Zeitcharterer hat das Schiff dort zurückzugeben, wo es sich bei Wirksamwerden der Kündigung befindet" a.returnWhereItIs,
   b "compensates" [damagesSource]
     s!"Zum Ersatz des Schadens aus der vorzeitigen Beendigung ist verpflichtet: {a.actor.text}" a.compensates]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩

/-- Schiffsmiete in der Mietzeit. -/
def bareboat : Charter :=
  { party := "Nordsee Tonnage GmbH", atTime := evaluation, kind := .bareboat, phase := .running,
    pinnedVersionApplies := .yes, forSeaTrade := .yes, seagoingShip := .yes, crewed := .no,
    commercialTrader := .yes, rent := 40000, otherAgreement := .no, periodStart := some (date("2026-12-01")),
    maintained := .yes, rightsSecured := .yes, indefinite := .yes, rentByMonths := .no }

def bareboatHandover : Charter :=
  { bareboat with phase := .delivery, timeAsAgreed := .yes, placeAsAgreed := .yes, suitable := .yes }

def bareboatEnded : Charter := { bareboat with phase := .ended, returnedSameState := .yes }

/-- Zeitcharter in der Charterzeit; Handelnder ist der Zeitvercharterer. -/
def timeCharter : Charter :=
  { party := "Hanse Reederei AG", atTime := evaluation, kind := .timeCharter, phase := .running, actor := .lessor,
    pinnedVersionApplies := .yes, forSeaTrade := .yes, seagoingShip := .yes, crewed := .yes,
    commercialTrader := .yes, ratePerDay := 8000, otherAgreement := .no, periodStart := some (date("2026-12-01")),
    maintained := .yes, seaworthy := .yes, cargoUse := .yes, cargoworthy := .yes, loadingImpairs := .no,
    informed := .yes, cost := .crew, offHireRisk := .no, reducedUse := .no, ownedByCharterer := .yes,
    claimFromContract := .yes, onBoard := .yes, damagesFuture := .no, dutyBreached := .no,
    specialProvision := .no, extraordinary := .no, paidOn := some (date("2026-12-01")) }

def charterer : Charter :=
  { timeCharter with actor := .charterer, cost := .portDues, portInstructed := .yes, dueCare := .yes, subCharter := .yes }

def unpaid : Charter := { timeCharter with paidOn := none }

def offHired : Charter :=
  { timeCharter with
    offHireRisk := .yes, offFrom := some (date("2026-12-05")), offTo := some (date("2026-12-07")), freightClaimed := 96000 }

def reducedUse : Charter :=
  { timeCharter with reducedUse := .yes, usagePercent := 75, freightClaimed := 90000 }

def subFreight : Charter :=
  { timeCharter with lienClaim := .freight, subClaim := .yes, debtorKnows := .yes, notified := .no }

def returned : Charter :=
  { timeCharter with phase := .ended, agreedPlace := "Rotterdam", returnPlace := "Rotterdam" }

def terminated : Charter :=
  { timeCharter with
    phase := .ended, extraordinary := .yes, agreedPlace := "Rotterdam", shipPlace := "Hamburg", returnPlace := "Hamburg",
    actor := .charterer, attributable := .yes }

theorem bareboat_duties_follow_the_phase_of_the_contract :
    bareboat.bbLessor.established ∧ bareboat.bbRent.established ∧ bareboat.bbAdvance.established ∧
    bareboat.bbScope.established ∧ bareboat.bbMaintain.established ∧ bareboat.bbSecure.established ∧
    bareboat.bbDelivery.established false ∧ bareboatHandover.bbDelivery.established ∧
    ({ bareboatHandover with suitable := .no } : Charter).bbDelivery.established false ∧
    bareboatEnded.bbReturn.established ∧ bareboat.bbReturn.established false ∧
    ({ bareboatEnded with returnedSameState := .no } : Charter).bbReturn.established false ∧
    ({ bareboat with maintained := .no } : Charter).bbMaintain.established false ∧
    ({ bareboat with crewed := .yes } : Charter).bbLessor.established false ∧
    ({ bareboat with forSeaTrade := .no } : Charter).bbScope.established false ∧
    ({ bareboat with otherAgreement := .yes } : Charter).bbAdvance.established false := by decide +kernel

theorem the_notice_periods_are_computed_from_weekday_and_quarter :
    weekdayNo (date("2026-12-07")) = 0 ∧ weekdayNo (date("2026-12-12")) = 5 ∧
    earliestEnd (date("2026-12-07")) = date("2026-12-12") ∧
    earliestEnd (date("2026-12-08")) = date("2026-12-19") ∧
    earliestEnd (date("2026-12-13")) = date("2026-12-19") ∧
    isQuarterEnd (date("2026-12-31")) ∧ isQuarterEnd (date("2027-03-31")) ∧ !isQuarterEnd (date("2026-12-15")) ∧
    ({ bareboat with noticeDay := some (date("2026-12-07")), endDay := some (date("2026-12-12")) } : Charter).bbNotice.established ∧
    ({ bareboat with noticeDay := some (date("2026-12-08")), endDay := some (date("2026-12-12")) } : Charter).bbNotice.established false ∧
    ({ bareboat with noticeDay := some (date("2026-12-08")), endDay := some (date("2026-12-19")) } : Charter).bbNotice.established ∧
    ({ bareboat with noticeDay := some (date("2026-12-07")), endDay := some (date("2026-12-14")) } : Charter).bbNotice.established false ∧
    ({ bareboat with rentByMonths := .yes, noticeDay := some (date("2026-11-02")), endDay := some (date("2026-12-31")) } : Charter).bbQuarter.established ∧
    ({ bareboat with rentByMonths := .yes, endDay := some (date("2026-12-15")) } : Charter).bbQuarter.established false ∧
    ({ bareboat with rentByMonths := .yes, noticeDay := some (date("2026-12-07")), endDay := some (date("2026-12-12")) } : Charter).bbNotice.established false := by
  decide +kernel

theorem the_first_section_of_book_four_supplements_except_348_to_350 :
    ({ bareboat with commercialTrader := .no, norm := 346 } : Charter).bbSupplement.established ∧
    ({ bareboat with commercialTrader := .no, norm := 349 } : Charter).bbSupplement.established false ∧
    ({ bareboat with commercialTrader := .yes, norm := 346 } : Charter).bbSupplement.established false ∧
    ({ timeCharter with commercialTrader := .no, norm := 351 } : Charter).tcSupplement.established ∧
    ({ timeCharter with commercialTrader := .no, norm := 348 } : Charter).tcSupplement.established false ∧
    timeCharter.tcLessor.established ∧ timeCharter.tcFreight.established ∧ timeCharter.tcScope.established ∧
    ({ timeCharter with crewed := .no } : Charter).tcLessor.established false ∧
    ({ timeCharter with kind := .bareboat } : Charter).tcLessor.established false := by decide +kernel

theorem duties_and_costs_are_allocated_between_the_parties :
    timeCharter.navigation.established ∧ timeCharter.fixedCosts.established ∧ timeCharter.upkeep.established ∧
    timeCharter.seaworthyDuty.established ∧ timeCharter.loadingSafe.established ∧ timeCharter.inform.established ∧
    charterer.employment.established ∧ charterer.safePort.established ∧ charterer.subChartering.established ∧
    charterer.loading.established ∧ charterer.variableCosts.established ∧ charterer.written.established ∧
    ({ charterer with cost := .fuel, fuelQuality := .yes } : Charter).fuel.established ∧
    ({ charterer with cost := .fuel, fuelQuality := .no } : Charter).fuel.established false ∧
    ({ charterer with cost := .crew } : Charter).fixedCosts.established false ∧
    ({ timeCharter with cost := .portDues } : Charter).variableCosts.established false ∧
    ({ timeCharter with cost := .portDues } : Charter).fixedCosts.established false ∧
    ({ timeCharter with actor := .charterer } : Charter).navigation.established false ∧
    timeCharter.employment.established false ∧ ({ charterer with dueCare := .no } : Charter).safePort.established false ∧
    ({ timeCharter with seaworthy := .no } : Charter).seaworthyDuty.established false ∧
    ({ timeCharter with cargoUse := .no, cargoworthy := .no } : Charter).seaworthyDuty.established ∧
    ({ timeCharter with cargoworthy := .no } : Charter).seaworthyDuty.established false ∧
    ({ timeCharter with loadingImpairs := .yes } : Charter).loadingSafe.established false ∧
    ({ timeCharter with actor := .other } : Charter).written.established false := by decide +kernel

theorem the_time_freight_is_computed_and_lapses_or_shrinks_with_the_availability_of_the_ship :
    offHired.offDays = 3 ∧ offHired.lapsedDays = 3 ∧ offHired.payable = 96000 ∧ offHired.offHire.established ∧
    ({ offHired with offHireRisk := .no } : Charter).payable = 120000 ∧
    ({ offHired with offHireRisk := .no } : Charter).offHire.established false ∧
    ({ offHired with freightClaimed := 120000 } : Charter).offHire.established false ∧
    reducedUse.payable = 90000 ∧ reducedUse.reduced.established ∧
    ({ reducedUse with usagePercent := 100 } : Charter).reduced.established false ∧
    ({ reducedUse with freightClaimed := 120000 } : Charter).reduced.established false ∧
    timeCharter.advance.established ∧ ({ timeCharter with otherAgreement := .yes } : Charter).advance.established false ∧
    unpaid.freightDue ∧ unpaid.retention.established ∧ timeCharter.retention.established false ∧
    ({ unpaid with periodStart := some (date("2026-12-20")) } : Charter).retention.established false ∧
    ({ timeCharter with offFrom := some (date("2026-12-07")), offTo := some (date("2026-12-05")) } : Charter).offDays = 0 := by
  decide +kernel

theorem the_lessors_lien_covers_goods_and_freight_but_not_future_or_undue_claims :
    timeCharter.lienGoods.established ∧ subFreight.lienFreight.established ∧ subFreight.lienDebtor.established ∧
    subFreight.lienDeposit.established ∧ ({ subFreight with notified := .yes } : Charter).lienDeposit.established false ∧
    ({ subFreight with debtorKnows := .no } : Charter).lienDebtor.established false ∧
    ({ timeCharter with ownedByCharterer := .no, lessorGoodFaith := .yes } : Charter).lienNoGoodFaith.established ∧
    ({ timeCharter with ownedByCharterer := .no, lessorGoodFaith := .yes } : Charter).lienGoods.established false ∧
    timeCharter.lienNoGoodFaith.established false ∧
    ({ timeCharter with lienClaim := .damages, damagesFuture := .yes } : Charter).futureClaim.established ∧
    ({ timeCharter with lienClaim := .damages, damagesFuture := .yes } : Charter).lienGoods.established false ∧
    ({ timeCharter with claimDueOn := some (date("2026-12-20")) } : Charter).futureClaim.established ∧
    ({ subFreight with claimDueOn := some (date("2026-12-20")) } : Charter).lienFreight.established false ∧
    ({ timeCharter with claimDueOn := some (date("2026-12-01")) } : Charter).futureClaim.established false ∧
    !({ timeCharter with damagesFuture := .unknown, lienClaim := .damages } : Charter).lienGoods.established := by
  decide +kernel

theorem withdrawal_breach_and_return_follow_the_agreement_and_the_termination :
    ({ timeCharter with phase := .delivery, timeAsAgreed := .yes, placeAsAgreed := .yes, suitable := .yes } : Charter).tcProvision.established ∧
    ({ timeCharter with fixedDateAgreed := .yes, unfulfilled := .yes } : Charter).withdrawal.established ∧
    ({ timeCharter with fixedDateAgreed := .yes, unfulfilled := .no, obviousBreach := .yes } : Charter).withdrawal.established ∧
    ({ timeCharter with fixedDateAgreed := .no, unfulfilled := .yes } : Charter).withdrawal.established false ∧
    ({ timeCharter with fixedDateAgreed := .yes, unfulfilled := .no, obviousBreach := .no } : Charter).withdrawal.established false ∧
    ({ timeCharter with dutyBreached := .yes } : Charter).breach.established ∧
    ({ timeCharter with dutyBreached := .yes, specialProvision := .yes } : Charter).breach.established false ∧
    returned.returnAgreed.established ∧ ({ returned with returnPlace := "Antwerpen" } : Charter).returnAgreed.established false ∧
    terminated.returnWhereItIs.established ∧ terminated.returnAgreed.established false ∧
    ({ terminated with returnPlace := "Rotterdam" } : Charter).returnWhereItIs.established false ∧
    terminated.compensates.established ∧ ({ terminated with attributable := .no } : Charter).compensates.established false ∧
    ({ terminated with extraordinary := .no } : Charter).compensates.established false := by decide +kernel

private def charterCase (id description : String) (a : Charter) : PackageCase :=
  ⟨"hgb-ship-chartering-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Pflichten, Kosten und Risiken werden der handelnden Partei zugeordnet; Mängel, Eigentum, Kenntnis und Verschulden werden als Belege eingegeben, Fristen, Ausfalltage und Zeitfracht werden berechnet."]⟩

def cases : List PackageCase := [
  charterCase "bareboat-handover" "Der Vermieter übergibt das Schiff zur vereinbarten Zeit am vereinbarten Ort in geeignetem Zustand." bareboatHandover,
  charterCase "bareboat-handover-defective" "Das übergebene Schiff ist zum vertragsgemäßen Gebrauch nicht geeignet."
    { bareboatHandover with suitable := .no },
  charterCase "bareboat-with-crew" "Der Vermieter stellt die Besatzung; das ist keine Schiffsmiete."
    { bareboat with crewed := .yes },
  charterCase "bareboat-running" "Der Mieter hält das Schiff instand und sichert die Rechte des Vermieters." bareboat,
  charterCase "bareboat-neglected" "Der Mieter vernachlässigt die Instandhaltung und sichert die Rechte nicht."
    { bareboat with maintained := .no, rightsSecured := .no },
  charterCase "bareboat-return" "Der Mieter gibt das Schiff im selben Zustand zurück." bareboatEnded,
  charterCase "bareboat-return-damaged" "Das Schiff wird mit Schäden jenseits der Abnutzung zurückgegeben."
    { bareboatEnded with returnedSameState := .no },
  charterCase "bareboat-rent-agreed-monthly" "Die Parteien haben abweichend eine nachschüssige Miete vereinbart."
    { bareboat with otherAgreement := .yes },
  charterCase "bareboat-no-sea-trade" "Der Mieter betreibt das Schiff nicht zum Erwerb durch Seefahrt."
    { bareboat with forSeaTrade := .no },
  charterCase "bareboat-non-merchant" "Ein nicht eingetragener Mieter ohne Handelsgewerbe; § 346 ist zu prüfen."
    { bareboat with commercialTrader := .no, norm := 346 },
  charterCase "bareboat-non-merchant-349" "Derselbe Mieter; geprüft wird die ergänzende Anwendung des § 349."
    { bareboat with commercialTrader := .no, norm := 349 },
  charterCase "bareboat-notice-monday" "Kündigung am Montag zum Ablauf des Sonnabends derselben Woche."
    { bareboat with noticeDay := some (date("2026-12-07")), endDay := some (date("2026-12-12")) },
  charterCase "bareboat-notice-too-late" "Kündigung am Dienstag zum Sonnabend derselben Woche."
    { bareboat with noticeDay := some (date("2026-12-08")), endDay := some (date("2026-12-12")) },
  charterCase "bareboat-notice-quarter" "Monatsmiete; Kündigung zum Ablauf des vierten Quartals."
    { bareboat with rentByMonths := .yes, noticeDay := some (date("2026-11-02")), endDay := some (date("2026-12-31")) },
  charterCase "bareboat-notice-mid-quarter" "Monatsmiete; Kündigung zur Quartalsmitte."
    { bareboat with rentByMonths := .yes, noticeDay := some (date("2026-11-02")), endDay := some (date("2026-12-15")) },
  charterCase "time-charter-lessor-side" "Der Zeitvercharterer führt das Schiff, trägt die Besatzungskosten und unterrichtet den Zeitcharterer." timeCharter,
  charterCase "time-charter-charterer-side" "Der Zeitcharterer bestimmt die Verwendung, wählt den Hafen sorgfältig, verlädt, trägt Hafengebühren und verchartert unter." charterer,
  charterCase "time-charter-fuel" "Der Zeitcharterer beschafft handelsüblichen Treibstoff."
    { charterer with cost := .fuel, fuelQuality := .yes },
  charterCase "time-charter-crew-costs-on-charterer" "Die Besatzungskosten werden dem Zeitcharterer berechnet."
    { charterer with cost := .crew },
  charterCase "time-charter-port-costs-on-lessor" "Die Hafengebühren werden dem Zeitvercharterer berechnet."
    { timeCharter with cost := .portDues },
  charterCase "time-charter-unseaworthy" "Das Schiff ist nicht seetüchtig; die Ladung beeinträchtigt die Seetüchtigkeit."
    { timeCharter with seaworthy := .no, loadingImpairs := .yes },
  charterCase "time-charter-unsafe-port" "Der Zeitcharterer weist ohne gebotene Sorgfalt einen unsicheren Hafen an."
    { charterer with dueCare := .no },
  charterCase "time-charter-delivery" "Das Schiff wird zur vereinbarten Zeit am vereinbarten Ort in geeignetem Zustand bereitgestellt."
    { timeCharter with phase := .delivery, timeAsAgreed := .yes, placeAsAgreed := .yes, suitable := .yes },
  charterCase "time-charter-late-delivery" "Das zu einem Termin zugesagte Schiff wird nicht bereitgestellt; der Zeitcharterer tritt zurück."
    { timeCharter with
      phase := .delivery, timeAsAgreed := .no, placeAsAgreed := .yes, suitable := .yes, fixedDateAgreed := .yes,
      unfulfilled := .yes },
  charterCase "time-charter-no-fixed-date" "Ein Bereitstellungstermin war nicht vereinbart; der Zeitcharterer will ohne Fristsetzung zurücktreten."
    { timeCharter with phase := .delivery, timeAsAgreed := .no, fixedDateAgreed := .no, unfulfilled := .yes },
  charterCase "time-charter-off-hire" "Drei Tage Ausfall wegen eines Maschinenschadens; der Zeitcharterer zahlt für zwölf Tage." offHired,
  charterCase "time-charter-off-hire-charterer-risk" "Die Ausfallzeit liegt im Risikobereich des Zeitcharterers; verlangt werden trotzdem nur zwölf Tage."
    { offHired with offHireRisk := .no },
  charterCase "time-charter-reduced-use" "Das Schiff ist nur zu 75 Prozent verwendbar." reducedUse,
  charterCase "time-charter-freight-advance" "Die Zeitfracht ist halbmonatlich im Voraus zu zahlen." timeCharter,
  charterCase "time-charter-retention" "Die fällige Zeitfracht ist unbezahlt; der Zeitvercharterer verweigert Leistungen." unpaid,
  charterCase "time-charter-retention-paid" "Die Zeitfracht ist gezahlt." timeCharter,
  charterCase "time-charter-lien-goods" "Der Zeitvercharterer beansprucht ein Pfandrecht an der Ladung des Zeitcharterers an Bord." timeCharter,
  charterCase "time-charter-lien-third-party-goods" "Die Sache an Bord gehört einem Dritten; der Zeitvercharterer vertraute auf das Eigentum des Zeitcharterers."
    { timeCharter with ownedByCharterer := .no, lessorGoodFaith := .yes },
  charterCase "time-charter-lien-freight" "Der Schuldner einer Unterfracht kennt das Pfandrecht; der Zeitcharterer hat es nicht angezeigt." subFreight,
  charterCase "time-charter-lien-notified" "Der Zeitcharterer hat dem Schuldner das Pfandrecht angezeigt."
    { subFreight with notified := .yes },
  charterCase "time-charter-lien-future-damages" "Gesichert werden soll eine künftige Entschädigungsforderung."
    { timeCharter with lienClaim := .damages, damagesFuture := .yes },
  charterCase "time-charter-lien-undue-freight" "Gesichert werden soll noch nicht fällige Zeitfracht."
    { subFreight with claimDueOn := some (date("2026-12-20")) },
  charterCase "time-charter-breach" "Der Zeitcharterer verletzt eine Pflicht; eine Sonderregel besteht nicht."
    { timeCharter with dutyBreached := .yes },
  charterCase "time-charter-breach-special" "Für die Pflichtverletzung gilt eine Sonderregel des Unterabschnitts."
    { timeCharter with dutyBreached := .yes, specialProvision := .yes },
  charterCase "time-charter-return" "Der Zeitcharterer gibt das Schiff am vereinbarten Ort zurück." returned,
  charterCase "time-charter-return-wrong-place" "Das Schiff wird nicht am vereinbarten Ort zurückgegeben."
    { returned with returnPlace := "Antwerpen" },
  charterCase "time-charter-extraordinary-termination" "Außerordentliche Kündigung; das Schiff wird dort zurückgegeben, wo es liegt, und der Zeitcharterer haftet auf Schadensersatz." terminated,
  charterCase "time-charter-termination-not-attributable" "Außerordentliche Kündigung ohne Vertretenmüssen der handelnden Partei."
    { terminated with attributable := .no },
  charterCase "time-charter-non-merchant" "Zeitcharterer ohne Handelsgewerbe; § 351 wird ergänzend geprüft."
    { timeCharter with commercialTrader := .no, norm := 351 },
  charterCase "time-charter-written-record" "Der Zeitcharterer verlangt die schriftliche Beurkundung." charterer,
  charterCase "time-charter-third-party-demand" "Ein Dritter verlangt die schriftliche Beurkundung."
    { timeCharter with actor := .other },
  charterCase "time-charter-no-sea-trade" "Das Schiff wird nicht zum Erwerb durch Seefahrt betrieben."
    { timeCharter with forSeaTrade := .no }
]

end Examples

def package : Package :=
  ⟨"ship-chartering", "Schiffsüberlassungsverträge nach §§ 553–569 HGB", Examples.cases⟩

end GermanLegalLean.HGB.ShipChartering
