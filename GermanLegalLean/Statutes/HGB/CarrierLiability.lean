import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.CarrierLiability

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 423
abbrev periodSource := "hgb.423.1.1.carrier-delivers-within-delivery-period"
-- § 424
abbrev lossPresumptionSource := "hgb.424.1.1.goods-may-be-treated-as-lost-after-extended-period"
abbrev noticeRightSource := "hgb.424.2.1.claimant-may-demand-notice-of-recovery"
abbrev redeliverySource := "hgb.424.3.1.claimant-may-demand-delivery-against-refund-within-a-month"
abbrev freeDisposalSource := "hgb.424.4.1.carrier-may-dispose-freely-of-recovered-goods"
-- § 425
abbrev liabilitySource := "hgb.425.1.1.carrier-liable-for-loss-damage-and-delay"
abbrev apportionSource := "hgb.425.2.1.contribution-reduces-compensation"
-- § 426
abbrev unavoidableSource := "hgb.426.1.1.no-liability-for-unavoidable-circumstances"
-- § 427
abbrev hazardSource := "hgb.427.1.1.no-liability-for-special-hazards"
abbrev presumeSource := "hgb.427.2.1.damage-presumed-from-possible-hazard"
abbrev presumeBarredSource := "hgb.427.2.2.no-presumption-for-open-vehicle-and-extraordinary-loss"
abbrev instructionSource := "hgb.427.3.1.open-vehicle-defence-lost-if-instruction-ignored"
abbrev climateSource := "hgb.427.4.1.natural-quality-defence-needs-protective-measures"
abbrev animalSource := "hgb.427.5.1.live-animal-defence-needs-measures"
-- § 428
abbrev staffSource := "hgb.428.1.1.carrier-answers-for-staff"
abbrev helperSource := "hgb.428.1.2.carrier-answers-for-other-persons-used"
-- § 429
abbrev lossValueSource := "hgb.429.1.1.loss-compensated-at-value-at-takeover"
abbrev damageValueSource := "hgb.429.2.1.damage-compensated-by-difference-in-value"
abbrev costPresumptionSource := "hgb.429.2.2.repair-costs-presumed-equal-to-difference"
abbrev marketValueSource := "hgb.429.3.1.value-is-market-price-or-common-value"
abbrev invoiceSource := "hgb.429.3.2.invoice-price-presumed-market-price"
-- § 430
abbrev determinationSource := "hgb.430.1.1.carrier-bears-cost-of-determining-damage"
-- § 431
abbrev capSource := "hgb.431.1.1.cap-of-8-33-units-per-kilogram"
abbrev capWholeSource := "hgb.431.2.nr1.whole-consignment-is-basis-if-wholly-devalued"
abbrev capPartSource := "hgb.431.2.nr2.devalued-part-is-basis-if-partly-devalued"
abbrev delayCapSource := "hgb.431.3.1.delay-liability-capped-at-three-times-freight"
abbrev unitSource := "hgb.431.4.1.unit-is-special-drawing-right-at-takeover-day"
-- § 432
abbrev costsSource := "hgb.432.1.1.carrier-refunds-freight-duties-and-costs"
abbrev furtherSource := "hgb.432.2.1.no-further-damage"
-- § 433
abbrev pecuniarySource := "hgb.433.1.1.pecuniary-loss-capped-at-three-times-loss-amount"
-- § 434
abbrev partyClaimSource := "hgb.434.1.1.exemptions-apply-to-claims-outside-contract"
abbrev thirdSource := "hgb.434.2.1.carrier-may-invoke-defences-against-third-parties"
abbrev barredAgreementSource := "hgb.434.2.2.nr1.defence-barred-if-based-on-agreement-to-senders-detriment"
abbrev barredConsentSource := "hgb.434.2.2.nr2.defence-barred-if-third-did-not-consent-and-carrier-knew"
abbrev barredLostSource := "hgb.434.2.2.nr3.defence-barred-if-goods-were-lost-by-third"
abbrev lowCapSource := "hgb.434.2.3.1.agreed-cap-of-at-least-two-units-stays-valid"
-- § 435
abbrev liftedSource := "hgb.435.1.1.exemptions-lost-on-intent-or-reckless-conduct"
-- § 436
abbrev staffInvokeSource := "hgb.436.1.1.staff-may-invoke-exemptions"
abbrev staffBarredSource := "hgb.436.2.1.staff-loses-exemptions-on-qualified-fault"
-- § 437
abbrev executingSource := "hgb.437.1.1.executing-carrier-liable-as-carrier"
abbrev extensionSource := "hgb.437.1.2.extended-liability-binds-executing-carrier-only-with-consent"
abbrev defencesSource := "hgb.437.2.1.executing-carrier-has-carriers-defences"
abbrev jointSource := "hgb.437.3.1.carrier-and-executing-carrier-are-joint-debtors"
abbrev executingStaffSource := "hgb.437.4.1.staff-of-executing-carrier-covered-by-436"
-- § 438
abbrev visibleSource := "hgb.438.1.1.unnoticed-visible-damage-presumes-faultless-delivery"
abbrev clearSource := "hgb.438.1.2.notice-must-describe-loss-or-damage-clearly"
abbrev hiddenSource := "hgb.438.2.1.hidden-damage-needs-notice-within-seven-days"
abbrev delayNoticeSource := "hgb.438.3.1.delay-claims-lapse-without-notice-within-21-days"
abbrev textFormSource := "hgb.438.4.1.late-notice-must-be-in-text-form"
abbrev dispatchSource := "hgb.438.4.2.timely-dispatch-preserves-the-deadline"
abbrev delivererSource := "hgb.438.5.1.notice-to-deliverer-suffices"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsamer Rahmen: Fall bezeichnet, gepinnter HGB-Stand gilt. -/
def sc (subject : String) (pinned : Evidence) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" pinned [source]]

/-- Kalendertag als Jahr, Monat, Tag; die Monatsfrist endet am gleichen Tag des Folgemonats (§ 188 Absatz 2 BGB). -/
structure Day where
  y : Nat
  m : Nat
  d : Nat
  deriving BEq, DecidableEq, Repr

def Day.key (a : Day) : Nat := a.y * 10000 + a.m * 100 + a.d

def Day.monthLater (a : Day) : Day := if a.m == 12 then ⟨a.y + 1, 1, a.d⟩ else ⟨a.y, a.m + 1, a.d⟩

def Day.noLaterThan (a b : Day) : Bool := a.key ≤ b.key

inductive Actor where
  | carrier | staff | other | stranger
  deriving BEq, DecidableEq, Repr

inductive Kind where
  | loss | damage | delay | pecuniary
  deriving BEq, DecidableEq, Repr

inductive Claimant where
  | sender | receiver | third
  deriving BEq, DecidableEq, Repr

/-! ### §§ 423, 424: Lieferfrist und Verlustvermutung -/

/-- Ein Beförderungsfall. Fristen sind Tage ab Übernahme, Beträge Cent. -/
structure Delivery where
  subject : String
  atTime : Moment
  contract : Evidence := .unknown
  /-- Vereinbarte Lieferfrist in Tagen. -/
  agreedDays : Option Nat := none
  /-- Frist, die einem sorgfältigen Frachtführer vernünftigerweise zuzubilligen ist. -/
  reasonableDays : Nat := 0
  crossBorder : Bool := false
  daysSinceTakeover : Nat := 0
  /-- Tag der Ablieferung (Tage seit Übernahme), falls abgeliefert. -/
  deliveredDay : Option Nat := none
  compensationReceived : Evidence := .unknown
  noticeDemanded : Evidence := .unknown
  found : Evidence := .unknown
  notified : Evidence := .unknown
  noticeDay : Day := ⟨0, 0, 0⟩
  deliveryDemanded : Evidence := .unknown
  demandDay : Day := ⟨0, 0, 0⟩
  compensation : Nat := 0
  includedCosts : Nat := 0
  refund : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Delivery.period (a : Delivery) : Nat := a.agreedDays.getD a.reasonableDays

/-- Lieferfrist plus ein weiterer Zeitraum von gleicher Länge, mindestens 20 Tage, grenzüberschreitend 30 Tage. -/
def Delivery.lossDeadline (a : Delivery) : Nat :=
  a.period + max a.period (if a.crossBorder then 30 else 20)

def Delivery.inTime (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies periodSource,
  .fact "Ein Frachtvertrag besteht" a.contract [periodSource],
  .check "Eine Lieferfrist gilt" (a.period > 0),
  .check "Das Gut ist innerhalb der Lieferfrist abgeliefert" (a.deliveredDay.any (· ≤ a.period))]

def Delivery.exceeded (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies periodSource,
  .fact "Ein Frachtvertrag besteht" a.contract [periodSource],
  .check "Eine Lieferfrist gilt" (a.period > 0),
  .check "Das Gut ist nicht innerhalb der Lieferfrist abgeliefert" (!(a.deliveredDay.any (· ≤ a.period)) && a.daysSinceTakeover > a.period)]

def Delivery.lost (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lossPresumptionSource,
  .fact "Ein Frachtvertrag besteht" a.contract [lossPresumptionSource],
  .check "Eine Lieferfrist gilt" (a.period > 0),
  .check "Das Gut ist weder in der Lieferfrist noch im weiteren Zeitraum abgeliefert"
    (a.daysSinceTakeover > a.lossDeadline && a.deliveredDay.all (· > a.lossDeadline))]

def Delivery.noticeRight (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeRightSource,
  .fact "Der Anspruchsberechtigte hat Entschädigung für den Verlust erhalten" a.compensationReceived [noticeRightSource],
  .fact "Er hat bei Empfang die unverzügliche Benachrichtigung verlangt" a.noticeDemanded [noticeRightSource]]

def Delivery.demandedInTime (a : Delivery) : Bool :=
  a.deliveryDemanded == Evidence.yes && a.demandDay.noLaterThan a.noticeDay.monthLater

def Delivery.redelivery (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies redeliverySource,
  .fact "Der Anspruchsberechtigte hat Entschädigung erhalten und Benachrichtigung verlangt" a.noticeDemanded [redeliverySource],
  .fact "Das Gut ist wiederaufgefunden" a.found [redeliverySource],
  .fact "Der Anspruchsberechtigte ist benachrichtigt worden" a.notified [redeliverySource],
  .check "Die Ablieferung wird innerhalb eines Monats nach der Benachrichtigung verlangt" a.demandedInTime,
  .check "Zug um Zug zu erstatten ist die Entschädigung abzüglich der darin enthaltenen Kosten"
    (a.refund == a.compensation - a.includedCosts)]

def Delivery.freeDisposal (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies freeDisposalSource,
  .fact "Entschädigung ist gezahlt" a.compensationReceived [freeDisposalSource],
  .fact "Das Gut ist wiederaufgefunden" a.found [freeDisposalSource],
  .any [.check "Eine Benachrichtigung wurde nicht verlangt" (a.noticeDemanded != Evidence.yes),
    .all [.fact "Der Anspruchsberechtigte ist benachrichtigt worden" a.notified [freeDisposalSource],
      .check "Der Anspruch auf Ablieferung wird nicht rechtzeitig geltend gemacht" (!a.demandedInTime)]]]

def Delivery.findings (a : Delivery) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "in-time" [periodSource] "Der Frachtführer hat die Lieferfrist eingehalten" a.inTime,
   b "exceeded" [periodSource] "Der Frachtführer hat die Lieferfrist überschritten" a.exceeded,
   b "lost" [lossPresumptionSource] "Der Anspruchsberechtigte kann das Gut als verloren betrachten" a.lost,
   b "notice-right" [noticeRightSource] "Der Anspruchsberechtigte kann die Benachrichtigung bei Wiederauffinden verlangen" a.noticeRight,
   b "redelivery" [redeliverySource] "Das Gut ist Zug um Zug gegen Erstattung abzüglich der Kosten abzuliefern" a.redelivery,
   b "free-disposal" [freeDisposalSource] "Der Frachtführer kann über das Gut frei verfügen" a.freeDisposal]

/-! ### §§ 425 bis 433, 435: Haftung und Entschädigung -/

/-- Ein Haftungsfall. Beträge sind Cent, Gewichte ganze Kilogramm, `szrCents` die Cent je Sonderziehungsrecht am Tag der Übernahme. -/
structure Claim where
  subject : String
  atTime : Moment
  kind : Kind := .loss
  contract : Evidence := .unknown
  inCustody : Evidence := .unknown
  lossOrDamage : Evidence := .unknown
  deadlineExceeded : Evidence := .unknown
  contributed : Evidence := .unknown
  contributionPct : Nat := 0
  unavoidable : Evidence := .unknown
  /-- Nummern der Gefahren aus § 427 Absatz 1, auf die der Schaden zurückgeführt wird. -/
  hazards : List Nat := []
  /-- Nummern der Gefahren, aus denen der Schaden nach den Umständen entstehen konnte (§ 427 Absatz 2). -/
  couldArise : List Nat := []
  extraordinaryLoss : Evidence := .unknown
  instructionIgnored : Evidence := .unknown
  protectionDuty : Evidence := .unknown
  measuresTaken : Evidence := .unknown
  actor : Actor := .stranger
  inDuties : Evidence := .unknown
  usedForCarriage : Evidence := .unknown
  marketPrice : Option Nat := none
  commonValue : Nat := 0
  soldBefore : Evidence := .unknown
  invoicePrice : Nat := 0
  invoiceTransport : Nat := 0
  valueUsed : Nat := 0
  /-- Anteil des verlorenen Gutes am Wert in Prozent. -/
  lostPercent : Nat := 100
  damagedValue : Nat := 0
  repairCosts : Nat := 0
  claimed : Nat := 0
  determinationCents : Nat := 0
  pieces : Nat := 1
  wholeKg : Nat := 0
  devaluedKg : Nat := 0
  wholeDevalued : Bool := true
  szrCents : Nat := 0
  rateAtTakeover : Evidence := .unknown
  delayDamage : Nat := 0
  freight : Nat := 0
  duties : Nat := 0
  sundry : Nat := 0
  costsClaimed : Nat := 0
  furtherClaimed : Evidence := .unknown
  breachOfDuty : Evidence := .unknown
  propertyOrPersonal : Evidence := .unknown
  pecuniaryLoss : Nat := 0
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aware : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Claim.base (a : Claim) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Ein Frachtvertrag besteht" a.contract [source]]

/-- § 425 Absatz 1. -/
def Claim.liable (a : Claim) : Guard := .all [
  a.base liabilitySource,
  .any [.all [.fact "Das Gut war zwischen Übernahme und Ablieferung in der Obhut des Frachtführers" a.inCustody [liabilitySource],
      .fact "Das Gut ist verloren gegangen oder beschädigt worden" a.lossOrDamage [liabilitySource]],
    .fact "Die Lieferfrist ist überschritten" a.deadlineExceeded [liabilitySource]]]

def Claim.apportioned (a : Claim) : Guard := .all [
  a.base apportionSource, a.liable,
  .fact "Ein Verhalten des Absenders oder Empfängers oder ein besonderer Mangel des Gutes hat mitgewirkt" a.contributed [apportionSource]]

def Claim.exempt426 (a : Claim) : Guard := .all [
  a.base unavoidableSource, a.liable,
  .fact "Der Schaden beruht auf Umständen, die auch bei größter Sorgfalt nicht vermeidbar waren" a.unavoidable [unavoidableSource]]

/-- Gefahren nach § 427 Absatz 1, auf die sich der Frachtführer nach den Absätzen 3 bis 5 berufen darf. -/
def Claim.usable (a : Claim) (n : Nat) : Bool :=
  (1 ≤ n && n ≤ 6) &&
    (if n == 1 then a.instructionIgnored != Evidence.yes
     else if n == 4 then a.protectionDuty != Evidence.yes || a.measuresTaken == Evidence.yes
     else if n == 6 then a.measuresTaken == Evidence.yes
     else true)

/-- Vermutung nach Absatz 2: nicht für Nummer 1 bei außergewöhnlich großem Verlust. -/
def Claim.presumes (a : Claim) (n : Nat) : Bool :=
  1 ≤ n && n ≤ 6 && (n != 1 || a.extraordinaryLoss != Evidence.yes)

def Claim.hazardExempt (a : Claim) : Guard := .all [
  a.base hazardSource, a.liable,
  .check "Der Schaden ist auf eine zulässig geltend gemachte Gefahr des Absatzes 1 zurückzuführen oder wird vermutet darauf zurückzuführen"
    (a.hazards.any a.usable || a.couldArise.any (fun n => a.usable n && a.presumes n))]

def Claim.presumption (a : Claim) : Guard := .all [
  a.base presumeSource, a.liable,
  .check "Der Schaden konnte nach den Umständen aus einer Gefahr des Absatzes 1 entstehen" (a.couldArise.any a.presumes)]

def Claim.presumptionBarred (a : Claim) : Guard := .all [
  a.base presumeBarredSource, a.liable,
  .check "Der Schaden konnte aus offenem Fahrzeug oder Deckverladung entstehen" (a.couldArise.contains 1),
  .fact "Der Verlust ist außergewöhnlich groß" a.extraordinaryLoss [presumeBarredSource]]

def Claim.openVehicleBarred (a : Claim) : Guard := .all [
  a.base instructionSource, a.liable,
  .check "Die Gefahr ist die Verwendung offener Fahrzeuge oder Verladung auf Deck" (a.hazards.contains 1),
  .fact "Der Frachtführer hat besondere Weisungen des Absenders nicht beachtet" a.instructionIgnored [instructionSource]]

def Claim.climateBarred (a : Claim) : Guard := .all [
  a.base climateSource, a.liable,
  .check "Die Gefahr ist die natürliche Beschaffenheit des Gutes" (a.hazards.contains 4),
  .fact "Der Frachtführer ist zu besonderem Schutz gegen Hitze, Kälte oder ähnliche Einflüsse verpflichtet" a.protectionDuty [climateSource],
  .check "Der Frachtführer hat nicht alle Maßnahmen getroffen und Weisungen beachtet" (a.measuresTaken != Evidence.yes)]

def Claim.animalBarred (a : Claim) : Guard := .all [
  a.base animalSource, a.liable,
  .check "Die Gefahr ist die Beförderung lebender Tiere" (a.hazards.contains 6),
  .check "Der Frachtführer hat nicht alle Maßnahmen getroffen und Weisungen beachtet" (a.measuresTaken != Evidence.yes)]

def Claim.staffAct (a : Claim) : Guard := .all [
  a.base staffSource,
  .check "Der Handelnde gehört zu den Leuten des Frachtführers" (a.actor == Actor.staff),
  .fact "Die Leute handeln in Ausübung ihrer Verrichtungen" a.inDuties [staffSource]]

def Claim.helperAct (a : Claim) : Guard := .all [
  a.base helperSource,
  .check "Der Handelnde ist eine sonstige bei der Beförderung eingesetzte Person" (a.actor == Actor.other),
  .fact "Der Frachtführer hat sich der Person bei Ausführung der Beförderung bedient" a.usedForCarriage [helperSource]]

def Claim.exempt (a : Claim) : Guard := .any [a.exempt426, a.hazardExempt]

/-- § 429 Absatz 3: Marktpreis, sonst gemeiner Wert; bei Verkauf unmittelbar vor der Übernahme der Kaufpreis abzüglich Beförderungskosten. -/
def Claim.goodsValue (a : Claim) : Nat :=
  a.marketPrice.getD (if a.soldBefore == Evidence.yes then a.invoicePrice - a.invoiceTransport else a.commonValue)

/-- Schaden vor Mitverursachung: Wert des verlorenen Teils, Wertunterschied, Verspätungsschaden oder Vermögensschaden. -/
def Claim.damage0 (a : Claim) : Nat :=
  match a.kind with
  | .loss => a.goodsValue * a.lostPercent / 100
  | .damage => a.goodsValue - a.damagedValue
  | .delay => a.delayDamage
  | .pecuniary => a.pecuniaryLoss

def Claim.shareOfDamage (a : Claim) : Nat :=
  if a.contributed == Evidence.yes then a.damage0 * (100 - min a.contributionPct 100) / 100 else a.damage0

def Claim.lossValue (a : Claim) : Guard := .all [
  a.base lossValueSource, a.liable,
  .check "Es geht um den Verlust des Gutes" (a.kind == Kind.loss),
  .check "Die Forderung entspricht dem Wert des verlorenen Teils am Ort und zur Zeit der Übernahme" (a.claimed == a.damage0)]

def Claim.damageValue (a : Claim) : Guard := .all [
  a.base damageValueSource, a.liable,
  .check "Es geht um die Beschädigung des Gutes" (a.kind == Kind.damage),
  .check "Die Forderung entspricht dem Unterschied zwischen den Werten bei Übernahme" (a.claimed == a.damage0)]

def Claim.costPresumption (a : Claim) : Guard := .all [
  a.base costPresumptionSource, a.liable,
  .check "Es geht um die Beschädigung des Gutes" (a.kind == Kind.damage),
  .check "Es werden Kosten der Schadensminderung und -behebung aufgewendet" (a.repairCosts > 0),
  .check "Die Kosten entsprechen dem Unterschiedsbetrag" (a.repairCosts == a.damage0)]

def Claim.marketValue (a : Claim) : Guard := .all [
  a.base marketValueSource, a.liable,
  .check "Der angesetzte Wert ist Marktpreis, sonst gemeiner Wert" (a.valueUsed == a.goodsValue && a.valueUsed > 0)]

def Claim.invoicePresumption (a : Claim) : Guard := .all [
  a.base invoiceSource, a.liable,
  .fact "Das Gut ist unmittelbar vor der Übernahme verkauft worden" a.soldBefore [invoiceSource],
  .check "Ein anderer Marktpreis ist nicht festgestellt" a.marketPrice.isNone,
  .check "Der Marktpreis entspricht dem Kaufpreis abzüglich der Beförderungskosten" (a.goodsValue == a.invoicePrice - a.invoiceTransport)]

def Claim.determination (a : Claim) : Guard := .all [
  a.base determinationSource, a.liable,
  .check "Es geht um Verlust oder Beschädigung" (a.kind == Kind.loss || a.kind == Kind.damage),
  .check "Es sind Kosten der Schadensfeststellung angefallen" (a.determinationCents > 0)]

/-- Kilogramm, die der Berechnung nach § 431 Absatz 2 zugrunde liegen. -/
def Claim.baseKg (a : Claim) : Nat := if a.pieces > 1 && !a.wholeDevalued then a.devaluedKg else a.wholeKg

/-- Höchstbetrag: 8,33 Rechnungseinheiten je Kilogramm, in Cent (§ 431 Absatz 4). -/
def Claim.capCents (a : Claim) : Nat := a.baseKg * 833 * a.szrCents / 100

def Claim.lifted (a : Claim) : Guard := .all [
  a.base liftedSource,
  .any [.check "Der Frachtführer selbst hat gehandelt" (a.actor == Actor.carrier), a.staffAct, a.helperAct],
  .any [.fact "Der Schaden beruht auf Vorsatz" a.intent [liftedSource],
    .all [.fact "Der Schaden beruht auf Leichtfertigkeit" a.reckless [liftedSource],
      .fact "Der Handelnde war sich bewusst, dass ein Schaden mit Wahrscheinlichkeit eintreten werde" a.aware [liftedSource]]]]

def Claim.capApplies (a : Claim) : Guard := .all [
  a.base capSource, a.liable,
  .check "Es geht um Verlust oder Beschädigung" (a.kind == Kind.loss || a.kind == Kind.damage),
  .check "Die Entschädigung nach den §§ 429 und 430 übersteigt den Höchstbetrag"
    (a.shareOfDamage + a.determinationCents > a.capCents),
  .check "Die Begrenzung ist nicht nach § 435 entfallen" (!a.lifted.established)]

def Claim.capWhole (a : Claim) : Guard := .all [
  a.base capWholeSource, a.liable,
  .check "Das Gut besteht aus mehreren Frachtstücken" (a.pieces > 1),
  .check "Die gesamte Sendung ist entwertet" a.wholeDevalued]

def Claim.capPart (a : Claim) : Guard := .all [
  a.base capPartSource, a.liable,
  .check "Das Gut besteht aus mehreren Frachtstücken" (a.pieces > 1),
  .check "Nur ein Teil der Sendung ist entwertet" (!a.wholeDevalued)]

def Claim.delayCapApplies (a : Claim) : Guard := .all [
  a.base delayCapSource, a.liable,
  .check "Es geht um Überschreitung der Lieferfrist" (a.kind == Kind.delay),
  .check "Der Verspätungsschaden übersteigt das Dreifache der Fracht" (a.shareOfDamage > 3 * a.freight),
  .check "Die Begrenzung ist nicht nach § 435 entfallen" (!a.lifted.established)]

def Claim.unit (a : Claim) : Guard := .all [
  a.base unitSource, a.liable,
  .fact "Der Kurs gilt am Tag der Übernahme oder am vereinbarten Tag" a.rateAtTakeover [unitSource],
  .check "Ein Kurs je Rechnungseinheit liegt vor" (a.szrCents > 0)]

def Claim.costTotal (a : Claim) : Nat := a.freight + a.duties + a.sundry

/-- § 432: bei Verlust (anteilig nach dem verlorenen Teil) voll, bei Beschädigung im Wertverhältnis. -/
def Claim.costShare (a : Claim) : Nat :=
  match a.kind with
  | .loss => a.costTotal * a.lostPercent / 100
  | .damage => if a.goodsValue == 0 then 0 else a.costTotal * a.damage0 / a.goodsValue
  | _ => 0

def Claim.costs (a : Claim) : Guard := .all [
  a.base costsSource, a.liable,
  .check "Es geht um Verlust oder Beschädigung" (a.kind == Kind.loss || a.kind == Kind.damage),
  .check "Die Forderung entspricht Fracht, Abgaben und sonstigen Kosten (bei Beschädigung im Wertverhältnis)" (a.costsClaimed == a.costShare)]

def Claim.furtherExcluded (a : Claim) : Guard := .all [
  a.base furtherSource, a.liable,
  .check "Es geht um Verlust oder Beschädigung" (a.kind == Kind.loss || a.kind == Kind.damage),
  .fact "Der Anspruchsteller verlangt weiteren Schaden" a.furtherClaimed [furtherSource]]

/-- Betrag, der bei Verlust des Gutes zu zahlen wäre (Wert, begrenzt nach § 431). -/
def Claim.lossAmount (a : Claim) : Nat := min a.goodsValue a.capCents

def Claim.pecuniary (a : Claim) : Guard := .all [
  a.base pecuniarySource,
  .check "Es geht um sonstigen Vermögensschaden" (a.kind == Kind.pecuniary),
  .fact "Der Frachtführer hat eine mit der Ausführung der Beförderung zusammenhängende vertragliche Pflicht verletzt" a.breachOfDuty [pecuniarySource],
  .deny (.fact "Es liegt ein Sach- oder Personenschaden vor" a.propertyOrPersonal [pecuniarySource])]

/-- Zu leistende Entschädigung in Cent (ohne Berücksichtigung der Mehrwertsteuer oder Zinsen). -/
def Claim.compensation (a : Claim) : Nat :=
  match a.kind with
  | .pecuniary =>
    if !a.pecuniary.established then 0
    else if a.lifted.established then a.shareOfDamage else min a.shareOfDamage (3 * a.lossAmount)
  | .delay =>
    if !a.liable.established || a.exempt.established then 0
    else if a.lifted.established then a.shareOfDamage else min a.shareOfDamage (3 * a.freight)
  | _ =>
    if !a.liable.established || (a.exempt.established && !a.lifted.established) then 0
    else
      let c := a.shareOfDamage + a.determinationCents
      (if a.lifted.established then c else min c a.capCents) + a.costShare

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "liable" [liabilitySource] "Der Frachtführer haftet für Verlust, Beschädigung oder Überschreitung der Lieferfrist" a.liable,
   b "apportioned" [apportionSource] "Der Ersatz mindert sich um den Verursachungsbeitrag des Absenders, Empfängers oder des Gutes" a.apportioned,
   b "exempt-426" [unavoidableSource] "Der Frachtführer ist wegen unvermeidbarer Umstände von der Haftung befreit" a.exempt426,
   b "hazard" [hazardSource] "Der Frachtführer ist wegen einer besonderen Gefahr von der Haftung befreit" a.hazardExempt,
   b "presumption" [presumeSource] "Es wird vermutet, dass der Schaden aus der Gefahr entstanden ist" a.presumption,
   b "presumption-barred" [presumeBarredSource] "Die Vermutung gilt bei offenem Fahrzeug und außergewöhnlich großem Verlust nicht" a.presumptionBarred,
   b "open-vehicle-barred" [instructionSource] "Der Frachtführer kann sich wegen missachteter Weisung nicht auf Nummer 1 berufen" a.openVehicleBarred,
   b "climate-barred" [climateSource] "Der Frachtführer kann sich ohne Schutzmaßnahmen nicht auf Nummer 4 berufen" a.climateBarred,
   b "animal-barred" [animalSource] "Der Frachtführer kann sich ohne Maßnahmen nicht auf Nummer 6 berufen" a.animalBarred,
   b "staff" [staffSource] "Der Frachtführer vertritt Handlungen seiner Leute wie eigene" a.staffAct,
   b "helper" [helperSource] "Der Frachtführer vertritt Handlungen eingesetzter Dritter wie eigene" a.helperAct,
   b "loss-value" [lossValueSource] "Bei Verlust ist der Wert am Ort und zur Zeit der Übernahme zu ersetzen" a.lossValue,
   b "damage-value" [damageValueSource] "Bei Beschädigung ist der Wertunterschied zu ersetzen" a.damageValue,
   b "cost-presumption" [costPresumptionSource] "Die Kosten der Schadensbehebung entsprechen vermutlich dem Wertunterschied" a.costPresumption,
   b "market-value" [marketValueSource] "Der Wert bestimmt sich nach Marktpreis, sonst gemeinem Wert" a.marketValue,
   b "invoice" [invoiceSource] "Der Kaufpreis abzüglich Beförderungskosten gilt vermutlich als Marktpreis" a.invoicePresumption,
   b "determination" [determinationSource] "Der Frachtführer trägt die Kosten der Schadensfeststellung" a.determination,
   b "cap" [capSource] "Die Entschädigung ist auf 8,33 Rechnungseinheiten je Kilogramm begrenzt" a.capApplies,
   b "cap-whole" [capWholeSource] "Berechnungsgrundlage ist die gesamte Sendung" a.capWhole,
   b "cap-part" [capPartSource] "Berechnungsgrundlage ist der entwertete Teil der Sendung" a.capPart,
   b "delay-cap" [delayCapSource] "Die Haftung für Verspätung ist auf das Dreifache der Fracht begrenzt" a.delayCapApplies,
   b "unit" [unitSource] "Die Rechnungseinheit wird zum Kurs am Tag der Übernahme in Euro umgerechnet" a.unit,
   b "costs" [costsSource] "Der Frachtführer erstattet Fracht, Abgaben und sonstige Kosten" a.costs,
   b "further" [furtherSource] "Weiteren Schaden braucht der Frachtführer nicht zu ersetzen" a.furtherExcluded,
   b "pecuniary" [pecuniarySource] "Die Haftung für sonstige Vermögensschäden ist auf das Dreifache des Betrags bei Verlust begrenzt" a.pecuniary,
   b "lifted" [liftedSource] "Die Haftungsbefreiungen und -begrenzungen entfallen" a.lifted]

/-! ### §§ 434, 436, 437: außervertragliche Ansprüche, Leute, ausführender Frachtführer -/

structure Outside where
  subject : String
  atTime : Moment
  claimant : Claimant := .third
  contract : Evidence := .unknown
  nonContract : Evidence := .unknown
  lossDamage : Evidence := .unknown
  delayClaim : Evidence := .unknown
  deviation : Evidence := .unknown
  thirdConsented : Evidence := .unknown
  carrierKnew : Evidence := .unknown
  lostBefore : Evidence := .unknown
  agreedCap : Evidence := .unknown
  /-- Vereinbarter Höchstbetrag je Kilogramm in Hundertsteln einer Rechnungseinheit (8,33 = 833). -/
  capHundredths : Nat := 833
  staff : Evidence := .unknown
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aware : Evidence := .unknown
  executing : Evidence := .unknown
  extendsLiability : Evidence := .unknown
  textConsent : Evidence := .unknown
  carrierLiable : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Outside.qualified (a : Outside) : Bool :=
  a.intent == Evidence.yes || (a.reckless == Evidence.yes && a.aware == Evidence.yes)

def Outside.lowCapValid (a : Outside) : Bool :=
  a.agreedCap == Evidence.yes && 2 * 100 ≤ a.capHundredths && a.capHundredths < 833

def Outside.nr1 (a : Outside) : Bool := a.deviation == Evidence.yes && !a.lowCapValid
def Outside.nr2 (a : Outside) : Bool := a.thirdConsented != Evidence.yes && a.carrierKnew == Evidence.yes
def Outside.nr3 (a : Outside) : Bool := a.lostBefore == Evidence.yes

def Outside.partyClaim (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partyClaimSource,
  .fact "Ein Frachtvertrag besteht" a.contract [partyClaimSource],
  .fact "Der Anspruch ist außervertraglich" a.nonContract [partyClaimSource],
  .check "Anspruchsteller ist der Absender oder der Empfänger" (a.claimant != Claimant.third),
  .any [.fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [partyClaimSource],
    .fact "Der Anspruch betrifft Überschreitung der Lieferfrist" a.delayClaim [partyClaimSource]]]

def Outside.thirdDefence (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies thirdSource,
  .fact "Ein Frachtvertrag besteht" a.contract [thirdSource],
  .fact "Der Anspruch ist außervertraglich" a.nonContract [thirdSource],
  .check "Anspruchsteller ist ein Dritter" (a.claimant == Claimant.third),
  .fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [thirdSource],
  .check "Kein Ausschluss nach Satz 2 Nummer 1 bis 3" (!(a.nr1 || a.nr2 || a.nr3))]

def Outside.thirdClaim (a : Outside) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Anspruch ist außervertraglich" a.nonContract [source],
  .check "Anspruchsteller ist ein Dritter" (a.claimant == Claimant.third),
  .fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [source]]

def Outside.barredAgreement (a : Outside) : Guard := .all [
  a.thirdClaim barredAgreementSource,
  .fact "Die Einwendung stützt sich auf eine Vereinbarung, die von § 449 Absatz 1 Satz 1 zu Lasten des Absenders abweicht" a.deviation [barredAgreementSource],
  .check "Die Ausnahme für eine Begrenzung auf mindestens 2 Rechnungseinheiten greift nicht" (!a.lowCapValid)]

def Outside.barredConsent (a : Outside) : Guard := .all [
  a.thirdClaim barredConsentSource,
  .check "Der Dritte hat der Beförderung nicht zugestimmt" (a.thirdConsented != Evidence.yes),
  .fact "Der Frachtführer kannte die fehlende Befugnis oder kannte sie infolge grober Fahrlässigkeit nicht" a.carrierKnew [barredConsentSource]]

def Outside.barredLost (a : Outside) : Guard := .all [
  a.thirdClaim barredLostSource,
  .fact "Das Gut ist vor der Übernahme dem Dritten abhanden gekommen" a.lostBefore [barredLostSource]]

def Outside.lowCap (a : Outside) : Guard := .all [
  a.thirdClaim lowCapSource,
  .fact "Die Einwendung stützt sich auf eine nach § 449 zulässige Vereinbarung zu Lasten des Absenders" a.deviation [lowCapSource],
  .fact "Die Vereinbarung begrenzt die Entschädigung auf einen niedrigeren als den gesetzlichen Betrag" a.agreedCap [lowCapSource],
  .check "Der Betrag unterschreitet 2 Rechnungseinheiten nicht" (a.capHundredths ≥ 200 && a.capHundredths < 833)]

def Outside.staffClaim (a : Outside) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Anspruch ist außervertraglich und richtet sich gegen eine Person aus den Leuten" a.staff [source],
  .any [.fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [source],
    .fact "Der Anspruch betrifft Überschreitung der Lieferfrist" a.delayClaim [source]]]

def Outside.staffInvoke (a : Outside) : Guard := .all [
  a.staffClaim staffInvokeSource,
  .check "Die Person hat weder vorsätzlich noch leichtfertig in Kenntnis der Schadenswahrscheinlichkeit gehandelt" (!a.qualified)]

def Outside.staffBarred (a : Outside) : Guard := .all [
  a.staffClaim staffBarredSource,
  .any [.fact "Die Person hat vorsätzlich gehandelt" a.intent [staffBarredSource],
    .all [.fact "Die Person hat leichtfertig gehandelt" a.reckless [staffBarredSource],
      .fact "Die Person wusste, dass ein Schaden mit Wahrscheinlichkeit eintritt" a.aware [staffBarredSource]]]]

def Outside.executingBase (a : Outside) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Ein Dritter führt die Beförderung ganz oder teilweise aus" a.executing [source]]

def Outside.executingLiable (a : Outside) : Guard := .all [
  a.executingBase executingSource,
  .any [.fact "Der Schaden betrifft Verlust oder Beschädigung während der von ihm ausgeführten Beförderung" a.lossDamage [executingSource],
    .fact "Die Lieferfrist wurde während der von ihm ausgeführten Beförderung überschritten" a.delayClaim [executingSource]]]

def Outside.extensionBinds (a : Outside) : Guard := .all [
  a.executingBase extensionSource,
  .fact "Die Vereinbarung mit Absender oder Empfänger erweitert die Haftung des Frachtführers" a.extendsLiability [extensionSource],
  .fact "Der ausführende Frachtführer hat in Textform zugestimmt" a.textConsent [extensionSource]]

def Outside.defences (a : Outside) : Guard := .all [
  a.executingBase defencesSource,
  .fact "Die Einwendung steht dem Frachtführer aus dem Frachtvertrag zu" a.contract [defencesSource]]

def Outside.joint (a : Outside) : Guard := .all [
  a.executingBase jointSource,
  .fact "Der Frachtführer haftet" a.carrierLiable [jointSource],
  .any [.fact "Der Schaden betrifft Verlust oder Beschädigung" a.lossDamage [jointSource],
    .fact "Der Schaden betrifft Überschreitung der Lieferfrist" a.delayClaim [jointSource]]]

def Outside.executingStaff (a : Outside) : Guard := .all [
  a.executingBase executingStaffSource,
  .fact "Der Anspruch richtet sich gegen Leute des ausführenden Frachtführers" a.staff [executingStaffSource],
  .check "Die Person hat weder vorsätzlich noch leichtfertig in Kenntnis der Schadenswahrscheinlichkeit gehandelt" (!a.qualified)]

def Outside.findings (a : Outside) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "party-claim" [partyClaimSource] "Die Haftungsbefreiungen gelten auch gegenüber außervertraglichen Ansprüchen von Absender und Empfänger" a.partyClaim,
   b "third" [thirdSource] "Der Frachtführer kann gegenüber dem Dritten die Einwendungen geltend machen" a.thirdDefence,
   b "barred-agreement" [barredAgreementSource] "Die Einwendung ist ausgeschlossen, weil sie auf einer Vereinbarung zu Lasten des Absenders beruht" a.barredAgreement,
   b "barred-consent" [barredConsentSource] "Die Einwendung ist ausgeschlossen, weil der Dritte nicht zugestimmt hat" a.barredConsent,
   b "barred-lost" [barredLostSource] "Die Einwendung ist ausgeschlossen, weil das Gut dem Dritten abhanden gekommen war" a.barredLost,
   b "low-cap" [lowCapSource] "Die vereinbarte Begrenzung von mindestens 2 Rechnungseinheiten bleibt wirksam" a.lowCap,
   b "staff-invoke" [staffInvokeSource] "Die Leute können sich auf die Haftungsbefreiungen berufen" a.staffInvoke,
   b "staff-barred" [staffBarredSource] "Die Leute verlieren die Haftungsbefreiungen wegen qualifizierten Verschuldens" a.staffBarred,
   b "executing" [executingSource] "Der ausführende Frachtführer haftet, als wäre er der Frachtführer" a.executingLiable,
   b "extension" [extensionSource] "Die erweiterte Haftung wirkt gegen den ausführenden Frachtführer" a.extensionBinds,
   b "defences" [defencesSource] "Der ausführende Frachtführer kann die Einwendungen des Frachtführers geltend machen" a.defences,
   b "joint" [jointSource] "Frachtführer und ausführender Frachtführer haften als Gesamtschuldner" a.joint,
   b "executing-staff" [executingStaffSource] "Die Leute des ausführenden Frachtführers können sich auf § 436 berufen" a.executingStaff]

/-! ### § 438: Schadensanzeige -/

inductive Notifier where
  | sender | receiver | other
  deriving BEq, DecidableEq, Repr

/-- Anzeigetage zählen ab Ablieferung; 0 ist die Anzeige bei Ablieferung. -/
structure Notice where
  subject : String
  atTime : Moment
  present : Evidence := .unknown
  visible : Evidence := .unknown
  delayClaim : Evidence := .unknown
  notifier : Notifier := .receiver
  toCarrier : Evidence := .unknown
  toDeliverer : Evidence := .unknown
  sentDay : Option Nat := none
  receivedDay : Option Nat := none
  clear : Evidence := .unknown
  textForm : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Anzeige binnen `limit` Tagen, hinreichend deutlich, nach Ablieferung in Textform und an den Frachtführer
(bei Ablieferung genügt auch der Ablieferende). -/
def Notice.timely (a : Notice) (limit : Nat) : Bool :=
  match a.sentDay with
  | none => false
  | some d =>
    d ≤ limit && a.clear == Evidence.yes &&
      (d == 0 || a.textForm == Evidence.yes) &&
      (a.toCarrier == Evidence.yes || (d == 0 && a.toDeliverer == Evidence.yes))

def Notice.partyOk (a : Notice) : Bool := a.notifier != Notifier.other

def Notice.visibleUnnoticed (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies visibleSource,
  .fact "Verlust oder Beschädigung liegt vor" a.present [visibleSource],
  .fact "Verlust oder Beschädigung ist äußerlich erkennbar" a.visible [visibleSource],
  .check "Anzeigen können Empfänger oder Absender" a.partyOk,
  .check "Verlust oder Beschädigung ist nicht spätestens bei Ablieferung wirksam angezeigt" (!a.timely 0)]

def Notice.unclear (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies clearSource,
  .fact "Verlust oder Beschädigung liegt vor" a.present [clearSource],
  .check "Eine Anzeige ist erstattet" a.sentDay.isSome,
  .check "Die Anzeige kennzeichnet Verlust oder Beschädigung nicht hinreichend deutlich" (a.clear != Evidence.yes)]

def Notice.hiddenUnnoticed (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies hiddenSource,
  .fact "Verlust oder Beschädigung liegt vor" a.present [hiddenSource],
  .check "Verlust oder Beschädigung ist äußerlich nicht erkennbar" (a.visible == Evidence.no),
  .check "Anzeigen können Empfänger oder Absender" a.partyOk,
  .check "Verlust oder Beschädigung ist nicht innerhalb von sieben Tagen nach Ablieferung wirksam angezeigt" (!a.timely 7)]

def Notice.delayLapsed (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delayNoticeSource,
  .fact "Es werden Ansprüche wegen Überschreitung der Lieferfrist geltend gemacht" a.delayClaim [delayNoticeSource],
  .check "Anzeigen kann nur der Empfänger" (a.notifier == Notifier.receiver),
  .check "Die Überschreitung ist nicht innerhalb von 21 Tagen nach Ablieferung wirksam angezeigt" (!a.timely 21)]

def Notice.formRequired (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies textFormSource,
  .check "Die Anzeige wird nach Ablieferung erstattet" (a.sentDay.any (· > 0)),
  .check "Die Anzeige ist in Textform erstattet" (a.textForm == Evidence.yes)]

def Notice.dispatchSuffices (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dispatchSource,
  .check "Die Anzeige wird nach Ablieferung erstattet" (a.sentDay.any (· > 0)),
  .fact "Die Anzeige ist in Textform erstattet" a.textForm [dispatchSource],
  .check "Die rechtzeitige Absendung wahrt die Frist"
    (a.timely (if a.delayClaim == Evidence.yes then 21 else 7)),
  .check "Der Zugang liegt nach Fristablauf" (a.receivedDay.any (· > (if a.delayClaim == Evidence.yes then 21 else 7)))]

def Notice.delivererSuffices (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delivererSource,
  .check "Die Anzeige wird bei Ablieferung erstattet" (a.sentDay == some 0),
  .fact "Die Anzeige geht an denjenigen, der das Gut abliefert" a.toDeliverer [delivererSource],
  .check "Die Anzeige ist hinreichend deutlich" (a.clear == Evidence.yes)]

def Notice.findings (a : Notice) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "visible" [visibleSource] "Es wird vermutet, dass das Gut vollständig und unbeschädigt abgeliefert wurde" a.visibleUnnoticed,
   b "unclear" [clearSource] "Die Anzeige genügt nicht, weil sie nicht hinreichend deutlich ist" a.unclear,
   b "hidden" [hiddenSource] "Es wird vermutet, dass das Gut vollständig und unbeschädigt abgeliefert wurde, weil die Anzeige nach Ablauf von sieben Tagen fehlt" a.hiddenUnnoticed,
   b "delay" [delayNoticeSource] "Die Ansprüche wegen Überschreitung der Lieferfrist sind erloschen" a.delayLapsed,
   b "form" [textFormSource] "Die Anzeige nach Ablieferung ist in Textform erstattet" a.formRequired,
   b "dispatch" [dispatchSource] "Die rechtzeitige Absendung wahrt die Frist" a.dispatchSuffices,
   b "deliverer" [delivererSource] "Die Anzeige gegenüber dem Ablieferenden genügt" a.delivererSuffices]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def delivery : Delivery :=
  { subject := "Stückgut Hamburg–München", atTime := evaluation, contract := .yes, agreedDays := some 5, reasonableDays := 3,
    daysSinceTakeover := 4, deliveredDay := some 4, pinnedVersionApplies := .yes }

def lostDelivery : Delivery :=
  { delivery with
    subject := "Stückgut bleibt aus", daysSinceTakeover := 26, deliveredDay := none, compensationReceived := .yes,
    noticeDemanded := .yes, compensation := 120000, includedCosts := 8000 }

def recovered : Delivery :=
  { lostDelivery with
    subject := "Wiederaufgefundenes Gut", found := .yes, notified := .yes, noticeDay := ⟨2026, 11, 20⟩,
    deliveryDemanded := .yes, demandDay := ⟨2026, 12, 18⟩, refund := 112000 }

def claim : Claim :=
  { subject := "Maschinenteile gehen verloren", atTime := evaluation, kind := .loss, contract := .yes, inCustody := .yes,
    lossOrDamage := .yes, marketPrice := some 50000, valueUsed := 50000, claimed := 50000, determinationCents := 1500,
    wholeKg := 100, szrCents := 120, rateAtTakeover := .yes, freight := 4000, duties := 500, sundry := 500, costsClaimed := 5000,
    pinnedVersionApplies := .yes }

def damaged : Claim :=
  { claim with
    subject := "Beschädigte Maschinenteile", kind := .damage, damagedValue := 20000, claimed := 30000, repairCosts := 30000,
    determinationCents := 0, costsClaimed := 3000 }

def late : Claim :=
  { claim with
    subject := "Verspätete Lieferung", kind := .delay, lossOrDamage := .no, inCustody := .no, deadlineExceeded := .yes,
    delayDamage := 5000, freight := 1000, claimed := 3000 }

def pecuniary : Claim :=
  { claim with
    subject := "Entgangener Gewinn durch Pflichtverletzung", kind := .pecuniary, lossOrDamage := .no,
    breachOfDuty := .yes, propertyOrPersonal := .no, pecuniaryLoss := 400000 }

def outside : Outside :=
  { subject := "Dritter fordert Ersatz", atTime := evaluation, claimant := .third, contract := .yes, nonContract := .yes,
    lossDamage := .yes, thirdConsented := .yes, carrierKnew := .no, lostBefore := .no, pinnedVersionApplies := .yes }

def staffOutside : Outside :=
  { outside with subject := "Fahrer wird in Anspruch genommen", staff := .yes, intent := .no, reckless := .no, aware := .no }

def executing : Outside :=
  { outside with
    subject := "Unterfrachtführer befördert", executing := .yes, carrierLiable := .yes, extendsLiability := .yes,
    textConsent := .yes }

def notice : Notice :=
  { subject := "Anzeige eines Kratzers", atTime := evaluation, present := .yes, visible := .yes, notifier := .receiver,
    toCarrier := .yes, sentDay := some 0, receivedDay := some 0, clear := .yes, pinnedVersionApplies := .yes }

theorem delivery_periods_loss_deadline_and_recovery_follow_the_statute :
    delivery.inTime.established ∧ !delivery.exceeded.established ∧
    delivery.lossDeadline = 25 ∧ ({ delivery with crossBorder := true } : Delivery).lossDeadline = 35 ∧
    lostDelivery.lost.established ∧
    !({ lostDelivery with daysSinceTakeover := 25 } : Delivery).lost.established ∧
    !({ lostDelivery with crossBorder := true } : Delivery).lost.established ∧
    ({ lostDelivery with crossBorder := true, daysSinceTakeover := 36 } : Delivery).lost.established ∧
    !({ lostDelivery with deliveredDay := some 10 } : Delivery).lost.established ∧
    lostDelivery.noticeRight.established ∧ !({ lostDelivery with noticeDemanded := .no } : Delivery).noticeRight.established ∧
    recovered.redelivery.established ∧ !recovered.freeDisposal.established ∧
    !({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).redelivery.established ∧
    ({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).freeDisposal.established ∧
    !({ recovered with refund := 120000 } : Delivery).redelivery.established ∧
    ({ recovered with noticeDemanded := .no, notified := .no } : Delivery).freeDisposal.established := by
  decide +kernel

theorem exemptions_hazards_and_presumptions_follow_the_statute :
    claim.liable.established ∧ !({ claim with inCustody := .no } : Claim).liable.established ∧
    ({ claim with unavoidable := .yes } : Claim).exempt426.established ∧
    ({ claim with unavoidable := .yes } : Claim).compensation = 0 ∧
    ({ claim with hazards := [2] } : Claim).hazardExempt.established ∧
    !({ claim with hazards := [1], instructionIgnored := .yes } : Claim).hazardExempt.established ∧
    ({ claim with hazards := [1], instructionIgnored := .yes } : Claim).openVehicleBarred.established ∧
    ({ claim with hazards := [4], protectionDuty := .yes, measuresTaken := .no } : Claim).climateBarred.established ∧
    ({ claim with hazards := [4], protectionDuty := .yes, measuresTaken := .yes } : Claim).hazardExempt.established ∧
    !({ claim with hazards := [6], measuresTaken := .no } : Claim).hazardExempt.established ∧
    ({ claim with hazards := [6], measuresTaken := .no } : Claim).animalBarred.established ∧
    ({ claim with couldArise := [3] } : Claim).presumption.established ∧
    ({ claim with couldArise := [3] } : Claim).hazardExempt.established ∧
    !({ claim with couldArise := [1], extraordinaryLoss := .yes } : Claim).hazardExempt.established ∧
    ({ claim with couldArise := [1], extraordinaryLoss := .yes } : Claim).presumptionBarred.established ∧
    ({ claim with couldArise := [1], extraordinaryLoss := .no } : Claim).presumption.established := by
  decide +kernel

theorem values_follow_market_price_invoice_and_difference :
    claim.goodsValue = 50000 ∧ claim.lossValue.established ∧ claim.marketValue.established ∧
    ({ claim with marketPrice := none, commonValue := 48000 } : Claim).goodsValue = 48000 ∧
    ({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, invoiceTransport := 2000, valueUsed := 50000 } : Claim).invoicePresumption.established ∧
    !({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, invoiceTransport := 2000, valueUsed := 30000 } : Claim).marketValue.established ∧
    !claim.invoicePresumption.established ∧
    damaged.damage0 = 30000 ∧ damaged.damageValue.established ∧ damaged.costPresumption.established ∧
    !({ damaged with repairCosts := 12000 } : Claim).costPresumption.established ∧
    ({ claim with lostPercent := 40, claimed := 20000 } : Claim).lossValue.established ∧
    claim.determination.established ∧ !({ claim with determinationCents := 0 } : Claim).determination.established ∧
    claim.costs.established ∧ damaged.costs.established ∧
    !({ claim with costsClaimed := 4000 } : Claim).costs.established ∧
    !claim.furtherExcluded.established ∧ ({ claim with furtherClaimed := .yes } : Claim).furtherExcluded.established := by
  decide +kernel

theorem the_caps_are_8_33_units_per_kilogram_three_times_freight_and_three_times_the_loss :
    claim.capCents = 99960 ∧ !claim.capApplies.established ∧ claim.compensation = 56500 ∧
    ({ claim with marketPrice := some 200000 } : Claim).capApplies.established ∧
    ({ claim with marketPrice := some 200000 } : Claim).compensation = 104960 ∧
    ({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).lifted.established ∧
    !({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).capApplies.established ∧
    ({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).compensation = 206500 ∧
    ({ claim with reckless := .yes, actor := .carrier } : Claim).lifted.established = false ∧
    ({ claim with reckless := .yes, aware := .yes, actor := .carrier } : Claim).lifted.established ∧
    ({ claim with reckless := .yes, aware := .yes, actor := .stranger } : Claim).lifted.established = false ∧
    ({ claim with pieces := 3, wholeDevalued := false, devaluedKg := 20, wholeKg := 100 } : Claim).baseKg = 20 ∧
    ({ claim with pieces := 3, wholeDevalued := false, devaluedKg := 20, wholeKg := 100 } : Claim).capPart.established ∧
    !({ claim with pieces := 3, wholeDevalued := false, devaluedKg := 20, wholeKg := 100 } : Claim).capWhole.established ∧
    ({ claim with pieces := 3, wholeDevalued := true } : Claim).capWhole.established ∧
    claim.unit.established ∧ !({ claim with szrCents := 0 } : Claim).unit.established ∧
    late.delayCapApplies.established ∧ late.compensation = 3000 ∧
    !({ late with delayDamage := 2500 } : Claim).delayCapApplies.established ∧
    ({ late with delayDamage := 2500 } : Claim).compensation = 2500 ∧
    pecuniary.pecuniary.established ∧ pecuniary.lossAmount = 50000 ∧ pecuniary.compensation = 150000 ∧
    !({ pecuniary with propertyOrPersonal := .yes } : Claim).pecuniary.established ∧
    ({ pecuniary with propertyOrPersonal := .yes } : Claim).compensation = 0 := by
  decide +kernel

theorem contribution_and_the_persons_for_whom_the_carrier_answers :
    ({ claim with contributed := .yes, contributionPct := 30 } : Claim).apportioned.established ∧
    ({ claim with contributed := .yes, contributionPct := 30 } : Claim).shareOfDamage = 35000 ∧
    !claim.apportioned.established ∧
    ({ claim with actor := .staff, inDuties := .yes } : Claim).staffAct.established ∧
    !({ claim with actor := .staff, inDuties := .no } : Claim).staffAct.established ∧
    ({ claim with actor := .other, usedForCarriage := .yes } : Claim).helperAct.established ∧
    !({ claim with actor := .stranger, usedForCarriage := .yes } : Claim).helperAct.established ∧
    ({ claim with actor := .staff, inDuties := .yes, reckless := .yes, aware := .yes } : Claim).lifted.established ∧
    !({ claim with actor := .staff, inDuties := .no, reckless := .yes, aware := .yes } : Claim).lifted.established := by
  decide +kernel

theorem outside_claims_staff_and_executing_carrier_follow_the_statute :
    outside.thirdDefence.established ∧
    ({ outside with claimant := .sender, lossDamage := .no, delayClaim := .yes } : Outside).partyClaim.established ∧
    !outside.partyClaim.established ∧
    ({ outside with deviation := .yes } : Outside).barredAgreement.established ∧
    !({ outside with deviation := .yes } : Outside).thirdDefence.established ∧
    ({ outside with deviation := .yes, agreedCap := .yes, capHundredths := 400 } : Outside).lowCap.established ∧
    ({ outside with deviation := .yes, agreedCap := .yes, capHundredths := 400 } : Outside).thirdDefence.established ∧
    !({ outside with deviation := .yes, agreedCap := .yes, capHundredths := 100 } : Outside).lowCap.established ∧
    ({ outside with thirdConsented := .no, carrierKnew := .yes } : Outside).barredConsent.established ∧
    ({ outside with lostBefore := .yes } : Outside).barredLost.established ∧
    !({ outside with lostBefore := .yes } : Outside).thirdDefence.established ∧
    staffOutside.staffInvoke.established ∧ !staffOutside.staffBarred.established ∧
    ({ staffOutside with reckless := .yes, aware := .yes } : Outside).staffBarred.established ∧
    !({ staffOutside with reckless := .yes, aware := .yes } : Outside).staffInvoke.established ∧
    !({ staffOutside with reckless := .yes, aware := .no } : Outside).staffBarred.established ∧
    executing.executingLiable.established ∧ executing.extensionBinds.established ∧ executing.defences.established ∧
    executing.joint.established ∧
    !({ executing with textConsent := .no } : Outside).extensionBinds.established ∧
    ({ executing with staff := .yes, intent := .no, reckless := .no } : Outside).executingStaff.established ∧
    !({ executing with executing := .no } : Outside).executingLiable.established := by
  decide +kernel

theorem damage_notices_follow_the_deadlines_of_the_statute :
    notice.delivererSuffices.established = false ∧ ({ notice with toCarrier := .no, toDeliverer := .yes } : Notice).delivererSuffices.established ∧
    !notice.visibleUnnoticed.established ∧
    ({ notice with sentDay := none } : Notice).visibleUnnoticed.established ∧
    ({ notice with clear := .no } : Notice).unclear.established ∧
    ({ notice with clear := .no } : Notice).visibleUnnoticed.established ∧
    ({ notice with visible := .no, sentDay := some 7, receivedDay := some 7, textForm := .yes } : Notice).hiddenUnnoticed.established = false ∧
    ({ notice with visible := .no, sentDay := some 8, receivedDay := some 8, textForm := .yes } : Notice).hiddenUnnoticed.established ∧
    ({ notice with visible := .no, sentDay := some 5, receivedDay := some 9, textForm := .yes } : Notice).dispatchSuffices.established ∧
    ({ notice with sentDay := some 5, textForm := .yes } : Notice).formRequired.established ∧
    !({ notice with sentDay := some 5, textForm := .no } : Notice).formRequired.established ∧
    !notice.formRequired.established ∧
    !({ notice with visible := .no, sentDay := some 5, receivedDay := some 9, textForm := .no } : Notice).dispatchSuffices.established ∧
    ({ notice with visible := .no, sentDay := some 5, receivedDay := some 9, textForm := .no } : Notice).hiddenUnnoticed.established ∧
    ({ notice with delayClaim := .yes, sentDay := some 22, textForm := .yes } : Notice).delayLapsed.established ∧
    !({ notice with delayClaim := .yes, sentDay := some 21, textForm := .yes } : Notice).delayLapsed.established ∧
    !({ notice with delayClaim := .yes, notifier := .sender, sentDay := some 22, textForm := .yes } : Notice).delayLapsed.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-carrier-liability-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Verursachung, Sorgfalt, Vorsatz und Leichtfertigkeit werden als Belege oder Eingaben übernommen; Beträge sind Cent, der Kurs je Sonderziehungsrecht ist eine Eingabe."]⟩

def cases : List PackageCase := [
  mk "delivery" "Das Gut wird innerhalb der vereinbarten Lieferfrist abgeliefert." evaluation delivery.findings,
  mk "delivery-late" "Das Gut kommt am achten Tag; die Lieferfrist von fünf Tagen ist überschritten, das Gut ist aber nicht verloren."
    evaluation ({ delivery with daysSinceTakeover := 8, deliveredDay := some 8 } : Delivery).findings,
  mk "delivery-lost" "Das Gut ist nach 26 Tagen nicht abgeliefert; die Verlustvermutung greift, die Benachrichtigung wird verlangt."
    evaluation lostDelivery.findings,
  mk "delivery-abroad" "Bei grenzüberschreitender Beförderung gilt eine Frist von 30 Tagen; nach 26 Tagen ist das Gut noch nicht als verloren zu betrachten."
    evaluation ({ lostDelivery with crossBorder := true } : Delivery).findings,
  mk "delivery-recovered" "Das Gut wird wiedergefunden; der Anspruchsberechtigte verlangt binnen Monatsfrist die Ablieferung gegen Erstattung abzüglich der Kosten."
    evaluation recovered.findings,
  mk "delivery-recovered-late" "Das Verlangen geht nach Ablauf der Monatsfrist ein; der Frachtführer darf frei verfügen."
    evaluation ({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).findings,
  mk "claim-loss" "Maschinenteile gehen verloren; der Frachtführer ersetzt den Wert, die Feststellungskosten und die Fracht."
    evaluation claim.findings,
  mk "claim-loss-capped" "Wert 2000 Euro bei 100 Kilogramm; die Entschädigung ist auf 8,33 Rechnungseinheiten je Kilogramm begrenzt."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, claimed := 200000 } : Claim).findings,
  mk "claim-damage" "Beschädigung: der Wertunterschied wird ersetzt, die Behebungskosten entsprechen ihm."
    evaluation damaged.findings,
  mk "claim-invoice" "Das Gut wurde unmittelbar vor der Übernahme verkauft; der Kaufpreis abzüglich Beförderungskosten gilt als Marktpreis."
    evaluation ({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, invoiceTransport := 2000 } : Claim).findings,
  mk "claim-delay" "Die Lieferfrist ist überschritten; der Verspätungsschaden von 50 Euro wird auf das Dreifache der Fracht begrenzt."
    evaluation late.findings,
  mk "claim-unavoidable" "Ein Hochwasser ließ sich auch bei größter Sorgfalt nicht abwenden; der Frachtführer ist befreit."
    evaluation ({ claim with unavoidable := .yes } : Claim).findings,
  mk "claim-hazard" "Der Schaden beruht auf ungenügender Verpackung durch den Absender; der Frachtführer ist befreit."
    evaluation ({ claim with hazards := [2] } : Claim).findings,
  mk "claim-open-vehicle" "Das Gut wurde trotz Weisung im offenen Fahrzeug befördert; der Frachtführer kann sich nicht auf die Gefahr berufen."
    evaluation ({ claim with hazards := [1], instructionIgnored := .yes } : Claim).findings,
  mk "claim-presumption" "Der Schaden konnte aus Rost entstehen; die Entstehung aus der Gefahr wird vermutet."
    evaluation ({ claim with couldArise := [4] } : Claim).findings,
  mk "claim-presumption-barred" "Bei außergewöhnlich großem Verlust gilt die Vermutung für offene Fahrzeuge nicht."
    evaluation ({ claim with couldArise := [1], extraordinaryLoss := .yes } : Claim).findings,
  mk "claim-climate" "Ein Kühltransport ohne Schutzmaßnahmen: der Frachtführer kann sich nicht auf die Beschaffenheit des Gutes berufen."
    evaluation ({ claim with hazards := [4], protectionDuty := .yes, measuresTaken := .no } : Claim).findings,
  mk "claim-animals" "Die Beförderung lebender Tiere ohne die erforderlichen Maßnahmen: keine Befreiung."
    evaluation ({ claim with hazards := [6], measuresTaken := .no } : Claim).findings,
  mk "claim-contribution" "Der Absender hat zu 30 Prozent zum Schaden beigetragen."
    evaluation ({ claim with contributed := .yes, contributionPct := 30 } : Claim).findings,
  mk "claim-staff" "Ein Fahrer beschädigt das Gut in Ausübung seiner Verrichtungen."
    evaluation ({ claim with actor := .staff, inDuties := .yes } : Claim).findings,
  mk "claim-helper" "Ein beauftragter Subunternehmer beschädigt das Gut bei Ausführung der Beförderung."
    evaluation ({ claim with actor := .other, usedForCarriage := .yes } : Claim).findings,
  mk "claim-stranger" "Ein Unbeteiligter beschädigt das Gut; der Frachtführer hat nicht für ihn einzustehen."
    evaluation ({ claim with actor := .stranger } : Claim).findings,
  mk "claim-lifted" "Der Fahrer lädt das Gut leichtfertig im Bewusstsein der Schadenswahrscheinlichkeit ab; die Begrenzung entfällt."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, actor := .staff, inDuties := .yes, reckless := .yes, aware := .yes } : Claim).findings,
  mk "claim-part-devalued" "Von drei Frachtstücken ist nur ein Teil von 20 Kilogramm entwertet; dieser ist Berechnungsgrundlage."
    evaluation ({ claim with pieces := 3, wholeDevalued := false, devaluedKg := 20 } : Claim).findings,
  mk "claim-whole-devalued" "Von drei Frachtstücken ist die gesamte Sendung entwertet."
    evaluation ({ claim with pieces := 3, wholeDevalued := true } : Claim).findings,
  mk "claim-pecuniary" "Entgangener Gewinn infolge einer Pflichtverletzung: höchstens das Dreifache des Betrags bei Verlust."
    evaluation pecuniary.findings,
  mk "claim-further" "Der Anspruchsteller verlangt zusätzlich Folgeschäden; sie sind nicht zu ersetzen."
    evaluation ({ claim with furtherClaimed := .yes } : Claim).findings,
  mk "outside-third" "Ein Dritter macht einen außervertraglichen Anspruch geltend; der Frachtführer kann sich auf die Einwendungen berufen."
    evaluation outside.findings,
  mk "outside-party" "Der Absender stützt eine Verspätungsforderung auf Deliktsrecht; die Haftungsbefreiungen gelten auch hier."
    evaluation ({ outside with claimant := .sender, lossDamage := .no, delayClaim := .yes } : Outside).findings,
  mk "outside-agreement" "Die Einwendung beruht auf einer Vereinbarung zu Lasten des Absenders; gegenüber dem Dritten ist sie ausgeschlossen."
    evaluation ({ outside with deviation := .yes } : Outside).findings,
  mk "outside-low-cap" "Eine vereinbarte Begrenzung von 4 Rechnungseinheiten je Kilogramm bleibt auch gegenüber dem Dritten wirksam."
    evaluation ({ outside with deviation := .yes, agreedCap := .yes, capHundredths := 400 } : Outside).findings,
  mk "outside-no-consent" "Der Dritte hat der Beförderung nicht zugestimmt und der Frachtführer wusste das."
    evaluation ({ outside with thirdConsented := .no, carrierKnew := .yes } : Outside).findings,
  mk "outside-lost" "Das Gut war dem Dritten vor der Übernahme abhanden gekommen."
    evaluation ({ outside with lostBefore := .yes } : Outside).findings,
  mk "outside-staff" "Der Fahrer wird außervertraglich in Anspruch genommen; er kann sich auf die Befreiungen berufen."
    evaluation staffOutside.findings,
  mk "outside-staff-reckless" "Der Fahrer handelte leichtfertig im Bewusstsein der Schadenswahrscheinlichkeit."
    evaluation ({ staffOutside with reckless := .yes, aware := .yes } : Outside).findings,
  mk "outside-executing" "Ein Unterfrachtführer befördert; er haftet als Frachtführer, beide als Gesamtschuldner, die erweiterte Haftung nur mit Zustimmung."
    evaluation executing.findings,
  mk "outside-executing-no-consent" "Ohne Zustimmung in Textform wirkt die erweiterte Haftung nicht gegen den ausführenden Frachtführer."
    evaluation ({ executing with textConsent := .no } : Outside).findings,
  mk "outside-executing-staff" "Die Leute des ausführenden Frachtführers werden außervertraglich in Anspruch genommen."
    evaluation ({ executing with staff := .yes, intent := .no, reckless := .no } : Outside).findings,
  mk "notice" "Der Empfänger zeigt bei Ablieferung einen Kratzer deutlich an."
    evaluation notice.findings,
  mk "notice-missing" "Der äußerlich erkennbare Schaden wird bei Ablieferung nicht angezeigt; die Vermutung der Unversehrtheit greift."
    evaluation ({ notice with sentDay := none } : Notice).findings,
  mk "notice-unclear" "Die Anzeige bezeichnet den Schaden nicht hinreichend deutlich."
    evaluation ({ notice with clear := .no } : Notice).findings,
  mk "notice-hidden-late" "Der verdeckte Schaden wird erst am achten Tag angezeigt."
    evaluation ({ notice with visible := .no, sentDay := some 8, receivedDay := some 8, textForm := .yes } : Notice).findings,
  mk "notice-dispatch" "Der verdeckte Schaden wird am fünften Tag in Textform abgesandt und geht am neunten Tag zu; die Absendung genügt."
    evaluation ({ notice with visible := .no, sentDay := some 5, receivedDay := some 9, textForm := .yes } : Notice).findings,
  mk "notice-delay-lapsed" "Die Verspätung wird erst am 22. Tag angezeigt; die Ansprüche sind erloschen."
    evaluation ({ notice with delayClaim := .yes, present := .no, sentDay := some 22, receivedDay := some 22, textForm := .yes } : Notice).findings,
  mk "notice-deliverer" "Der Empfänger zeigt dem Fahrer bei Ablieferung den Schaden deutlich an."
    evaluation ({ notice with toCarrier := .no, toDeliverer := .yes } : Notice).findings
]

end Examples

def package : Package :=
  ⟨"carrier-liability", "Haftung des Frachtführers nach §§ 423–438 HGB", Examples.cases⟩

end GermanLegalLean.HGB.CarrierLiability
