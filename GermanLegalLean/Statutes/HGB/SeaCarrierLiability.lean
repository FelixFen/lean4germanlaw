import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.SeaCarrierLiability

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

-- § 497
abbrev rankSource := "hgb.497.1.1.rank-of-several-liens-follows-section-442"
-- § 498
abbrev liabilitySource := "hgb.498.1.1.carrier-liable-for-loss-and-damage-from-takeover-to-delivery"
abbrev unavoidableSource := "hgb.498.2.1.no-liability-for-unavoidable-circumstances"
abbrev unseaworthySource := "hgb.498.2.2.unseaworthy-ship-needs-proof-that-defect-was-undiscoverable"
abbrev apportionSource := "hgb.498.3.1.contribution-reduces-compensation"
-- § 499
abbrev perilSource := "hgb.499.1.1.no-liability-for-special-perils"
abbrev avoidableSource := "hgb.499.1.2.perils-defence-lost-if-damage-was-avoidable"
abbrev presumeSource := "hgb.499.2.1.damage-presumed-from-possible-peril"
abbrev presumeSeaworthySource := "hgb.499.2.2.no-presumption-for-unseaworthy-ship"
abbrev climateSource := "hgb.499.3.1.natural-quality-defence-needs-protective-measures"
abbrev animalSource := "hgb.499.4.1.live-animal-defence-needs-measures"
-- § 500
abbrev deckSource := "hgb.500.1.1.unauthorised-deck-loading-liability-without-fault"
abbrev deckPresumeSource := "hgb.500.2.1.deck-loading-presumed-cause"
-- § 501
abbrev staffSource := "hgb.501.1.1.carrier-answers-for-staff-and-crew"
abbrev helperSource := "hgb.501.2.1.carrier-answers-for-other-persons-used"
-- § 502
abbrev lossValueSource := "hgb.502.1.1.loss-compensated-at-value-at-destination"
abbrev damageValueSource := "hgb.502.2.1.damage-compensated-by-difference-in-value"
abbrev costPresumptionSource := "hgb.502.2.2.repair-costs-presumed-equal-to-difference"
abbrev marketValueSource := "hgb.502.3.1.value-is-market-price-or-common-value"
abbrev invoiceSource := "hgb.502.3.2.invoice-price-presumed-market-price"
abbrev savingsSource := "hgb.502.4.1.saved-duties-costs-and-freight-are-deducted"
-- § 503
abbrev determinationSource := "hgb.503.1.1.carrier-bears-cost-of-determining-damage"
-- § 504
abbrev capSource := "hgb.504.1.1.cap-of-666-67-units-per-piece-or-2-units-per-kilogram"
abbrev loadUnitSource := "hgb.504.1.2.documented-contents-of-container-count-as-units"
abbrev loadUnitOwnSource := "hgb.504.1.3.undocumented-container-counts-as-one-unit"
abbrev capWholeSource := "hgb.504.2.nr1.whole-cargo-is-basis-if-wholly-devalued"
abbrev capPartSource := "hgb.504.2.nr2.devalued-part-is-basis-if-partly-devalued"
-- § 505
abbrev rateSource := "hgb.505.1.2.unit-is-converted-at-rate-on-delivery-day"
abbrev rateMethodSource := "hgb.505.1.3.rate-follows-imf-method-on-that-day"
-- § 506
abbrev partyClaimSource := "hgb.506.1.1.exemptions-apply-to-claims-outside-contract"
abbrev thirdSource := "hgb.506.2.1.carrier-may-invoke-defences-against-third-parties"
abbrev barredAgreementSource := "hgb.506.2.2.nr1.defence-barred-if-based-on-agreement-to-shippers-detriment"
abbrev barredConsentSource := "hgb.506.2.2.nr2.defence-barred-if-third-did-not-consent-and-carrier-knew"
abbrev barredLostSource := "hgb.506.2.2.nr3.defence-barred-if-goods-were-lost-by-third"
abbrev nauticalAgreementSource := "hgb.506.2.3.1.agreed-nautical-fault-exemption-stays-valid"
-- § 507
abbrev liftedWilfulSource := "hgb.507.1.nr1.exemptions-lost-on-intent-or-reckless-conduct-of-carrier"
abbrev liftedDeckSource := "hgb.507.1.nr2.exemptions-lost-on-deck-loading-against-under-deck-agreement"
-- § 508
abbrev staffInvokeSource := "hgb.508.1.1.staff-may-invoke-exemptions"
abbrev crewInvokeSource := "hgb.508.1.2.crew-may-invoke-exemptions"
abbrev invokeBarredSource := "hgb.508.2.1.exemptions-lost-on-qualified-fault"
abbrev jointStaffSource := "hgb.508.3.1.carrier-and-staff-are-joint-debtors"
-- § 509
abbrev executingSource := "hgb.509.1.1.executing-carrier-liable-as-carrier"
abbrev extensionSource := "hgb.509.2.1.extended-liability-binds-executing-carrier-only-with-consent"
abbrev defencesSource := "hgb.509.3.1.executing-carrier-has-carriers-defences"
abbrev jointSource := "hgb.509.4.1.carrier-and-executing-carrier-are-joint-debtors"
abbrev executingStaffSource := "hgb.509.5.1.staff-and-crew-of-executing-carrier-covered-by-508"
-- § 510
abbrev visibleSource := "hgb.510.1.1.unnoticed-visible-damage-presumes-faultless-delivery"
abbrev clearSource := "hgb.510.1.2.notice-must-describe-loss-or-damage-clearly"
abbrev hiddenSource := "hgb.510.2.1.hidden-damage-needs-notice-within-three-days"
abbrev textFormSource := "hgb.510.3.1.notice-must-be-in-text-form"
abbrev dispatchSource := "hgb.510.3.2.timely-dispatch-preserves-the-deadline"
abbrev delivererSource := "hgb.510.4.1.notice-to-deliverer-suffices"
-- § 511
abbrev lossPresumptionSource := "hgb.511.1.1.goods-may-be-treated-as-lost-after-extended-period"
abbrev lossExceptionSource := "hgb.511.1.2.no-loss-presumption-while-lien-or-retention-bars-delivery"
abbrev noticeRightSource := "hgb.511.2.1.claimant-may-demand-notice-of-recovery"
abbrev redeliverySource := "hgb.511.3.1.claimant-may-demand-delivery-against-refund-within-a-month"
abbrev freeDisposalSource := "hgb.511.4.1.carrier-may-dispose-freely-of-recovered-goods"
-- § 512
abbrev negotiatedSource := "hgb.512.1.1.deviations-need-individually-negotiated-agreement"
abbrev nauticalTermSource := "hgb.512.2.nr1.standard-terms-may-exclude-liability-for-nautical-fault-and-fire"
abbrev higherCapSource := "hgb.512.2.nr2.standard-terms-may-set-higher-cap"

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
  | carrier | staff | crew | other | stranger
  deriving BEq, DecidableEq, Repr

inductive Kind where
  | loss | damage
  deriving BEq, DecidableEq, Repr

inductive Claimant where
  | sender | receiver | third
  deriving BEq, DecidableEq, Repr

/-! ### § 497: Rang mehrerer Pfandrechte -/

/-- Rechtsgrund eines Pfandrechts am Gut: §§ 397, 440, 464, 475b, 495 oder ein anderer. -/
inductive Basis where
  | s397 | s440 | s464 | s475b | s495 | other
  deriving BEq, DecidableEq, Repr

structure Liens where
  subject : String
  atTime : Moment
  sameGoods : Evidence := .unknown
  bases : List Basis := []
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Anzahl der Pfandrechte, die auf einer der in § 497 genannten Vorschriften beruhen. -/
def Liens.counted (a : Liens) : Nat := (a.bases.filter (· != Basis.other)).length

def Liens.rank (a : Liens) : Guard := .all [
  sc a.subject a.pinnedVersionApplies rankSource,
  .fact "Die Pfandrechte bestehen an demselben Gut" a.sameGoods [rankSource],
  .check "Mehrere Pfandrechte sind nach §§ 397, 440, 464, 475b oder 495 begründet" (a.counted ≥ 2)]

def Liens.findings (a : Liens) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "rank" [rankSource] "Der Rang der Pfandrechte untereinander bestimmt sich nach § 442" a.rank]

/-! ### §§ 498 bis 505, 507: Haftung und Entschädigung -/

/-- Ein Haftungsfall. Beträge sind Cent, Gewichte ganze Kilogramm, `szrCents` die Cent je Sonderziehungsrecht. -/
structure Claim where
  subject : String
  atTime : Moment
  kind : Kind := .loss
  contract : Evidence := .unknown
  inCustody : Evidence := .unknown
  lossOrDamage : Evidence := .unknown
  contributed : Evidence := .unknown
  contributionPct : Nat := 0
  /-- Schaden durch die Sorgfalt eines ordentlichen Verfrachters nicht abzuwenden (§ 498 Absatz 2 Satz 1). -/
  unavoidable : Evidence := .unknown
  unseaworthy : Evidence := .unknown
  probableCause : Evidence := .unknown
  notDiscoverable : Evidence := .unknown
  /-- Nummern der Umstände aus § 499 Absatz 1, auf die der Schaden zurückgeführt wird. -/
  perils : List Nat := []
  /-- Nummern der Umstände, aus denen der Schaden nach den Umständen entstehen konnte (§ 499 Absatz 2). -/
  couldArise : List Nat := []
  avoidable : Evidence := .unknown
  protectionDuty : Evidence := .unknown
  measuresTaken : Evidence := .unknown
  deckLoaded : Evidence := .unknown
  deckConsent : Evidence := .unknown
  deckCaused : Evidence := .unknown
  agreedUnderDeck : Evidence := .unknown
  actor : Actor := .stranger
  fault : Evidence := .unknown
  usedForCarriage : Evidence := .unknown
  marketPrice : Option Nat := none
  commonValue : Nat := 0
  soldBefore : Evidence := .unknown
  invoicePrice : Nat := 0
  valueUsed : Nat := 0
  /-- Anteil des verlorenen Gutes am Wert in Prozent. -/
  lostPercent : Nat := 100
  damagedValue : Nat := 0
  repairCosts : Nat := 0
  claimed : Nat := 0
  savedCosts : Nat := 0
  savedFreight : Nat := 0
  determinationCents : Nat := 0
  /-- Frachtstücke außerhalb von Lademitteln. -/
  loose : Nat := 1
  /-- Lademittel (Container, Paletten), die Frachtstücke zusammenfassen. -/
  containers : Nat := 0
  /-- Stücke und Einheiten, die das Beförderungsdokument als in den Lademitteln enthalten angibt. -/
  documentedUnits : Nat := 0
  unitsCounted : Nat := 1
  wholeKg : Nat := 0
  severalPieces : Bool := false
  wholeDevalued : Bool := true
  devaluedUnits : Nat := 0
  devaluedKg : Nat := 0
  szrCents : Nat := 0
  rateAtDelivery : Evidence := .unknown
  rateImfMethod : Evidence := .unknown
  intent : Evidence := .unknown
  reckless : Evidence := .unknown
  aware : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Claim.base (a : Claim) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Ein Stückgutfrachtvertrag besteht" a.contract [source]]

/-- § 498 Absatz 1. -/
def Claim.liable (a : Claim) : Guard := .all [
  a.base liabilitySource,
  .fact "Das Gut war zwischen Übernahme und Ablieferung in der Obhut des Verfrachters" a.inCustody [liabilitySource],
  .fact "Das Gut ist verloren gegangen oder beschädigt worden" a.lossOrDamage [liabilitySource]]

/-- § 498 Absatz 2 Satz 2: Schiff seeuntüchtig oder ladungsuntüchtig und der Mangel ist wahrscheinlich ursächlich. -/
def Claim.defectLikely (a : Claim) : Bool := a.unseaworthy == Evidence.yes && a.probableCause == Evidence.yes

def Claim.exempt498 (a : Claim) : Guard := .all [
  a.base unavoidableSource, a.liable,
  .fact "Der Schaden beruht auf Umständen, die durch die Sorgfalt eines ordentlichen Verfrachters nicht abzuwenden waren" a.unavoidable [unavoidableSource],
  .check "Bei wahrscheinlichem Mangel der See- oder Ladungstüchtigkeit ist bewiesen, dass der Mangel bis zum Antritt der Reise nicht zu entdecken war"
    (!a.defectLikely || a.notDiscoverable == Evidence.yes)]

def Claim.exemptionLost (a : Claim) : Guard := .all [
  a.base unseaworthySource, a.liable,
  .fact "Das Schiff war seeuntüchtig oder ladungsuntüchtig" a.unseaworthy [unseaworthySource],
  .fact "Es ist wahrscheinlich, dass der Schaden auf dem Mangel beruht" a.probableCause [unseaworthySource],
  .check "Der Verfrachter beweist nicht, dass der Mangel bei Anwendung der gebotenen Sorgfalt nicht zu entdecken war" (a.notDiscoverable != Evidence.yes)]

def Claim.apportioned (a : Claim) : Guard := .all [
  a.base apportionSource, a.liable,
  .fact "Ein Verschulden des Beschädigten hat bei der Entstehung des Schadens mitgewirkt" a.contributed [apportionSource]]

/-- Umstände nach § 499 Absatz 1 Satz 1, auf die sich der Verfrachter berufen darf (Absätze 3 und 4). -/
def Claim.usable (a : Claim) (n : Nat) : Bool :=
  (1 ≤ n && n ≤ 9) &&
    (if n == 6 then a.protectionDuty != Evidence.yes || a.measuresTaken == Evidence.yes
     else if n == 7 then a.measuresTaken == Evidence.yes
     else true)

/-- Vermutung nach Absatz 2 Satz 1; nicht bei seeuntüchtigem oder ladungsuntüchtigem Schiff (Satz 2). -/
def Claim.presumes (a : Claim) (n : Nat) : Bool :=
  1 ≤ n && n ≤ 9 && a.unseaworthy != Evidence.yes

def Claim.perilExempt (a : Claim) : Guard := .all [
  a.base perilSource, a.liable,
  .check "Der Schaden ist auf einen zulässig geltend gemachten Umstand des Absatzes 1 zurückzuführen oder wird vermutet darauf zurückzuführen"
    (a.perils.any a.usable || a.couldArise.any (fun n => a.usable n && a.presumes n)),
  .check "Der Schaden hätte nicht durch die Sorgfalt eines ordentlichen Verfrachters abgewendet werden können" (a.avoidable != Evidence.yes)]

def Claim.avoidableBarred (a : Claim) : Guard := .all [
  a.base avoidableSource, a.liable,
  .check "Der Verfrachter beruft sich auf einen Umstand des Absatzes 1" (!a.perils.isEmpty || !a.couldArise.isEmpty),
  .fact "Der Schaden hätte durch die Sorgfalt eines ordentlichen Verfrachters abgewendet werden können" a.avoidable [avoidableSource]]

def Claim.presumption (a : Claim) : Guard := .all [
  a.base presumeSource, a.liable,
  .check "Der Schaden konnte nach den Umständen aus einem Umstand des Absatzes 1 Satz 1 entstehen" (a.couldArise.any a.presumes)]

def Claim.presumptionBarred (a : Claim) : Guard := .all [
  a.base presumeSeaworthySource, a.liable,
  .check "Der Schaden konnte aus einem Umstand des Absatzes 1 Satz 1 entstehen" (a.couldArise.any (fun n => 1 ≤ n && n ≤ 9)),
  .fact "Das Gut wurde mit einem seeuntüchtigen oder ladungsuntüchtigen Schiff befördert" a.unseaworthy [presumeSeaworthySource]]

def Claim.climateBarred (a : Claim) : Guard := .all [
  a.base climateSource, a.liable,
  .check "Der Umstand ist die natürliche Art oder Beschaffenheit des Gutes" (a.perils.contains 6),
  .fact "Der Verfrachter ist zu besonderem Schutz gegen Hitze, Kälte oder ähnliche Einflüsse verpflichtet" a.protectionDuty [climateSource],
  .check "Der Verfrachter hat nicht alle Maßnahmen getroffen und Weisungen beachtet" (a.measuresTaken != Evidence.yes)]

def Claim.animalBarred (a : Claim) : Guard := .all [
  a.base animalSource, a.liable,
  .check "Der Umstand ist die Beförderung lebender Tiere" (a.perils.contains 7),
  .check "Der Verfrachter hat nicht alle Maßnahmen getroffen und Weisungen beachtet" (a.measuresTaken != Evidence.yes)]

/-- § 500 Satz 1: Deckverladung ohne die Zustimmung nach § 486 Absatz 4. -/
def Claim.deckLiability (a : Claim) : Guard := .all [
  a.base deckSource,
  .fact "Der Verfrachter hat Gut auf Deck verladen" a.deckLoaded [deckSource],
  .check "Die nach § 486 Absatz 4 erforderliche Zustimmung fehlt" (a.deckConsent != Evidence.yes),
  .fact "Das Gut ist auf Grund der Verladung auf Deck verloren gegangen oder beschädigt worden" a.deckCaused [deckSource]]

def Claim.deckPresumption (a : Claim) : Guard := .all [
  a.base deckPresumeSource,
  .fact "Der Verfrachter hat Gut auf Deck verladen" a.deckLoaded [deckPresumeSource],
  .check "Die nach § 486 Absatz 4 erforderliche Zustimmung fehlt" (a.deckConsent != Evidence.yes),
  .fact "Verlust oder Beschädigung des Gutes ist eingetreten" a.lossOrDamage [deckPresumeSource],
  .check "Die Vermutung ist nicht widerlegt" (a.deckCaused != Evidence.no)]

def Claim.staffAct (a : Claim) : Guard := .all [
  a.base staffSource,
  .check "Der Handelnde gehört zu den Leuten des Verfrachters oder zur Schiffsbesatzung" (a.actor == Actor.staff || a.actor == Actor.crew),
  .fact "Der Handelnde hat schuldhaft gehandelt" a.fault [staffSource]]

def Claim.helperAct (a : Claim) : Guard := .all [
  a.base helperSource,
  .check "Der Handelnde ist eine sonstige bei der Beförderung eingesetzte Person" (a.actor == Actor.other),
  .fact "Der Verfrachter hat sich der Person bei Ausführung der Beförderung bedient" a.usedForCarriage [helperSource],
  .fact "Die Person hat schuldhaft gehandelt" a.fault [helperSource]]

def Claim.exempt (a : Claim) : Guard := .any [a.exempt498, a.perilExempt]

/-- § 502 Absatz 3: Marktpreis, sonst gemeiner Wert; bei Verkauf unmittelbar vor der Übernahme der Kaufpreis samt Beförderungskosten. -/
def Claim.goodsValue (a : Claim) : Nat :=
  a.marketPrice.getD (if a.soldBefore == Evidence.yes then a.invoicePrice else a.commonValue)

/-- Wert des verlorenen Teils oder Wertunterschied vor Abzügen. -/
def Claim.damage0 (a : Claim) : Nat :=
  match a.kind with
  | .loss => a.goodsValue * a.lostPercent / 100
  | .damage => a.goodsValue - a.damagedValue

/-- § 502 Absatz 4: ersparte Zölle und sonstige Kosten, bei Verlust auch ersparte Fracht. -/
def Claim.saving (a : Claim) : Nat := a.savedCosts + (if a.kind == Kind.loss then a.savedFreight else 0)

def Claim.net (a : Claim) : Nat := a.damage0 - a.saving

def Claim.shareOfDamage (a : Claim) : Nat :=
  if a.contributed == Evidence.yes then a.net * (100 - min a.contributionPct 100) / 100 else a.net

def Claim.lossValue (a : Claim) : Guard := .all [
  a.base lossValueSource, a.liable,
  .check "Es geht um den Verlust des Gutes" (a.kind == Kind.loss),
  .check "Die Forderung entspricht dem Wert des verlorenen Gutes bei fristgemäßer Ablieferung am Bestimmungsort (nach Abzügen)" (a.claimed == a.net)]

def Claim.damageValue (a : Claim) : Guard := .all [
  a.base damageValueSource, a.liable,
  .check "Es geht um die Beschädigung des Gutes" (a.kind == Kind.damage),
  .check "Die Forderung entspricht dem Unterschied zwischen den Werten bei Ablieferung (nach Abzügen)" (a.claimed == a.net)]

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
  .fact "Das Gut ist unmittelbar vor der Übernahme zur Beförderung verkauft worden" a.soldBefore [invoiceSource],
  .check "Ein anderer Marktpreis ist nicht festgestellt" a.marketPrice.isNone,
  .check "Der Marktpreis entspricht dem Kaufpreis samt Beförderungskosten" (a.goodsValue == a.invoicePrice)]

def Claim.savings (a : Claim) : Guard := .all [
  a.base savingsSource, a.liable,
  .check "Zölle, sonstige Kosten oder bei Verlust Fracht sind erspart" (a.saving > 0),
  .check "Die Forderung ist um die ersparten Beträge gekürzt" (a.claimed + a.saving == a.damage0)]

def Claim.determination (a : Claim) : Guard := .all [
  a.base determinationSource, a.liable,
  .check "Es sind Kosten der Schadensfeststellung angefallen" (a.determinationCents > 0)]

/-- § 504 Absatz 1: Stücke und Einheiten; ein Lademittel zählt mit den im Dokument angegebenen Stücken, sonst als eine Einheit. -/
def Claim.unitsAll (a : Claim) : Nat :=
  a.loose + (if a.documentedUnits > 0 then a.documentedUnits else a.containers)

/-- Berechnungsgrundlage nach Absatz 2: gesamte Ladung oder nur der entwertete Teil. -/
def Claim.baseUnits (a : Claim) : Nat := if a.severalPieces && !a.wholeDevalued then a.devaluedUnits else a.unitsAll

def Claim.baseKg (a : Claim) : Nat := if a.severalPieces && !a.wholeDevalued then a.devaluedKg else a.wholeKg

/-- 666,67 Rechnungseinheiten je Stück oder Einheit, in Cent. -/
def Claim.capByUnit (a : Claim) : Nat := a.baseUnits * 66667 * a.szrCents / 100

/-- 2 Rechnungseinheiten je Kilogramm Rohgewicht, in Cent. -/
def Claim.capByKg (a : Claim) : Nat := a.baseKg * 2 * a.szrCents

/-- Der höhere der beiden Beträge ist maßgeblich. -/
def Claim.capCents (a : Claim) : Nat := max a.capByUnit a.capByKg

def Claim.liftedWilful (a : Claim) : Guard := .all [
  a.base liftedWilfulSource,
  .check "Der Verfrachter selbst hat gehandelt" (a.actor == Actor.carrier),
  .any [.fact "Der Schaden beruht auf Vorsatz des Verfrachters" a.intent [liftedWilfulSource],
    .all [.fact "Der Schaden beruht auf Leichtfertigkeit des Verfrachters" a.reckless [liftedWilfulSource],
      .fact "Der Verfrachter war sich bewusst, dass ein Schaden mit Wahrscheinlichkeit eintreten werde" a.aware [liftedWilfulSource]]]]

def Claim.liftedDeck (a : Claim) : Guard := .all [
  a.base liftedDeckSource,
  .fact "Mit dem Befrachter oder Ablader ist Beförderung unter Deck vereinbart" a.agreedUnderDeck [liftedDeckSource],
  .fact "Der Schaden ist darauf zurückzuführen, dass das Gut auf Deck verladen wurde" a.deckCaused [liftedDeckSource]]

def Claim.lifted (a : Claim) : Guard := .any [a.liftedWilful, a.liftedDeck]

def Claim.capApplies (a : Claim) : Guard := .all [
  a.base capSource, a.liable,
  .check "Die Entschädigung nach den §§ 502 und 503 übersteigt den Höchstbetrag"
    (a.shareOfDamage + a.determinationCents > a.capCents),
  .check "Die Begrenzung ist nicht nach § 507 entfallen" (!a.lifted.established)]

def Claim.capUnitHigher (a : Claim) : Guard := .all [
  a.base capSource, a.liable,
  .check "Der Betrag je Stück oder Einheit ist mindestens so hoch wie der Betrag je Kilogramm" (a.capByUnit ≥ a.capByKg)]

def Claim.capKgHigher (a : Claim) : Guard := .all [
  a.base capSource, a.liable,
  .check "Der Betrag je Kilogramm ist höher als der Betrag je Stück oder Einheit" (a.capByKg > a.capByUnit)]

def Claim.loadUnit (a : Claim) : Guard := .all [
  a.base loadUnitSource,
  .check "Ein Lademittel fasst Frachtstücke zusammen" (a.containers > 0),
  .check "Das Beförderungsdokument gibt die enthaltenen Stücke oder Einheiten an" (a.documentedUnits > 0),
  .check "Gezählt werden die im Dokument angegebenen Stücke und Einheiten" (a.unitsCounted == a.loose + a.documentedUnits)]

def Claim.loadUnitOwn (a : Claim) : Guard := .all [
  a.base loadUnitOwnSource,
  .check "Ein Lademittel fasst Frachtstücke zusammen" (a.containers > 0),
  .check "Das Beförderungsdokument enthält keine solchen Angaben" (a.documentedUnits == 0),
  .check "Das Lademittel zählt als eine Einheit" (a.unitsCounted == a.loose + a.containers)]

def Claim.capWhole (a : Claim) : Guard := .all [
  a.base capWholeSource, a.liable,
  .check "Das Gut besteht aus mehreren Frachtstücken" a.severalPieces,
  .check "Die gesamte Ladung ist entwertet" a.wholeDevalued]

def Claim.capPart (a : Claim) : Guard := .all [
  a.base capPartSource, a.liable,
  .check "Das Gut besteht aus mehreren Frachtstücken" a.severalPieces,
  .check "Nur ein Teil der Ladung ist entwertet" (!a.wholeDevalued)]

def Claim.rate (a : Claim) : Guard := .all [
  a.base rateSource, a.liable,
  .fact "Der Kurs gilt am Tag der Ablieferung oder am vereinbarten Tag" a.rateAtDelivery [rateSource],
  .check "Ein Kurs je Rechnungseinheit liegt vor" (a.szrCents > 0)]

def Claim.rateMethod (a : Claim) : Guard := .all [
  a.base rateMethodSource, a.liable,
  .fact "Der Kurs ist nach der Berechnungsmethode des Internationalen Währungsfonds am betreffenden Tag ermittelt" a.rateImfMethod [rateMethodSource],
  .check "Ein Kurs je Rechnungseinheit liegt vor" (a.szrCents > 0)]

/-- Zu leistende Entschädigung in Cent (ohne Zinsen). Nach § 500 haftet der Verfrachter bei Deckverladung ohne Rücksicht auf Verschulden. -/
def Claim.compensation (a : Claim) : Nat :=
  if !(a.liable.established || a.deckLiability.established) then 0
  else if a.exempt.established && !a.deckLiability.established && !a.lifted.established then 0
  else
    let c := a.shareOfDamage + a.determinationCents
    if a.lifted.established then c else min c a.capCents

def Claim.findings (a : Claim) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "liable" [liabilitySource] "Der Verfrachter haftet für Verlust oder Beschädigung des Gutes von der Übernahme bis zur Ablieferung" a.liable,
   b "exempt-498" [unavoidableSource] "Der Verfrachter ist wegen nicht abwendbarer Umstände von der Haftung befreit" a.exempt498,
   b "exemption-lost" [unseaworthySource] "Die Befreiung scheitert, weil der Verfrachter die Unentdeckbarkeit des Mangels nicht beweist" a.exemptionLost,
   b "apportioned" [apportionSource] "Der Ersatz mindert sich um den Verursachungsbeitrag des Beschädigten" a.apportioned,
   b "peril" [perilSource] "Der Verfrachter ist wegen eines besonderen Umstands von der Haftung befreit" a.perilExempt,
   b "avoidable" [avoidableSource] "Der Verfrachter kann sich nicht auf den Umstand berufen, weil der Schaden abwendbar war" a.avoidableBarred,
   b "presumption" [presumeSource] "Es wird vermutet, dass der Schaden aus dem Umstand entstanden ist" a.presumption,
   b "presumption-barred" [presumeSeaworthySource] "Die Vermutung gilt bei seeuntüchtigem oder ladungsuntüchtigem Schiff nicht" a.presumptionBarred,
   b "climate-barred" [climateSource] "Der Verfrachter kann sich ohne Schutzmaßnahmen nicht auf Nummer 6 berufen" a.climateBarred,
   b "animal-barred" [animalSource] "Der Verfrachter kann sich ohne Maßnahmen nicht auf Nummer 7 berufen" a.animalBarred,
   b "deck" [deckSource] "Der Verfrachter haftet für den Deckverladungsschaden auch ohne Verschulden" a.deckLiability,
   b "deck-presumption" [deckPresumeSource] "Es wird vermutet, dass der Schaden auf der Verladung auf Deck beruht" a.deckPresumption,
   b "staff" [staffSource] "Der Verfrachter vertritt das Verschulden seiner Leute und der Schiffsbesatzung wie eigenes" a.staffAct,
   b "helper" [helperSource] "Der Verfrachter vertritt das Verschulden anderer eingesetzter Personen wie eigenes" a.helperAct,
   b "loss-value" [lossValueSource] "Bei Verlust ist der Wert am Bestimmungsort bei fristgemäßer Ablieferung zu ersetzen" a.lossValue,
   b "damage-value" [damageValueSource] "Bei Beschädigung ist der Wertunterschied bei Ablieferung zu ersetzen" a.damageValue,
   b "cost-presumption" [costPresumptionSource] "Die Kosten der Schadensbehebung entsprechen vermutlich dem Wertunterschied" a.costPresumption,
   b "market-value" [marketValueSource] "Der Wert bestimmt sich nach Marktpreis, sonst gemeinem Wert" a.marketValue,
   b "invoice" [invoiceSource] "Der Kaufpreis samt Beförderungskosten gilt vermutlich als Marktpreis" a.invoicePresumption,
   b "savings" [savingsSource] "Ersparte Zölle, Kosten und Fracht sind abzuziehen" a.savings,
   b "determination" [determinationSource] "Der Verfrachter trägt die Kosten der Schadensfeststellung" a.determination,
   b "cap" [capSource] "Die Entschädigung ist auf 666,67 Rechnungseinheiten je Stück oder 2 je Kilogramm begrenzt" a.capApplies,
   b "cap-unit" [capSource] "Maßgeblich ist der Betrag je Stück oder Einheit" a.capUnitHigher,
   b "cap-kg" [capSource] "Maßgeblich ist der Betrag je Kilogramm" a.capKgHigher,
   b "load-unit" [loadUnitSource] "Gezählt werden die im Beförderungsdokument angegebenen Stücke und Einheiten des Lademittels" a.loadUnit,
   b "load-unit-own" [loadUnitOwnSource] "Das Lademittel zählt als eine Einheit" a.loadUnitOwn,
   b "cap-whole" [capWholeSource] "Berechnungsgrundlage ist die gesamte Ladung" a.capWhole,
   b "cap-part" [capPartSource] "Berechnungsgrundlage ist der entwertete Teil der Ladung" a.capPart,
   b "rate" [rateSource] "Die Rechnungseinheit wird zum Kurs am Tag der Ablieferung in Euro umgerechnet" a.rate,
   b "rate-method" [rateMethodSource] "Der Kurs folgt der Berechnungsmethode des Internationalen Währungsfonds" a.rateMethod,
   b "lifted-wilful" [liftedWilfulSource] "Die Haftungsbefreiungen und -begrenzungen entfallen wegen qualifizierten Verschuldens des Verfrachters" a.liftedWilful,
   b "lifted-deck" [liftedDeckSource] "Die Haftungsbefreiungen und -begrenzungen entfallen wegen vereinbarungswidriger Deckverladung" a.liftedDeck]

/-! ### §§ 506, 508, 509: außervertragliche Ansprüche, Leute und Schiffsbesatzung, ausführender Verfrachter -/

structure Outside where
  subject : String
  atTime : Moment
  claimant : Claimant := .third
  contract : Evidence := .unknown
  nonContract : Evidence := .unknown
  lossDamage : Evidence := .unknown
  deviation : Evidence := .unknown
  /-- Die Vereinbarung ist eine nach § 512 Absatz 2 Nummer 1 zulässige Haftungsfreizeichnung. -/
  nauticalAgreement : Evidence := .unknown
  thirdConsented : Evidence := .unknown
  carrierKnew : Evidence := .unknown
  lostBefore : Evidence := .unknown
  staff : Evidence := .unknown
  crewMember : Evidence := .unknown
  bothResponsible : Evidence := .unknown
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

def Outside.nauticalValid (a : Outside) : Bool := a.deviation == Evidence.yes && a.nauticalAgreement == Evidence.yes

def Outside.nr1 (a : Outside) : Bool := a.deviation == Evidence.yes && !a.nauticalValid
def Outside.nr2 (a : Outside) : Bool := a.thirdConsented != Evidence.yes && a.carrierKnew == Evidence.yes
def Outside.nr3 (a : Outside) : Bool := a.lostBefore == Evidence.yes

def Outside.partyClaim (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies partyClaimSource,
  .fact "Ein Stückgutfrachtvertrag besteht" a.contract [partyClaimSource],
  .fact "Der Anspruch ist außervertraglich" a.nonContract [partyClaimSource],
  .check "Anspruchsteller ist der Befrachter oder der Empfänger" (a.claimant != Claimant.third),
  .fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [partyClaimSource]]

def Outside.thirdDefence (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies thirdSource,
  .fact "Ein Stückgutfrachtvertrag besteht" a.contract [thirdSource],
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
  .fact "Die Einwendung stützt sich auf eine Vereinbarung, die von den Vorschriften des Untertitels zu Lasten des Befrachters abweicht" a.deviation [barredAgreementSource],
  .check "Die Ausnahme für die Freizeichnung nach § 512 Absatz 2 Nummer 1 greift nicht" (!a.nauticalValid)]

def Outside.barredConsent (a : Outside) : Guard := .all [
  a.thirdClaim barredConsentSource,
  .check "Der Dritte hat der Beförderung nicht zugestimmt" (a.thirdConsented != Evidence.yes),
  .fact "Der Verfrachter kannte die fehlende Befugnis oder kannte sie infolge grober Fahrlässigkeit nicht" a.carrierKnew [barredConsentSource]]

def Outside.barredLost (a : Outside) : Guard := .all [
  a.thirdClaim barredLostSource,
  .fact "Das Gut ist vor der Übernahme dem Dritten abhanden gekommen" a.lostBefore [barredLostSource]]

def Outside.nauticalAgreementValid (a : Outside) : Guard := .all [
  a.thirdClaim nauticalAgreementSource,
  .fact "Die Einwendung stützt sich auf eine nach § 512 Absatz 2 Nummer 1 zulässige Vereinbarung zu Lasten des Befrachters" a.deviation [nauticalAgreementSource],
  .fact "Die Vereinbarung betrifft Schiffsführung oder Feuer und Explosion an Bord" a.nauticalAgreement [nauticalAgreementSource]]

def Outside.staffClaim (a : Outside) (source : String) (who : Evidence) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Der Anspruch ist außervertraglich" a.nonContract [source],
  .fact "Der Anspruch betrifft Verlust oder Beschädigung" a.lossDamage [source],
  .fact "Der Anspruch richtet sich gegen die genannte Person" who [source]]

def Outside.staffInvoke (a : Outside) : Guard := .all [
  a.staffClaim staffInvokeSource a.staff,
  .check "Die Person hat weder vorsätzlich noch leichtfertig in Kenntnis der Schadenswahrscheinlichkeit gehandelt" (!a.qualified)]

def Outside.crewInvoke (a : Outside) : Guard := .all [
  a.staffClaim crewInvokeSource a.crewMember,
  .check "Das Mitglied der Schiffsbesatzung hat weder vorsätzlich noch leichtfertig in Kenntnis der Schadenswahrscheinlichkeit gehandelt" (!a.qualified)]

def Outside.invokeBarred (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies invokeBarredSource,
  .fact "Der Anspruch ist außervertraglich" a.nonContract [invokeBarredSource],
  .any [.fact "Der Anspruch richtet sich gegen eine Person aus den Leuten" a.staff [invokeBarredSource],
    .fact "Der Anspruch richtet sich gegen ein Mitglied der Schiffsbesatzung" a.crewMember [invokeBarredSource]],
  .any [.fact "Der Schuldner hat vorsätzlich gehandelt" a.intent [invokeBarredSource],
    .all [.fact "Der Schuldner hat leichtfertig gehandelt" a.reckless [invokeBarredSource],
      .fact "Der Schuldner wusste, dass ein Schaden mit Wahrscheinlichkeit eintritt" a.aware [invokeBarredSource]]]]

def Outside.jointStaff (a : Outside) : Guard := .all [
  sc a.subject a.pinnedVersionApplies jointStaffSource,
  .fact "Der Verfrachter ist für den Verlust oder die Beschädigung verantwortlich" a.carrierLiable [jointStaffSource],
  .any [.fact "Eine Person aus den Leuten ist ebenfalls verantwortlich" a.staff [jointStaffSource],
    .fact "Ein Mitglied der Schiffsbesatzung ist ebenfalls verantwortlich" a.crewMember [jointStaffSource]],
  .fact "Beide sind für denselben Schaden verantwortlich" a.bothResponsible [jointStaffSource]]

def Outside.executingBase (a : Outside) (source : String) : Guard := .all [
  sc a.subject a.pinnedVersionApplies source,
  .fact "Ein Dritter führt die Beförderung ganz oder teilweise aus" a.executing [source]]

def Outside.executingLiable (a : Outside) : Guard := .all [
  a.executingBase executingSource,
  .fact "Der Schaden betrifft Verlust oder Beschädigung während der von ihm ausgeführten Beförderung" a.lossDamage [executingSource]]

def Outside.extensionBinds (a : Outside) : Guard := .all [
  a.executingBase extensionSource,
  .fact "Die Vereinbarung mit Befrachter oder Empfänger erweitert die Haftung des Verfrachters" a.extendsLiability [extensionSource],
  .fact "Der ausführende Verfrachter hat in Textform zugestimmt" a.textConsent [extensionSource]]

def Outside.defences (a : Outside) : Guard := .all [
  a.executingBase defencesSource,
  .fact "Die Einwendung steht dem Verfrachter aus dem Stückgutfrachtvertrag zu" a.contract [defencesSource]]

def Outside.joint (a : Outside) : Guard := .all [
  a.executingBase jointSource,
  .fact "Der Verfrachter haftet" a.carrierLiable [jointSource],
  .fact "Der Schaden betrifft Verlust oder Beschädigung" a.lossDamage [jointSource]]

def Outside.executingStaff (a : Outside) : Guard := .all [
  a.executingBase executingStaffSource,
  .any [.fact "Der Anspruch richtet sich gegen Leute des ausführenden Verfrachters" a.staff [executingStaffSource],
    .fact "Der Anspruch richtet sich gegen ein Mitglied der Schiffsbesatzung des ausführenden Verfrachters" a.crewMember [executingStaffSource]],
  .check "Die Person hat weder vorsätzlich noch leichtfertig in Kenntnis der Schadenswahrscheinlichkeit gehandelt" (!a.qualified)]

def Outside.findings (a : Outside) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "party-claim" [partyClaimSource] "Die Haftungsbefreiungen gelten auch gegenüber außervertraglichen Ansprüchen von Befrachter und Empfänger" a.partyClaim,
   b "third" [thirdSource] "Der Verfrachter kann gegenüber dem Dritten die Einwendungen geltend machen" a.thirdDefence,
   b "barred-agreement" [barredAgreementSource] "Die Einwendung ist ausgeschlossen, weil sie auf einer Vereinbarung zu Lasten des Befrachters beruht" a.barredAgreement,
   b "barred-consent" [barredConsentSource] "Die Einwendung ist ausgeschlossen, weil der Dritte nicht zugestimmt hat" a.barredConsent,
   b "barred-lost" [barredLostSource] "Die Einwendung ist ausgeschlossen, weil das Gut dem Dritten abhanden gekommen war" a.barredLost,
   b "nautical-agreement" [nauticalAgreementSource] "Die Freizeichnung für Schiffsführung und Feuer bleibt auch gegenüber dem Dritten wirksam" a.nauticalAgreementValid,
   b "staff-invoke" [staffInvokeSource] "Die Leute können sich auf die Haftungsbefreiungen berufen" a.staffInvoke,
   b "crew-invoke" [crewInvokeSource] "Das Mitglied der Schiffsbesatzung kann sich auf die Haftungsbefreiungen berufen" a.crewInvoke,
   b "invoke-barred" [invokeBarredSource] "Die Berufung auf die Haftungsbefreiungen ist wegen qualifizierten Verschuldens ausgeschlossen" a.invokeBarred,
   b "joint-staff" [jointStaffSource] "Verfrachter und Leute oder Besatzungsmitglied haften als Gesamtschuldner" a.jointStaff,
   b "executing" [executingSource] "Der ausführende Verfrachter haftet, als wäre er der Verfrachter" a.executingLiable,
   b "extension" [extensionSource] "Die erweiterte Haftung wirkt gegen den ausführenden Verfrachter" a.extensionBinds,
   b "defences" [defencesSource] "Der ausführende Verfrachter kann die Einwendungen des Verfrachters geltend machen" a.defences,
   b "joint" [jointSource] "Verfrachter und ausführender Verfrachter haften als Gesamtschuldner" a.joint,
   b "executing-staff" [executingStaffSource] "Leute und Besatzung des ausführenden Verfrachters können sich auf § 508 berufen" a.executingStaff]

/-! ### § 510: Schadensanzeige -/

inductive Notifier where
  | shipper | receiver | other
  deriving BEq, DecidableEq, Repr

/-- Anzeigetage zählen ab Ablieferung; 0 ist die Anzeige bei Ablieferung. -/
structure Notice where
  subject : String
  atTime : Moment
  present : Evidence := .unknown
  visible : Evidence := .unknown
  notifier : Notifier := .receiver
  toCarrier : Evidence := .unknown
  toDeliverer : Evidence := .unknown
  sentDay : Option Nat := none
  receivedDay : Option Nat := none
  clear : Evidence := .unknown
  textForm : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Anzeige binnen `limit` Tagen, hinreichend deutlich, in Textform (Absatz 3 Satz 1) und an den Verfrachter
(bei Ablieferung genügt auch der Ablieferende, Absatz 4). -/
def Notice.timely (a : Notice) (limit : Nat) : Bool :=
  match a.sentDay with
  | none => false
  | some d =>
    d ≤ limit && a.clear == Evidence.yes && a.textForm == Evidence.yes &&
      (a.toCarrier == Evidence.yes || (d == 0 && a.toDeliverer == Evidence.yes))

def Notice.partyOk (a : Notice) : Bool := a.notifier != Notifier.other

def Notice.visibleUnnoticed (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies visibleSource,
  .fact "Verlust oder Beschädigung liegt vor" a.present [visibleSource],
  .fact "Verlust oder Beschädigung ist äußerlich erkennbar" a.visible [visibleSource],
  .check "Anzeigen können Empfänger oder Befrachter" a.partyOk,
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
  .check "Anzeigen können Empfänger oder Befrachter" a.partyOk,
  .check "Verlust oder Beschädigung ist nicht innerhalb von drei Tagen nach Ablieferung wirksam angezeigt" (!a.timely 3)]

def Notice.formRequired (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies textFormSource,
  .check "Eine Schadensanzeige ist erstattet" a.sentDay.isSome,
  .fact "Die Anzeige ist in Textform erstattet" a.textForm [textFormSource]]

def Notice.limit (a : Notice) : Nat := if a.visible == Evidence.yes then 0 else 3

def Notice.dispatchSuffices (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies dispatchSource,
  .check "Die Anzeige ist rechtzeitig abgesandt" (a.timely a.limit),
  .check "Der Zugang liegt nach Fristablauf" (a.receivedDay.any (· > a.limit))]

def Notice.delivererSuffices (a : Notice) : Guard := .all [
  sc a.subject a.pinnedVersionApplies delivererSource,
  .check "Die Anzeige wird bei Ablieferung erstattet" (a.sentDay == some 0),
  .fact "Die Anzeige geht an denjenigen, der das Gut abliefert" a.toDeliverer [delivererSource],
  .check "Die Anzeige ist hinreichend deutlich und in Textform" (a.clear == Evidence.yes && a.textForm == Evidence.yes)]

def Notice.findings (a : Notice) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "visible" [visibleSource] "Es wird vermutet, dass das Gut vollständig und unbeschädigt abgeliefert wurde" a.visibleUnnoticed,
   b "unclear" [clearSource] "Die Anzeige genügt nicht, weil sie nicht hinreichend deutlich ist" a.unclear,
   b "hidden" [hiddenSource] "Es wird vermutet, dass das Gut vollständig und unbeschädigt abgeliefert wurde, weil die Anzeige nach Ablauf von drei Tagen fehlt" a.hiddenUnnoticed,
   b "form" [textFormSource] "Die Schadensanzeige ist in Textform erstattet" a.formRequired,
   b "dispatch" [dispatchSource] "Die rechtzeitige Absendung wahrt die Frist" a.dispatchSuffices,
   b "deliverer" [delivererSource] "Die Anzeige gegenüber dem Ablieferenden genügt" a.delivererSuffices]

/-! ### § 511: Verlustvermutung -/

/-- Fristen sind Tage ab Übernahme zur Beförderung. -/
structure Delivery where
  subject : String
  atTime : Moment
  /-- Vereinbarte Lieferfrist in Tagen; ohne Vereinbarung gilt nur der Mindestzeitraum. -/
  agreedDays : Option Nat := none
  crossBorder : Bool := false
  daysSinceTakeover : Nat := 0
  deliveredDay : Option Nat := none
  retention : Evidence := .unknown
  haverieLien : Evidence := .unknown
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

/-- Zweifaches der vereinbarten Lieferfrist, mindestens 30 Tage, grenzüberschreitend 60 Tage. -/
def Delivery.lossDeadline (a : Delivery) : Nat :=
  max (2 * a.agreedDays.getD 0) (if a.crossBorder then 60 else 30)

def Delivery.exceeded (a : Delivery) : Bool :=
  a.daysSinceTakeover > a.lossDeadline && a.deliveredDay.all (· > a.lossDeadline)

def Delivery.barredByLien (a : Delivery) : Bool :=
  a.retention == Evidence.yes || a.haverieLien == Evidence.yes

def Delivery.lost (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lossPresumptionSource,
  .check "Das Gut ist nicht innerhalb des Zeitraums abgeliefert" a.exceeded,
  .check "Der Verfrachter braucht das Gut nicht wegen Zurückbehaltungs- oder Pfandrecht zurückzuhalten" (!a.barredByLien)]

def Delivery.lostException (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies lossExceptionSource,
  .check "Das Gut ist nicht innerhalb des Zeitraums abgeliefert" a.exceeded,
  .check "Das Gut braucht wegen eines Zurückbehaltungsrechts, Pfandrechts oder Havereipfandrechts nicht abgeliefert zu werden" a.barredByLien]

def Delivery.noticeRight (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies noticeRightSource,
  .fact "Der Anspruchsberechtigte hat Entschädigung für den Verlust erhalten" a.compensationReceived [noticeRightSource],
  .fact "Er hat bei Empfang die unverzügliche Benachrichtigung verlangt" a.noticeDemanded [noticeRightSource]]

def Delivery.demandedInTime (a : Delivery) : Bool :=
  a.deliveryDemanded == Evidence.yes && a.demandDay.noLaterThan a.noticeDay.monthLater

def Delivery.redelivery (a : Delivery) : Guard := .all [
  sc a.subject a.pinnedVersionApplies redeliverySource,
  .fact "Der Anspruchsberechtigte hat Benachrichtigung verlangt" a.noticeDemanded [redeliverySource],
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
  [b "lost" [lossPresumptionSource] "Der Anspruchsberechtigte kann das Gut als verloren betrachten" a.lost,
   b "lost-exception" [lossExceptionSource] "Die Verlustvermutung gilt nicht, weil ein Zurückbehaltungs- oder Pfandrecht die Ablieferung hindert" a.lostException,
   b "notice-right" [noticeRightSource] "Der Anspruchsberechtigte kann die Benachrichtigung bei Wiederauffinden verlangen" a.noticeRight,
   b "redelivery" [redeliverySource] "Das Gut ist Zug um Zug gegen Erstattung abzüglich der Kosten abzuliefern" a.redelivery,
   b "free-disposal" [freeDisposalSource] "Der Verfrachter kann über das Gut frei verfügen" a.freeDisposal]

/-! ### § 512: Abweichende Vereinbarungen -/

inductive Term where
  | nauticalFault | higherCap | other
  deriving BEq, DecidableEq, Repr

/-- Betragsgrenzen in Hundertsteln einer Rechnungseinheit: 666,67 je Stück oder Einheit, 2 je Kilogramm. -/
structure Deviation where
  subject : String
  atTime : Moment
  term : Term := .other
  negotiated : Evidence := .unknown
  standardTerms : Evidence := .unknown
  nauticalOrFire : Evidence := .unknown
  cargoInterest : Evidence := .unknown
  agreedUnitHundredths : Nat := 66667
  agreedKgHundredths : Nat := 200
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Deviation.negotiatedValid (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies negotiatedSource,
  .fact "Die Abweichung ist im Einzelnen ausgehandelt, auch wenn sie für gleichartige Verträge getroffen ist" a.negotiated [negotiatedSource]]

def Deviation.nauticalTerm (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies nauticalTermSource,
  .fact "Die Abweichung steht in vorformulierten Vertragsbedingungen" a.standardTerms [nauticalTermSource],
  .check "Die Bedingung schließt das Vertretenmüssen für Schiffsführung oder Feuer und Explosion aus" (a.term == Term.nauticalFault),
  .fact "Der Schaden ist durch Führung oder Bedienung des Schiffes oder durch Feuer oder Explosion an Bord entstanden" a.nauticalOrFire [nauticalTermSource],
  .check "Es geht nicht um Maßnahmen überwiegend im Interesse der Ladung" (a.cargoInterest != Evidence.yes)]

def Deviation.higherCap (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies higherCapSource,
  .fact "Die Abweichung steht in vorformulierten Vertragsbedingungen" a.standardTerms [higherCapSource],
  .check "Die Bedingung begrenzt die Haftung auf höhere Beträge" (a.term == Term.higherCap),
  .check "Beide Beträge liegen über den Beträgen des § 504"
    (a.agreedUnitHundredths > 66667 && a.agreedKgHundredths > 200)]

def Deviation.voidTerm (a : Deviation) : Guard := .all [
  sc a.subject a.pinnedVersionApplies negotiatedSource,
  .fact "Die Abweichung steht in vorformulierten Vertragsbedingungen" a.standardTerms [negotiatedSource],
  .check "Die Abweichung ist nicht im Einzelnen ausgehandelt" (a.negotiated != Evidence.yes),
  .check "Die Bedingung fällt nicht unter § 512 Absatz 2 Nummer 1 oder 2"
    (!(a.nauticalTerm.established || a.higherCap.established))]

def Deviation.findings (a : Deviation) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "negotiated" [negotiatedSource] "Die Abweichung ist durch im Einzelnen ausgehandelte Vereinbarung wirksam" a.negotiatedValid,
   b "void" [negotiatedSource] "Die Abweichung in vorformulierten Bedingungen ist unwirksam" a.voidTerm,
   b "nautical" [nauticalTermSource] "Die Freizeichnung für Schiffsführung und Feuer ist auch in vorformulierten Bedingungen wirksam" a.nauticalTerm,
   b "higher-cap" [higherCapSource] "Eine höhere Haftungsgrenze ist auch in vorformulierten Bedingungen wirksam" a.higherCap]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def liens : Liens :=
  { subject := "Pfandrechte am Seegut", atTime := evaluation, sameGoods := .yes,
    bases := [.s495, .s440], pinnedVersionApplies := .yes }

def claim : Claim :=
  { subject := "Maschinenteile gehen verloren", atTime := evaluation, kind := .loss, contract := .yes, inCustody := .yes,
    lossOrDamage := .yes, marketPrice := some 50000, valueUsed := 50000, claimed := 50000, determinationCents := 1500,
    loose := 1, unitsCounted := 1, wholeKg := 100, szrCents := 120, rateAtDelivery := .yes, rateImfMethod := .yes,
    pinnedVersionApplies := .yes }

def damaged : Claim :=
  { claim with
    subject := "Beschädigte Maschinenteile", kind := .damage, damagedValue := 20000, claimed := 30000, repairCosts := 30000,
    determinationCents := 0 }

def deckClaim : Claim :=
  { claim with
    subject := "Deckverladung ohne Zustimmung", deckLoaded := .yes, deckConsent := .no, deckCaused := .yes }

def outside : Outside :=
  { subject := "Dritter fordert Ersatz", atTime := evaluation, claimant := .third, contract := .yes, nonContract := .yes,
    lossDamage := .yes, thirdConsented := .yes, carrierKnew := .no, lostBefore := .no, pinnedVersionApplies := .yes }

def staffOutside : Outside :=
  { outside with subject := "Matrose wird in Anspruch genommen", staff := .yes, crewMember := .no, intent := .no, reckless := .no, aware := .no }

def crewOutside : Outside :=
  { outside with subject := "Kapitän wird in Anspruch genommen", staff := .no, crewMember := .yes, intent := .no, reckless := .no, aware := .no }

def executing : Outside :=
  { outside with
    subject := "Unterverfrachter befördert", executing := .yes, carrierLiable := .yes, extendsLiability := .yes,
    textConsent := .yes }

def notice : Notice :=
  { subject := "Anzeige eines Kratzers", atTime := evaluation, present := .yes, visible := .yes, notifier := .receiver,
    toCarrier := .yes, sentDay := some 0, receivedDay := some 0, clear := .yes, textForm := .yes, pinnedVersionApplies := .yes }

def delivery : Delivery :=
  { subject := "Stückgut bleibt aus", atTime := evaluation, agreedDays := some 20, daysSinceTakeover := 41,
    compensationReceived := .yes, noticeDemanded := .yes, compensation := 120000, includedCosts := 8000,
    pinnedVersionApplies := .yes }

def recovered : Delivery :=
  { delivery with
    subject := "Wiederaufgefundenes Gut", found := .yes, notified := .yes, noticeDay := ⟨2026, 11, 20⟩,
    deliveryDemanded := .yes, demandDay := ⟨2026, 12, 18⟩, refund := 112000 }

def deviation : Deviation :=
  { subject := "Haftungsklausel im Stückgutfrachtvertrag", atTime := evaluation, pinnedVersionApplies := .yes }

theorem liens_follow_the_listed_bases_only :
    liens.rank.established ∧ liens.counted = 2 ∧
    !({ liens with bases := [.s495] } : Liens).rank.established ∧
    !({ liens with bases := [.s495, .other] } : Liens).rank.established ∧
    !({ liens with sameGoods := .no } : Liens).rank.established ∧
    ({ liens with bases := [.s397, .s464, .s475b] } : Liens).rank.established := by
  decide +kernel

theorem liability_exemptions_perils_and_deck_loading_follow_the_statute :
    claim.liable.established ∧ !({ claim with inCustody := .no } : Claim).liable.established ∧
    !({ claim with lossOrDamage := .no } : Claim).liable.established ∧
    ({ claim with unavoidable := .yes } : Claim).exempt498.established ∧
    ({ claim with unavoidable := .yes } : Claim).compensation = 0 ∧
    !({ claim with unavoidable := .no } : Claim).exempt498.established ∧
    !({ claim with unavoidable := .yes, unseaworthy := .yes, probableCause := .yes } : Claim).exempt498.established ∧
    ({ claim with unavoidable := .yes, unseaworthy := .yes, probableCause := .yes } : Claim).exemptionLost.established ∧
    ({ claim with unavoidable := .yes, unseaworthy := .yes, probableCause := .yes, notDiscoverable := .yes } : Claim).exempt498.established ∧
    !({ claim with unseaworthy := .yes, probableCause := .no } : Claim).exemptionLost.established ∧
    ({ claim with perils := [1] } : Claim).perilExempt.established ∧
    !({ claim with perils := [10] } : Claim).perilExempt.established ∧
    ({ claim with perils := [1], avoidable := .yes } : Claim).avoidableBarred.established ∧
    !({ claim with perils := [1], avoidable := .yes } : Claim).perilExempt.established ∧
    ({ claim with perils := [6], protectionDuty := .yes, measuresTaken := .no } : Claim).climateBarred.established ∧
    ({ claim with perils := [6], protectionDuty := .yes, measuresTaken := .yes } : Claim).perilExempt.established ∧
    !({ claim with perils := [6], protectionDuty := .yes, measuresTaken := .no } : Claim).perilExempt.established ∧
    ({ claim with perils := [7], measuresTaken := .no } : Claim).animalBarred.established ∧
    !({ claim with perils := [7], measuresTaken := .no } : Claim).perilExempt.established ∧
    !({ claim with perils := [7], measuresTaken := .yes } : Claim).animalBarred.established ∧
    ({ claim with couldArise := [4] } : Claim).presumption.established ∧
    ({ claim with couldArise := [4] } : Claim).perilExempt.established ∧
    ({ claim with couldArise := [4], unseaworthy := .yes } : Claim).presumptionBarred.established ∧
    !({ claim with couldArise := [4], unseaworthy := .yes } : Claim).presumption.established ∧
    !({ claim with couldArise := [4], unseaworthy := .yes } : Claim).perilExempt.established ∧
    deckClaim.deckLiability.established ∧ deckClaim.deckPresumption.established ∧
    ({ deckClaim with unavoidable := .yes } : Claim).compensation = 51500 ∧
    !({ deckClaim with deckConsent := .yes } : Claim).deckLiability.established ∧
    !({ deckClaim with deckLoaded := .no } : Claim).deckPresumption.established ∧
    !({ deckClaim with deckCaused := .no } : Claim).deckPresumption.established ∧
    ({ claim with contributed := .yes, contributionPct := 30 } : Claim).apportioned.established ∧
    ({ claim with contributed := .yes, contributionPct := 30 } : Claim).compensation = 36500 ∧
    !claim.apportioned.established := by
  decide +kernel

theorem values_savings_and_the_persons_for_whom_the_carrier_answers :
    claim.goodsValue = 50000 ∧ claim.lossValue.established ∧ claim.marketValue.established ∧
    ({ claim with marketPrice := none, commonValue := 48000 } : Claim).goodsValue = 48000 ∧
    ({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, valueUsed := 52000 } : Claim).invoicePresumption.established ∧
    !({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, valueUsed := 30000 } : Claim).marketValue.established ∧
    !claim.invoicePresumption.established ∧
    damaged.damage0 = 30000 ∧ damaged.damageValue.established ∧ damaged.costPresumption.established ∧
    !({ damaged with repairCosts := 12000 } : Claim).costPresumption.established ∧
    !({ damaged with claimed := 29000 } : Claim).damageValue.established ∧
    ({ claim with lostPercent := 40, claimed := 20000 } : Claim).lossValue.established ∧
    ({ claim with savedCosts := 2000, savedFreight := 3000, claimed := 45000 } : Claim).savings.established ∧
    ({ claim with savedCosts := 2000, savedFreight := 3000, claimed := 45000 } : Claim).lossValue.established ∧
    !({ claim with savedCosts := 2000, savedFreight := 3000 } : Claim).savings.established ∧
    !claim.savings.established ∧
    ({ damaged with savedCosts := 2000, savedFreight := 3000, claimed := 28000 } : Claim).savings.established ∧
    claim.determination.established ∧ !({ claim with determinationCents := 0 } : Claim).determination.established ∧
    claim.compensation = 51500 ∧
    ({ claim with actor := .staff, fault := .yes } : Claim).staffAct.established ∧
    ({ claim with actor := .crew, fault := .yes } : Claim).staffAct.established ∧
    !({ claim with actor := .crew, fault := .no } : Claim).staffAct.established ∧
    !({ claim with actor := .other, fault := .yes } : Claim).staffAct.established ∧
    ({ claim with actor := .other, usedForCarriage := .yes, fault := .yes } : Claim).helperAct.established ∧
    !({ claim with actor := .other, usedForCarriage := .no, fault := .yes } : Claim).helperAct.established ∧
    !({ claim with actor := .stranger, usedForCarriage := .yes, fault := .yes } : Claim).helperAct.established := by
  decide +kernel

theorem the_cap_is_the_higher_of_666_67_per_unit_and_2_per_kilogram_and_falls_away_on_qualified_fault :
    claim.capByUnit = 80000 ∧ claim.capByKg = 24000 ∧ claim.capCents = 80000 ∧
    claim.capUnitHigher.established ∧ !claim.capKgHigher.established ∧ !claim.capApplies.established ∧
    ({ claim with wholeKg := 500 } : Claim).capByKg = 120000 ∧
    ({ claim with wholeKg := 500 } : Claim).capKgHigher.established ∧
    !({ claim with wholeKg := 500 } : Claim).capUnitHigher.established ∧
    ({ claim with marketPrice := some 200000 } : Claim).capApplies.established ∧
    ({ claim with marketPrice := some 200000 } : Claim).compensation = 80000 ∧
    ({ claim with marketPrice := some 200000, wholeKg := 500 } : Claim).compensation = 120000 ∧
    ({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).liftedWilful.established ∧
    !({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).capApplies.established ∧
    ({ claim with marketPrice := some 200000, intent := .yes, actor := .carrier } : Claim).compensation = 201500 ∧
    !({ claim with reckless := .yes, actor := .carrier } : Claim).liftedWilful.established ∧
    ({ claim with reckless := .yes, aware := .yes, actor := .carrier } : Claim).liftedWilful.established ∧
    !({ claim with reckless := .yes, aware := .yes, actor := .staff } : Claim).liftedWilful.established ∧
    ({ claim with agreedUnderDeck := .yes, deckLoaded := .yes, deckCaused := .yes } : Claim).liftedDeck.established ∧
    !({ claim with agreedUnderDeck := .no, deckLoaded := .yes, deckCaused := .yes } : Claim).liftedDeck.established ∧
    ({ claim with containers := 2, loose := 0, documentedUnits := 12, unitsCounted := 12 } : Claim).loadUnit.established ∧
    ({ claim with containers := 2, loose := 0, documentedUnits := 12, unitsCounted := 12 } : Claim).capByUnit = 960004 ∧
    !({ claim with containers := 2, loose := 0, documentedUnits := 12, unitsCounted := 2 } : Claim).loadUnit.established ∧
    ({ claim with containers := 2, loose := 0, documentedUnits := 0, unitsCounted := 2 } : Claim).loadUnitOwn.established ∧
    ({ claim with containers := 2, loose := 0, documentedUnits := 0, unitsCounted := 2 } : Claim).capByUnit = 160000 ∧
    !({ claim with containers := 2, loose := 0, documentedUnits := 5, unitsCounted := 2 } : Claim).loadUnitOwn.established ∧
    ({ claim with severalPieces := true, wholeDevalued := false, devaluedUnits := 1, devaluedKg := 20, loose := 3 } : Claim).capPart.established ∧
    ({ claim with severalPieces := true, wholeDevalued := false, devaluedUnits := 1, devaluedKg := 20, loose := 3 } : Claim).baseUnits = 1 ∧
    !({ claim with severalPieces := true, wholeDevalued := false, devaluedUnits := 1, devaluedKg := 20, loose := 3 } : Claim).capWhole.established ∧
    ({ claim with severalPieces := true, wholeDevalued := true, loose := 3 } : Claim).capWhole.established ∧
    ({ claim with severalPieces := true, wholeDevalued := true, loose := 3 } : Claim).baseUnits = 3 ∧
    !claim.capWhole.established ∧
    claim.rate.established ∧ !({ claim with szrCents := 0 } : Claim).rate.established ∧
    !({ claim with rateAtDelivery := .no } : Claim).rate.established ∧
    claim.rateMethod.established ∧ !({ claim with rateImfMethod := .no } : Claim).rateMethod.established := by
  decide +kernel

theorem outside_claims_staff_crew_and_executing_carrier_follow_the_statute :
    outside.thirdDefence.established ∧
    ({ outside with claimant := .sender } : Outside).partyClaim.established ∧
    !outside.partyClaim.established ∧
    ({ outside with deviation := .yes } : Outside).barredAgreement.established ∧
    !({ outside with deviation := .yes } : Outside).thirdDefence.established ∧
    ({ outside with deviation := .yes, nauticalAgreement := .yes } : Outside).nauticalAgreementValid.established ∧
    ({ outside with deviation := .yes, nauticalAgreement := .yes } : Outside).thirdDefence.established ∧
    !({ outside with deviation := .yes, nauticalAgreement := .yes } : Outside).barredAgreement.established ∧
    !({ outside with deviation := .yes, nauticalAgreement := .no } : Outside).nauticalAgreementValid.established ∧
    ({ outside with thirdConsented := .no, carrierKnew := .yes } : Outside).barredConsent.established ∧
    !({ outside with thirdConsented := .no, carrierKnew := .no } : Outside).barredConsent.established ∧
    ({ outside with lostBefore := .yes } : Outside).barredLost.established ∧
    !({ outside with lostBefore := .yes } : Outside).thirdDefence.established ∧
    staffOutside.staffInvoke.established ∧ !staffOutside.invokeBarred.established ∧
    crewOutside.crewInvoke.established ∧ !crewOutside.staffInvoke.established ∧
    ({ staffOutside with reckless := .yes, aware := .yes } : Outside).invokeBarred.established ∧
    !({ staffOutside with reckless := .yes, aware := .yes } : Outside).staffInvoke.established ∧
    !({ staffOutside with reckless := .yes, aware := .no } : Outside).invokeBarred.established ∧
    ({ crewOutside with intent := .yes } : Outside).invokeBarred.established ∧
    !({ crewOutside with intent := .yes } : Outside).crewInvoke.established ∧
    ({ staffOutside with carrierLiable := .yes, bothResponsible := .yes } : Outside).jointStaff.established ∧
    !({ staffOutside with carrierLiable := .yes, bothResponsible := .no } : Outside).jointStaff.established ∧
    executing.executingLiable.established ∧ executing.extensionBinds.established ∧ executing.defences.established ∧
    executing.joint.established ∧
    !({ executing with textConsent := .no } : Outside).extensionBinds.established ∧
    ({ executing with crewMember := .yes, staff := .no, intent := .no, reckless := .no } : Outside).executingStaff.established ∧
    !({ executing with crewMember := .yes, intent := .yes } : Outside).executingStaff.established ∧
    !({ executing with executing := .no } : Outside).executingLiable.established := by
  decide +kernel

theorem damage_notices_need_text_form_and_follow_the_three_day_deadline :
    notice.delivererSuffices.established = false ∧
    ({ notice with toCarrier := .no, toDeliverer := .yes } : Notice).delivererSuffices.established ∧
    !({ notice with toCarrier := .no, toDeliverer := .yes, textForm := .no } : Notice).delivererSuffices.established ∧
    !notice.visibleUnnoticed.established ∧
    ({ notice with sentDay := none } : Notice).visibleUnnoticed.established ∧
    ({ notice with textForm := .no } : Notice).visibleUnnoticed.established ∧
    ({ notice with textForm := .no } : Notice).formRequired.established = false ∧
    notice.formRequired.established ∧
    ({ notice with clear := .no } : Notice).unclear.established ∧
    ({ notice with clear := .no } : Notice).visibleUnnoticed.established ∧
    !notice.unclear.established ∧
    ({ notice with visible := .no, sentDay := some 3, receivedDay := some 3 } : Notice).hiddenUnnoticed.established = false ∧
    ({ notice with visible := .no, sentDay := some 4, receivedDay := some 4 } : Notice).hiddenUnnoticed.established ∧
    ({ notice with visible := .no, sentDay := some 2, receivedDay := some 5 } : Notice).dispatchSuffices.established ∧
    !({ notice with visible := .no, sentDay := some 2, receivedDay := some 3 } : Notice).dispatchSuffices.established ∧
    !({ notice with visible := .no, sentDay := some 4, receivedDay := some 5 } : Notice).dispatchSuffices.established ∧
    ({ notice with visible := .no, sentDay := some 2, receivedDay := some 5, textForm := .no } : Notice).hiddenUnnoticed.established ∧
    !({ notice with notifier := .other, visible := .no, sentDay := none } : Notice).hiddenUnnoticed.established ∧
    ({ notice with notifier := .shipper, sentDay := none } : Notice).visibleUnnoticed.established := by
  decide +kernel

theorem goods_may_be_treated_as_lost_after_twice_the_agreed_period_or_30_and_60_days_and_deviations_need_negotiation :
    delivery.lossDeadline = 40 ∧ delivery.lost.established ∧
    !({ delivery with daysSinceTakeover := 40 } : Delivery).lost.established ∧
    ({ delivery with agreedDays := some 10, daysSinceTakeover := 31 } : Delivery).lost.established ∧
    !({ delivery with agreedDays := none, daysSinceTakeover := 30 } : Delivery).lost.established ∧
    ({ delivery with agreedDays := none, daysSinceTakeover := 31 } : Delivery).lost.established ∧
    ({ delivery with agreedDays := none, crossBorder := true, daysSinceTakeover := 60 } : Delivery).lost.established = false ∧
    ({ delivery with agreedDays := none, crossBorder := true, daysSinceTakeover := 61 } : Delivery).lost.established ∧
    !({ delivery with deliveredDay := some 12 } : Delivery).lost.established ∧
    ({ delivery with retention := .yes } : Delivery).lostException.established ∧
    !({ delivery with retention := .yes } : Delivery).lost.established ∧
    ({ delivery with haverieLien := .yes } : Delivery).lostException.established ∧
    !delivery.lostException.established ∧
    delivery.noticeRight.established ∧ !({ delivery with noticeDemanded := .no } : Delivery).noticeRight.established ∧
    recovered.redelivery.established ∧ !recovered.freeDisposal.established ∧
    !({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).redelivery.established ∧
    ({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).freeDisposal.established ∧
    !({ recovered with refund := 120000 } : Delivery).redelivery.established ∧
    ({ recovered with noticeDemanded := .no, notified := .no } : Delivery).freeDisposal.established ∧
    ({ deviation with negotiated := .yes } : Deviation).negotiatedValid.established ∧
    !deviation.negotiatedValid.established ∧
    ({ deviation with standardTerms := .yes } : Deviation).voidTerm.established ∧
    !({ deviation with standardTerms := .yes, negotiated := .yes } : Deviation).voidTerm.established ∧
    ({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .yes, cargoInterest := .no } : Deviation).nauticalTerm.established ∧
    !({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .yes, cargoInterest := .no } : Deviation).voidTerm.established ∧
    !({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .yes, cargoInterest := .yes } : Deviation).nauticalTerm.established ∧
    !({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .no, cargoInterest := .no } : Deviation).nauticalTerm.established ∧
    ({ deviation with standardTerms := .yes, term := .higherCap, agreedUnitHundredths := 100000, agreedKgHundredths := 300 } : Deviation).higherCap.established ∧
    !({ deviation with standardTerms := .yes, term := .higherCap, agreedUnitHundredths := 100000, agreedKgHundredths := 200 } : Deviation).higherCap.established ∧
    !({ deviation with standardTerms := .no, term := .higherCap, agreedUnitHundredths := 100000, agreedKgHundredths := 300 } : Deviation).higherCap.established := by
  decide +kernel

private def mk (id description : String) (a : Moment) (fs : List (Branch String)) : PackageCase :=
  ⟨"hgb-sea-carrier-liability-" ++ id, description, fs, a.tick?, [],
    ["Tatsachen, Verursachung, Sorgfalt, Vorsatz und Leichtfertigkeit werden als Belege oder Eingaben übernommen; Beträge sind Cent, der Kurs je Sonderziehungsrecht ist eine Eingabe."]⟩

def cases : List PackageCase := [
  mk "liens" "Ein Pfandrecht des Verfrachters und ein Pfandrecht des Bergers an demselben Gut: der Rang folgt § 442."
    evaluation liens.findings,
  mk "liens-single" "Nur ein Pfandrecht besteht am Gut; ein Rangverhältnis entsteht nicht."
    evaluation ({ liens with bases := [.s495] } : Liens).findings,
  mk "liens-other" "Ein weiteres Pfandrecht beruht auf einer nicht genannten Vorschrift."
    evaluation ({ liens with bases := [.s495, .other] } : Liens).findings,
  mk "claim-loss" "Maschinenteile gehen verloren; der Verfrachter ersetzt den Wert und die Feststellungskosten."
    evaluation claim.findings,
  mk "claim-not-in-custody" "Das Gut war nicht in der Obhut des Verfrachters; die Haftung entfällt."
    evaluation ({ claim with inCustody := .no } : Claim).findings,
  mk "claim-unavoidable" "Der Schaden war auch bei der Sorgfalt eines ordentlichen Verfrachters nicht abzuwenden; der Verfrachter ist befreit."
    evaluation ({ claim with unavoidable := .yes } : Claim).findings,
  mk "claim-unseaworthy" "Das Schiff war seeuntüchtig und der Mangel ist wahrscheinlich ursächlich; der Verfrachter beweist die Unentdeckbarkeit nicht."
    evaluation ({ claim with unavoidable := .yes, unseaworthy := .yes, probableCause := .yes } : Claim).findings,
  mk "claim-unseaworthy-proved" "Das Schiff war seeuntüchtig, der Verfrachter beweist aber, dass der Mangel nicht zu entdecken war."
    evaluation ({ claim with unavoidable := .yes, unseaworthy := .yes, probableCause := .yes, notDiscoverable := .yes } : Claim).findings,
  mk "claim-contribution" "Der Befrachter hat zu 30 Prozent zum Schaden beigetragen."
    evaluation ({ claim with contributed := .yes, contributionPct := 30 } : Claim).findings,
  mk "claim-peril" "Der Schaden beruht auf Gefahren der See; der Verfrachter haftet nicht."
    evaluation ({ claim with perils := [1] } : Claim).findings,
  mk "claim-peril-avoidable" "Der Seeschaden hätte durch die Sorgfalt eines ordentlichen Verfrachters abgewendet werden können; keine Befreiung."
    evaluation ({ claim with perils := [1], avoidable := .yes } : Claim).findings,
  mk "claim-presumption" "Der Schaden konnte aus der Beschaffenheit des Gutes entstehen; die Entstehung daraus wird vermutet."
    evaluation ({ claim with couldArise := [6] } : Claim).findings,
  mk "claim-presumption-unseaworthy" "Bei seeuntüchtigem Schiff gilt die Vermutung der besonderen Schadensursache nicht."
    evaluation ({ claim with couldArise := [6], unseaworthy := .yes } : Claim).findings,
  mk "claim-climate" "Ein Kühltransport ohne Schutzmaßnahmen: der Verfrachter kann sich nicht auf die Beschaffenheit des Gutes berufen."
    evaluation ({ claim with perils := [6], protectionDuty := .yes, measuresTaken := .no } : Claim).findings,
  mk "claim-climate-measures" "Der Verfrachter hat alle Maßnahmen getroffen; die Beschaffenheit des Gutes befreit."
    evaluation ({ claim with perils := [6], protectionDuty := .yes, measuresTaken := .yes } : Claim).findings,
  mk "claim-animals" "Die Beförderung lebender Tiere ohne die erforderlichen Maßnahmen: keine Befreiung."
    evaluation ({ claim with perils := [7], measuresTaken := .no } : Claim).findings,
  mk "claim-deck" "Das Gut wird ohne Zustimmung auf Deck verladen und geht dadurch verloren; der Verfrachter haftet ohne Verschulden, auch wenn er sonst befreit wäre."
    evaluation ({ deckClaim with unavoidable := .yes } : Claim).findings,
  mk "claim-deck-consent" "Der Befrachter hat der Deckverladung zugestimmt; die verschuldensunabhängige Haftung greift nicht."
    evaluation ({ deckClaim with deckConsent := .yes } : Claim).findings,
  mk "claim-deck-presumption" "Das Gut ist beschädigt, die Ursache ist offen; es wird vermutet, dass die Deckverladung ursächlich war."
    evaluation ({ deckClaim with deckCaused := .unknown } : Claim).findings,
  mk "claim-deck-under-deck-agreed" "Beförderung unter Deck war vereinbart; der Schaden beruht auf der Deckverladung, die Begrenzung entfällt."
    evaluation ({ deckClaim with agreedUnderDeck := .yes, marketPrice := some 200000, valueUsed := 200000 } : Claim).findings,
  mk "claim-staff" "Ein Besatzungsmitglied beschädigt das Gut schuldhaft."
    evaluation ({ claim with actor := .crew, fault := .yes } : Claim).findings,
  mk "claim-helper" "Ein beauftragter Unterverfrachter beschädigt das Gut schuldhaft bei Ausführung der Beförderung."
    evaluation ({ claim with actor := .other, usedForCarriage := .yes, fault := .yes } : Claim).findings,
  mk "claim-stranger" "Ein Unbeteiligter beschädigt das Gut; der Verfrachter hat nicht für ihn einzustehen."
    evaluation ({ claim with actor := .stranger, fault := .yes } : Claim).findings,
  mk "claim-damage" "Beschädigung: der Wertunterschied wird ersetzt, die Behebungskosten entsprechen ihm."
    evaluation damaged.findings,
  mk "claim-invoice" "Das Gut wurde unmittelbar vor der Übernahme verkauft; der Kaufpreis samt Beförderungskosten gilt als Marktpreis."
    evaluation ({ claim with marketPrice := none, soldBefore := .yes, invoicePrice := 52000, valueUsed := 52000, claimed := 52000 } : Claim).findings,
  mk "claim-savings" "Der Verfrachter erspart Zölle und Fracht; sie werden vom Wertersatz abgezogen."
    evaluation ({ claim with savedCosts := 2000, savedFreight := 3000, claimed := 45000 } : Claim).findings,
  mk "claim-cap" "Wert 2000 Euro bei 100 Kilogramm und einem Stück; die Entschädigung ist auf 666,67 Rechnungseinheiten begrenzt."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, claimed := 200000 } : Claim).findings,
  mk "claim-cap-kg" "Bei 500 Kilogramm ist der Betrag je Kilogramm höher als der Betrag je Stück und maßgeblich."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, claimed := 200000, wholeKg := 500 } : Claim).findings,
  mk "claim-lifted" "Der Verfrachter selbst handelt leichtfertig im Bewusstsein der Schadenswahrscheinlichkeit; die Begrenzung entfällt."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, claimed := 200000, actor := .carrier, reckless := .yes, aware := .yes } : Claim).findings,
  mk "claim-lifted-staff" "Ein Besatzungsmitglied handelt vorsätzlich; § 507 Nummer 1 verlangt das Handeln des Verfrachters selbst."
    evaluation ({ claim with marketPrice := some 200000, valueUsed := 200000, claimed := 200000, actor := .crew, intent := .yes } : Claim).findings,
  mk "claim-container" "Ein Container mit zwölf im Beförderungsdokument angegebenen Stücken; jedes Stück zählt als Einheit."
    evaluation ({ claim with containers := 1, loose := 0, documentedUnits := 12, unitsCounted := 12 } : Claim).findings,
  mk "claim-container-undocumented" "Der Container ist im Dokument ohne Inhaltsangaben verzeichnet; er zählt als eine Einheit."
    evaluation ({ claim with containers := 2, loose := 0, documentedUnits := 0, unitsCounted := 2 } : Claim).findings,
  mk "claim-part-devalued" "Von drei Frachtstücken ist nur ein Stück mit 20 Kilogramm entwertet; dieser Teil ist Berechnungsgrundlage."
    evaluation ({ claim with severalPieces := true, wholeDevalued := false, loose := 3, devaluedUnits := 1, devaluedKg := 20 } : Claim).findings,
  mk "claim-whole-devalued" "Von drei Frachtstücken ist die gesamte Ladung entwertet."
    evaluation ({ claim with severalPieces := true, wholeDevalued := true, loose := 3 } : Claim).findings,
  mk "claim-rate-open" "Der Kurs je Sonderziehungsrecht ist nicht festgestellt."
    evaluation ({ claim with szrCents := 0, rateAtDelivery := .unknown, rateImfMethod := .unknown } : Claim).findings,
  mk "outside-third" "Ein Dritter macht einen außervertraglichen Anspruch geltend; der Verfrachter kann sich auf die Einwendungen berufen."
    evaluation outside.findings,
  mk "outside-party" "Der Befrachter stützt eine Forderung auf Deliktsrecht; die Haftungsbefreiungen gelten auch hier."
    evaluation ({ outside with claimant := .sender } : Outside).findings,
  mk "outside-agreement" "Die Einwendung beruht auf einer Vereinbarung zu Lasten des Befrachters; gegenüber dem Dritten ist sie ausgeschlossen."
    evaluation ({ outside with deviation := .yes } : Outside).findings,
  mk "outside-nautical" "Die Freizeichnung für Schiffsführung und Feuer ist nach § 512 Absatz 2 Nummer 1 zulässig und gilt auch gegenüber dem Dritten."
    evaluation ({ outside with deviation := .yes, nauticalAgreement := .yes } : Outside).findings,
  mk "outside-no-consent" "Der Dritte hat der Beförderung nicht zugestimmt und der Verfrachter wusste das."
    evaluation ({ outside with thirdConsented := .no, carrierKnew := .yes } : Outside).findings,
  mk "outside-lost" "Das Gut war dem Dritten vor der Übernahme abhanden gekommen."
    evaluation ({ outside with lostBefore := .yes } : Outside).findings,
  mk "outside-staff" "Ein Matrose wird außervertraglich in Anspruch genommen; er kann sich auf die Befreiungen berufen."
    evaluation staffOutside.findings,
  mk "outside-crew" "Der Kapitän wird außervertraglich in Anspruch genommen; er kann sich auf die Befreiungen berufen."
    evaluation crewOutside.findings,
  mk "outside-staff-reckless" "Der Matrose handelte leichtfertig im Bewusstsein der Schadenswahrscheinlichkeit."
    evaluation ({ staffOutside with reckless := .yes, aware := .yes } : Outside).findings,
  mk "outside-joint" "Verfrachter und Matrose sind für denselben Schaden verantwortlich und haften als Gesamtschuldner."
    evaluation ({ staffOutside with carrierLiable := .yes, bothResponsible := .yes } : Outside).findings,
  mk "outside-executing" "Ein Unterverfrachter befördert; er haftet als Verfrachter, beide als Gesamtschuldner, die erweiterte Haftung nur mit Zustimmung."
    evaluation executing.findings,
  mk "outside-executing-no-consent" "Ohne Zustimmung in Textform wirkt die erweiterte Haftung nicht gegen den ausführenden Verfrachter."
    evaluation ({ executing with textConsent := .no } : Outside).findings,
  mk "outside-executing-crew" "Ein Besatzungsmitglied des ausführenden Verfrachters wird außervertraglich in Anspruch genommen."
    evaluation ({ executing with crewMember := .yes, staff := .no, intent := .no, reckless := .no } : Outside).findings,
  mk "notice" "Der Empfänger zeigt bei Ablieferung einen Kratzer deutlich und in Textform an."
    evaluation notice.findings,
  mk "notice-missing" "Der äußerlich erkennbare Schaden wird bei Ablieferung nicht angezeigt; die Vermutung der Unversehrtheit greift."
    evaluation ({ notice with sentDay := none } : Notice).findings,
  mk "notice-no-text-form" "Die Anzeige bei Ablieferung ist nicht in Textform erstattet und damit unwirksam."
    evaluation ({ notice with textForm := .no } : Notice).findings,
  mk "notice-unclear" "Die Anzeige bezeichnet den Schaden nicht hinreichend deutlich."
    evaluation ({ notice with clear := .no } : Notice).findings,
  mk "notice-hidden-late" "Der verdeckte Schaden wird erst am vierten Tag angezeigt."
    evaluation ({ notice with visible := .no, sentDay := some 4, receivedDay := some 4 } : Notice).findings,
  mk "notice-hidden-timely" "Der verdeckte Schaden wird am dritten Tag angezeigt; die Vermutung greift nicht."
    evaluation ({ notice with visible := .no, sentDay := some 3, receivedDay := some 3 } : Notice).findings,
  mk "notice-dispatch" "Der verdeckte Schaden wird am zweiten Tag abgesandt und geht am fünften Tag zu; die Absendung genügt."
    evaluation ({ notice with visible := .no, sentDay := some 2, receivedDay := some 5 } : Notice).findings,
  mk "notice-deliverer" "Der Empfänger zeigt dem Schauermann bei Ablieferung den Schaden deutlich in Textform an."
    evaluation ({ notice with toCarrier := .no, toDeliverer := .yes } : Notice).findings,
  mk "delivery-lost" "Nach 41 Tagen bei vereinbarter Lieferfrist von 20 Tagen ist das Gut nicht abgeliefert; es kann als verloren betrachtet werden."
    evaluation delivery.findings,
  mk "delivery-not-yet" "Nach 40 Tagen ist das Zweifache der Lieferfrist noch nicht überschritten."
    evaluation ({ delivery with daysSinceTakeover := 40 } : Delivery).findings,
  mk "delivery-abroad" "Ohne vereinbarte Lieferfrist gilt bei grenzüberschreitender Beförderung ein Zeitraum von 60 Tagen; nach 45 Tagen ist das Gut noch nicht als verloren zu betrachten."
    evaluation ({ delivery with agreedDays := none, crossBorder := true, daysSinceTakeover := 45 } : Delivery).findings,
  mk "delivery-lien" "Der Verfrachter braucht das Gut wegen eines Zurückbehaltungsrechts nicht abzuliefern; die Verlustvermutung gilt nicht."
    evaluation ({ delivery with retention := .yes } : Delivery).findings,
  mk "delivery-no-notice-demand" "Der Anspruchsberechtigte hat bei Empfang der Entschädigung die Benachrichtigung nicht verlangt."
    evaluation ({ delivery with noticeDemanded := .no } : Delivery).findings,
  mk "delivery-recovered" "Das Gut wird wiedergefunden; der Anspruchsberechtigte verlangt binnen Monatsfrist die Ablieferung gegen Erstattung abzüglich der Kosten."
    evaluation recovered.findings,
  mk "delivery-recovered-late" "Das Verlangen geht nach Ablauf der Monatsfrist ein; der Verfrachter darf frei verfügen."
    evaluation ({ recovered with demandDay := ⟨2026, 12, 21⟩ } : Delivery).findings,
  mk "deviation-negotiated" "Die Haftungsabrede ist im Einzelnen ausgehandelt."
    evaluation ({ deviation with negotiated := .yes } : Deviation).findings,
  mk "deviation-standard" "Eine abweichende Haftungsabrede in vorformulierten Bedingungen ohne Grundlage in § 512 Absatz 2 ist unwirksam."
    evaluation ({ deviation with standardTerms := .yes } : Deviation).findings,
  mk "deviation-nautical" "Vorformulierte Bedingungen schließen das Vertretenmüssen für nautisches Verschulden und Feuer aus."
    evaluation ({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .yes, cargoInterest := .no } : Deviation).findings,
  mk "deviation-nautical-cargo" "Die Maßnahme diente überwiegend dem Interesse der Ladung; die Freizeichnung gilt nicht."
    evaluation ({ deviation with standardTerms := .yes, term := .nauticalFault, nauticalOrFire := .yes, cargoInterest := .yes } : Deviation).findings,
  mk "deviation-higher-cap" "Vorformulierte Bedingungen begrenzen die Haftung auf höhere Beträge als § 504."
    evaluation ({ deviation with standardTerms := .yes, term := .higherCap, agreedUnitHundredths := 100000, agreedKgHundredths := 300 } : Deviation).findings,
  mk "deviation-lower-cap" "Vorformulierte Bedingungen begrenzen die Haftung auf einen niedrigeren Betrag je Kilogramm; das ist nicht zulässig."
    evaluation ({ deviation with standardTerms := .yes, term := .higherCap, agreedUnitHundredths := 100000, agreedKgHundredths := 150 } : Deviation).findings
]

end Examples

def package : Package :=
  ⟨"sea-carrier-liability", "Haftung des Verfrachters nach §§ 497–512 HGB", Examples.cases⟩

end GermanLegalLean.HGB.SeaCarrierLiability
