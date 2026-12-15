import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.GeneralAverage

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev sacrificeSource := "hgb.588.1.1.sacrifice-for-common-danger"
abbrev expenseSource := "hgb.588.1.1.expenses-for-common-danger"
abbrev sharedSource := "hgb.588.1.1.losses-borne-jointly-by-participants"
abbrev participantSource := "hgb.588.2.1.participant-defined"
abbrev faultAppliesSource := "hgb.589.1.1.fault-does-not-exclude-general-average"
abbrev faultNoRemunerationSource := "hgb.589.1.2.at-fault-participant-gets-no-remuneration"
abbrev recourseSource := "hgb.589.2.1.at-fault-participant-owes-damages"
abbrev sacrificeValueSource := "hgb.590.1.1.sacrifice-remunerated-at-market-value"
abbrev damageValueSource := "hgb.590.2.1.damage-remunerated-by-loss-in-value"
abbrev repairSource := "hgb.590.2.2.repair-cost-presumed-to-equal-loss"
abbrev freightValueSource := "hgb.590.3.1.freight-remunerated-by-amount-not-owed"
abbrev purchaseSource := "hgb.590.4.1.invoice-price-presumed-market-value"
abbrev liableSource := "hgb.591.1.1.participants-contribute-except-crew-and-passengers"
abbrev baseSource := "hgb.591.2.1.contribution-measured-by-value-in-common-danger"
abbrev thingBaseSource := "hgb.591.2.2.value-of-ship-fuel-cargo-plus-remuneration"
abbrev freightBaseSource := "hgb.591.2.3.value-of-freight-claim-plus-remuneration"
abbrev proportionSource := "hgb.592.1.1.shares-in-proportion-to-total-remuneration-and-contributions"
abbrev claimSource := "hgb.592.1.2.loss-above-share-gives-remuneration"
abbrev paySource := "hgb.592.1.3.loss-below-share-requires-contribution"
abbrev capSource := "hgb.592.2.1.liability-capped-at-value-of-saved-thing"
abbrev shipLienSource := "hgb.593.1.1.ship-creditor-rights-for-contribution-claims"
abbrev pledgeSource := "hgb.594.1.1.pledge-on-fuel-and-cargo"
abbrev overOthersSource := "hgb.594.2.1.priority-over-all-other-pledges"
abbrev laterFirstSource := "hgb.594.2.2.later-claim-ranks-first"
abbrev simultaneousSource := "hgb.594.2.3.simultaneous-claims-rank-equally"
abbrev deemedDateSource := "hgb.594.2.4.claim-deemed-to-arise-at-the-casualty"
abbrev expirySource := "hgb.594.3.1.pledge-expires-one-year-after-claim-arose"
abbrev preservedSource := "hgb.594.3.2.seizure-within-the-period-preserves-the-pledge"
abbrev exerciseSource := "hgb.594.4.1.pledge-exercised-by-the-reeder"
abbrev cargoExerciseSource := "hgb.594.4.2.cargo-pledge-enforced-under-sections-368-and-495"
abbrev noDeliverySource := "hgb.594.5.1.no-delivery-before-contributions-settled"
abbrev masterLiableSource := "hgb.594.5.2.master-liable-for-culpable-delivery"
abbrev instructionSource := "hgb.594.5.3.liable-even-on-the-reeders-instruction"
abbrev dispacheRightSource := "hgb.595.1.1.participant-may-have-the-dispache-drawn-up"
abbrev reederDutySource := "hgb.595.1.2.reeder-must-have-the-dispache-drawn-up-promptly"
abbrev reederLiabilitySource := "hgb.595.1.2.reeder-liable-for-omission"
abbrev dispacheurSource := "hgb.595.2.1.dispache-drawn-up-by-expert"
abbrev documentsSource := "hgb.595.3.1.participants-provide-documents"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-! ### § 588: Große Haverei und Beteiligte -/

inductive Measure where
  | sacrifice | expense | other
  deriving BEq, DecidableEq, Repr

structure Event where
  subject : String
  atTime : Moment
  measure : Measure
  commonDanger : Evidence := .unknown
  orderedByMaster : Evidence := .unknown
  intentional : Evidence := .unknown
  forRescue : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Event.scope (a : Event) (source : String) : Guard := .all [
  .check "Die Maßnahme ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Event.common (a : Event) (source : String) : Guard := .all [
  a.scope source,
  .fact "Schiff, Treibstoff oder Ladung befanden sich in einer gemeinsamen Gefahr" a.commonDanger [source],
  .fact "Die Maßnahme ist auf Anordnung des Kapitäns erfolgt" a.orderedByMaster [source],
  .fact "Die Maßnahme diente der Errettung aus der Gefahr" a.forRescue [source]]

def Event.sacrifice (a : Event) : Guard := .all [
  a.common sacrificeSource,
  .check "Es geht um die Beschädigung oder Aufopferung von Schiff, Treibstoff oder Ladung" (a.measure == .sacrifice),
  .fact "Die Beschädigung oder Aufopferung geschah vorsätzlich" a.intentional [sacrificeSource]]

def Event.expense (a : Event) : Guard := .all [
  a.common expenseSource,
  .check "Es geht um Aufwendungen" (a.measure == .expense)]

/-- Große Haverei: vorsätzliche Beschädigung oder Aufopferung oder Aufwendungen. -/
def Event.generalAverage (a : Event) : Guard := .any [a.sacrifice, a.expense]

def Event.sharedLoss (a : Event) : Guard := .all [a.scope sharedSource, a.generalAverage]

def Event.findings (a : Event) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "sacrifice" [sacrificeSource] "Die vorsätzliche Beschädigung oder Aufopferung ist Große Haverei" a.sacrifice,
   b "expense" [expenseSource] "Die Aufwendungen zur Errettung sind Große Haverei" a.expense,
   b "shared" [sharedSource] "Die Schäden und Aufwendungen werden von den Beteiligten gemeinschaftlich getragen" a.sharedLoss]

inductive Stake where
  | shipOwner | fuelOwner | cargoRisk | freightRisk | crewMember | passenger | other
  deriving BEq, DecidableEq, Repr

def Stake.isParticipant (s : Stake) : Bool :=
  s == .shipOwner || s == .fuelOwner || s == .cargoRisk || s == .freightRisk

structure Party where
  name : String
  atTime : Moment
  stake : Stake
  /-- Die Stellung bestand im Zeitpunkt des Havereifalls. -/
  heldAtCasualty : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Party.participant (a : Party) : Guard := .all [
  .check "Der Beteiligte ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [participantSource],
  .check "Er ist Eigentümer von Schiff oder Treibstoff oder trägt die Gefahr für Frachtstück oder Frachtforderung" a.stake.isParticipant,
  .fact "Er hatte diese Stellung im Zeitpunkt des Havereifalls" a.heldAtCasualty [participantSource]]

def Party.findings (a : Party) : List (Branch String) :=
  [branch a.name a.atTime.tick? "participant" [participantSource] "Die Person ist Beteiligter der Großen Haverei" a.participant]

/-! ### § 589: Verschulden -/

inductive Culprit where
  | participant | third | nobody
  deriving BEq, DecidableEq, Repr

structure Fault where
  subject : String
  atTime : Moment
  event : Event
  culprit : Culprit
  /-- Die Beitragspflichtigen müssen die Schäden gemeinschaftlich tragen. -/
  othersBurdened : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Fault.scope (a : Fault) (source : String) : Guard := .all [
  .check "Die Prüfung ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  a.event.generalAverage]

def Fault.stillApplies (a : Fault) : Guard := .all [
  a.scope faultAppliesSource,
  .check "Die Gefahr ist durch Verschulden eines Beteiligten oder Dritten herbeigeführt" (a.culprit != .nobody)]

def Fault.noRemuneration (a : Fault) : Guard := .all [
  a.scope faultNoRemunerationSource,
  .check "Das Verschulden fällt einem Beteiligten zur Last" (a.culprit == .participant)]

def Fault.recourse (a : Fault) : Guard := .all [
  a.scope recourseSource,
  .check "Die Gefahr ist durch Verschulden eines Beteiligten herbeigeführt" (a.culprit == .participant),
  .fact "Die Beitragspflichtigen erleiden einen Schaden, weil sie die Rettungsschäden gemeinschaftlich tragen müssen" a.othersBurdened [recourseSource]]

def Fault.findings (a : Fault) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "still-applies" [faultAppliesSource] "Das Verschulden schließt die Anwendung der Vorschriften über die Große Haverei nicht aus" a.stillApplies,
   b "no-remuneration" [faultNoRemunerationSource] "Der schuldige Beteiligte kann für seinen Schaden keine Vergütung verlangen" a.noRemuneration,
   b "recourse" [recourseSource] "Der schuldige Beteiligte ist den Beitragspflichtigen zum Ersatz verpflichtet" a.recourse]

/-! ### § 590: Bemessung der Vergütung -/

inductive Loss where
  | sacrifice | damage | freight
  deriving BEq, DecidableEq, Repr

/-- Beträge in Euro. -/
structure Valuation where
  subject : String
  atTime : Moment
  kind : Loss
  /-- Verkehrswert am Ort und zur Zeit der Beendigung der Reise (unbeschädigt). -/
  valueIntact : Nat := 0
  /-- Verkehrswert der beschädigten Sache an diesem Ort und zu dieser Zeit. -/
  valueDamaged : Nat := 0
  repaired : Evidence := .unknown
  repairCost : Nat := 0
  freightNotOwed : Nat := 0
  boughtBeforeVoyage : Evidence := .unknown
  invoicePrice : Nat := 0
  /-- Geforderte Vergütung. -/
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Valuation.scope (a : Valuation) (source : String) : Guard := .all [
  .check "Die Sache ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Valuation.sacrifice (a : Valuation) : Guard := .all [
  a.scope sacrificeValueSource,
  .check "Die Sache wurde aufgeopfert" (a.kind == .sacrifice),
  .check "Die Vergütung entspricht dem Verkehrswert bei Beendigung der Reise" (a.claimed == a.valueIntact)]

def Valuation.damage (a : Valuation) : Guard := .all [
  a.scope damageValueSource,
  .check "Die Sache wurde beschädigt" (a.kind == .damage),
  .check "Die Vergütung entspricht dem Unterschied der Verkehrswerte" (a.claimed == a.valueIntact - a.valueDamaged)]

def Valuation.repair (a : Valuation) : Guard := .all [
  a.scope repairSource,
  .check "Die Sache wurde beschädigt" (a.kind == .damage),
  .fact "Die Sache ist nach dem Havereifall repariert worden" a.repaired [repairSource],
  .check "Die Vergütung entspricht den Reparaturkosten" (a.claimed == a.repairCost)]

def Valuation.freight (a : Valuation) : Guard := .all [
  a.scope freightValueSource,
  .check "Eine Frachtforderung ist untergegangen" (a.kind == .freight),
  .check "Die Vergütung entspricht dem dem Verfrachter nicht geschuldeten Betrag" (a.claimed == a.freightNotOwed)]

def Valuation.purchase (a : Valuation) : Guard := .all [
  a.scope purchaseSource,
  .check "Es geht um eine aufgeopferte oder beschädigte Sache" (a.kind != .freight),
  .fact "Die Sache war unmittelbar vor Reisebeginn Gegenstand eines Kaufvertrags" a.boughtBeforeVoyage [purchaseSource],
  .check "Als Verkehrswert wird der Rechnungspreis des Verkäufers angesetzt" (a.valueIntact == a.invoicePrice)]

def Valuation.findings (a : Valuation) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "sacrifice" [sacrificeValueSource] "Die Aufopferung wird mit dem Verkehrswert bei Reiseende vergütet" a.sacrifice,
   b "damage" [damageValueSource] "Die Beschädigung wird nach dem Unterschied der Verkehrswerte vergütet" a.damage,
   b "repair" [repairSource] "Die Reparaturkosten gelten als Wertverlust" a.repair,
   b "freight" [freightValueSource] "Der Untergang der Frachtforderung wird mit dem nicht geschuldeten Betrag vergütet" a.freight,
   b "purchase" [purchaseSource] "Der Rechnungspreis gilt als Verkehrswert" a.purchase]

/-! ### § 591: Beitrag -/

structure Contributor where
  name : String
  atTime : Moment
  stake : Stake
  crewOrPassenger : Bool := false
  /-- Verkehrswert am Ende der Reise (Schiff, Treibstoff, Frachtstück). -/
  endValue : Nat := 0
  /-- Bruttobetrag der am Ende der Reise geschuldeten Fracht. -/
  grossFreight : Nat := 0
  /-- Vergütung für Beschädigung, Aufopferung oder Untergang der Sache. -/
  remuneration : Nat := 0
  claimedBase : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Contributor.scope (a : Contributor) (source : String) : Guard := .all [
  .check "Der Beteiligte ist bezeichnet" (!a.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Contributor.base (a : Contributor) : Nat :=
  if a.stake == .freightRisk then a.grossFreight + a.remuneration else a.endValue + a.remuneration

def Contributor.liable (a : Contributor) : Guard := .all [
  a.scope liableSource,
  .check "Er ist Beteiligter" a.stake.isParticipant,
  .check "Er gehört nicht zur Schiffsbesatzung und ist kein Fahrgast" (!a.crewOrPassenger)]

def Contributor.measured (a : Contributor) : Guard := .all [
  a.scope baseSource,
  .check "Er ist Beteiligter" a.stake.isParticipant,
  .check "Der Beitragswert ist angegeben und stimmt" (a.base > 0 && a.claimedBase == a.base)]

def Contributor.thingBase (a : Contributor) : Guard := .all [
  a.scope thingBaseSource,
  .check "Es geht um Schiff, Treibstoff oder ein Frachtstück" (a.stake == .shipOwner || a.stake == .fuelOwner || a.stake == .cargoRisk),
  .check "Der Wert ist Verkehrswert am Ende der Reise zuzüglich der Vergütung" (a.claimedBase == a.endValue + a.remuneration)]

def Contributor.freightBase (a : Contributor) : Guard := .all [
  a.scope freightBaseSource,
  .check "Es geht um eine Frachtforderung" (a.stake == .freightRisk),
  .check "Der Wert ist die Bruttofracht zuzüglich der Vergütung" (a.claimedBase == a.grossFreight + a.remuneration)]

def Contributor.findings (a : Contributor) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "liable" [liableSource] "Der Beteiligte hat einen Beitrag zu leisten" a.liable,
   b "measured" [baseSource] "Der Beitrag bemisst sich nach dem Wert des Gegenstands in gemeinsamer Gefahr" a.measured,
   b "thing-base" [thingBaseSource] "Maßgeblich ist der Verkehrswert am Reiseende zuzüglich der Vergütung" a.thingBase,
   b "freight-base" [freightBaseSource] "Maßgeblich ist die Bruttofracht zuzüglich der Vergütung" a.freightBase]

/-! ### § 592: Verteilung -/

/-- Ein Beteiligter in der Verteilung: Beitragswert nach § 591, Wert des geretteten Gegenstands und Vergütung (Wertverlust). -/
structure Share where
  name : String
  base : Nat
  saved : Nat
  loss : Nat := 0
  deriving BEq, Repr

def totalBase (l : List Share) : Nat := (l.map (·.base)).foldl (· + ·) 0
def totalLoss (l : List Share) : Nat := (l.map (·.loss)).foldl (· + ·) 0

/-- Anteil = gesamte Vergütung · Beitragswert / Summe der Beitragswerte.
    shortcut: ganzzahlige Division rundet ab, die Summe der Anteile kann bis zu n-1 Euro unter der Vergütung liegen; Dispache rundet auf Cent. -/
def Share.part (l : List Share) (s : Share) : Nat := totalLoss l * s.base / totalBase l
def Share.claim (l : List Share) (s : Share) : Nat := s.loss - s.part l
def Share.pay (l : List Share) (s : Share) : Nat := s.part l - s.loss
def Share.cappedPay (l : List Share) (s : Share) : Nat := min (s.pay l) s.saved
def totalPay (l : List Share) : Nat := (l.map (·.cappedPay l)).foldl (· + ·) 0
def totalClaim (l : List Share) : Nat := (l.map (·.claim l)).foldl (· + ·) 0
def totalParts (l : List Share) : Nat := (l.map (·.part l)).foldl (· + ·) 0

structure Distribution where
  atTime : Moment
  parties : List Share
  subject : Share
  claimedPart : Nat := 0
  claimedClaim : Nat := 0
  claimedPay : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Distribution.scope (a : Distribution) (source : String) : Guard := .all [
  .check "Der Beteiligte gehört zu den Beteiligten der Verteilung" (a.parties.contains a.subject),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Distribution.proportional (a : Distribution) : Guard := .all [
  a.scope proportionSource,
  .check "Der Anteil entspricht der gesamten Vergütung im Verhältnis des Beitragswerts zur Summe der Beitragswerte"
    (a.claimedPart == a.subject.part a.parties)]

def Distribution.entitled (a : Distribution) : Guard := .all [
  a.scope claimSource,
  .check "Der Wertverlust liegt über dem Anteil" (a.subject.loss > a.subject.part a.parties),
  .check "Die Vergütung entspricht der Differenz" (a.claimedClaim == a.subject.claim a.parties)]

def Distribution.mustPay (a : Distribution) : Guard := .all [
  a.scope paySource,
  .check "Der Wertverlust liegt unter dem Anteil" (a.subject.loss < a.subject.part a.parties),
  .check "Der Beitrag entspricht der Differenz" (a.claimedPay == a.subject.pay a.parties)]

def Distribution.capped (a : Distribution) : Guard := .all [
  a.scope capSource,
  .check "Die Differenz übersteigt den Wert des geretteten Gegenstands" (a.subject.pay a.parties > a.subject.saved),
  .check "Der Beitrag ist auf den Wert des geretteten Gegenstands begrenzt" (a.claimedPay == a.subject.saved)]

def Distribution.findings (a : Distribution) : List (Branch String) :=
  let b := branch a.subject.name a.atTime.tick?
  [b "proportional" [proportionSource] "Der Anteil bestimmt sich nach dem Verhältnis von Vergütung und Beitragswerten" a.proportional,
   b "claim" [claimSource] "Der Beteiligte hat Anspruch auf Vergütung in Höhe der Differenz" a.entitled,
   b "pay" [paySource] "Der Beteiligte muss in Höhe der Differenz einen Beitrag zahlen" a.mustPay,
   b "cap" [capSource] "Der Beitrag ist auf den Wert des geretteten Gegenstands begrenzt" a.capped]

/-! ### §§ 593 und 594: Schiffsgläubigerrecht, Pfandrecht, Nichtauslieferung -/

inductive Object where
  | ship | fuel | cargo | other
  deriving BEq, DecidableEq, Repr

inductive Debtor where
  | shipOwner | freightCreditor | cargoOwner | fuelOwner | other
  deriving BEq, DecidableEq, Repr

structure Pledge where
  creditor : String
  atTime : Moment
  object : Object
  debtor : Debtor
  entitled : Evidence := .unknown
  belongsToDebtor : Evidence := .unknown
  exercisedByReeder : Bool := true
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Pledge.scope (a : Pledge) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source],
  .fact "Er ist vergütungsberechtigt und macht eine Beitragsforderung geltend" a.entitled [source]]

def Pledge.shipLien (a : Pledge) : Guard := .all [
  a.scope shipLienSource,
  .check "Das Recht wird an dem Schiff geltend gemacht" (a.object == .ship),
  .check "Die Forderung richtet sich gegen den Eigentümer des Schiffes oder den Gläubiger der Fracht"
    (a.debtor == .shipOwner || a.debtor == .freightCreditor)]

def Pledge.fuelOrCargo (a : Pledge) : Bool := a.object == .fuel || a.object == .cargo

def Pledge.pledge (a : Pledge) : Guard := .all [
  a.scope pledgeSource,
  .check "Es geht um Treibstoff oder Ladung" a.fuelOrCargo,
  .fact "Der Gegenstand gehört dem Beitragspflichtigen" a.belongsToDebtor [pledgeSource]]

def Pledge.exercise (a : Pledge) : Guard := .all [
  a.scope exerciseSource,
  .check "Es geht um Treibstoff oder Ladung" a.fuelOrCargo,
  .check "Das Pfandrecht wird durch den Reeder ausgeübt" a.exercisedByReeder]

def Pledge.cargoExercise (a : Pledge) : Guard := .all [
  a.scope cargoExerciseSource,
  .check "Das Pfandrecht wird an der Ladung geltend gemacht" (a.object == .cargo)]

def Pledge.findings (a : Pledge) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "ship-lien" [shipLienSource] "Der Vergütungsberechtigte hat die Rechte eines Schiffsgläubigers an dem Schiff" a.shipLien,
   b "pledge" [pledgeSource] "Der Vergütungsberechtigte hat ein Pfandrecht an Treibstoff und Ladung des Beitragspflichtigen" a.pledge,
   b "exercise" [exerciseSource] "Das Pfandrecht wird für die Vergütungsberechtigten durch den Reeder ausgeübt" a.exercise,
   b "cargo-exercise" [cargoExerciseSource] "Auf die Geltendmachung am der Ladung sind die §§ 368 und 495 Absatz 4 entsprechend anzuwenden" a.cargoExercise]

inductive RightKind where
  | averagePledge | salvagePledge | otherPledge
  deriving BEq, DecidableEq, Repr

structure Right where
  creditor : String
  kind : RightKind
  /-- Tatsächlicher Entstehungstag der Forderung. -/
  arisen : Option PlainDate := none
  /-- Tag des Havereifalls. -/
  casualty : Option PlainDate := none
  deriving Repr

/-- Für Beitragsforderungen gilt der Tag des Havereifalls (§ 594 Absatz 2 Satz 4, § 603 Absatz 3). -/
def Right.arisenOn (a : Right) : Option PlainDate := if a.kind == .averagePledge then a.casualty else a.arisen

def Right.pledgeLike (a : Right) : Bool := a.kind == .averagePledge || a.kind == .salvagePledge

structure Ranking where
  atTime : Moment
  first : Right
  second : Right
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Ranking.cmp (r : Ranking) : Option Ordering :=
  match r.first.arisenOn, r.second.arisenOn with
  | some x, some y => some (compare x y)
  | _, _ => none

def Ranking.scope (r : Ranking) (source : String) : Guard := .all [
  .check "Die Gläubiger sind bezeichnet" (!r.first.creditor.isEmpty && !r.second.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" r.pinnedVersionApplies [source]]

def Ranking.overOthers (r : Ranking) : Guard := .all [
  r.scope overOthersSource,
  .check "Der erste Gläubiger hat ein Pfandrecht nach Absatz 1" (r.first.kind == .averagePledge),
  .check "Das andere Recht ist ein sonstiges Pfandrecht an der Sache" (r.second.kind == .otherPledge)]

def Ranking.laterFirst (r : Ranking) : Guard := .all [
  r.scope laterFirstSource,
  .check "Der erste Gläubiger hat ein Pfandrecht nach Absatz 1" (r.first.kind == .averagePledge),
  .check "Das andere Recht ist ein Pfandrecht nach Absatz 1 oder nach § 585 Absatz 2" r.second.pledgeLike,
  .check "Die Forderung des ersten Gläubigers ist später entstanden" (r.cmp == some .gt)]

def Ranking.simultaneous (r : Ranking) : Guard := .all [
  r.scope simultaneousSource,
  .check "Der erste Gläubiger hat ein Pfandrecht nach Absatz 1" (r.first.kind == .averagePledge),
  .check "Das andere Recht ist ein Pfandrecht nach Absatz 1 oder nach § 585 Absatz 2" r.second.pledgeLike,
  .check "Die Forderungen sind gleichzeitig entstanden" (r.cmp == some .eq)]

def Ranking.deemedDate (r : Ranking) : Guard := .all [
  r.scope deemedDateSource,
  .check "Es geht um eine Beitragsforderung nach Absatz 1" (r.first.kind == .averagePledge),
  .check "Der Havereifall ist angegeben" r.first.casualty.isSome]

def Ranking.findings (r : Ranking) : List (Branch String) :=
  let b := branch (r.first.creditor ++ " und " ++ r.second.creditor) r.atTime.tick?
  [b "over-others" [overOthersSource] "Das Pfandrecht geht allen anderen Pfandrechten vor, auch früher entstandenen" r.overOthers,
   b "later-first" [laterFirstSource] "Das Pfandrecht der später entstandenen Forderung geht vor" r.laterFirst,
   b "simultaneous" [simultaneousSource] "Pfandrechte gleichzeitig entstandener Forderungen sind gleichberechtigt" r.simultaneous,
   b "deemed-date" [deemedDateSource] "Die Beitragsforderung gilt zum Zeitpunkt des Havereifalls als entstanden" r.deemedDate]

private def onOrBefore (a b : PlainDate) : Bool := compare a b != .gt

structure Expiry where
  creditor : String
  atTime : Moment
  casualty : Option PlainDate := none
  seizure : Option PlainDate := none
  soldInEnforcement : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

/-- Letzter Tag: ein Jahr nach dem Havereifall (§ 188 Absatz 2 BGB). -/
def Expiry.lastDay (a : Expiry) : Option PlainDate := a.casualty.map (·.addYearsClip 1)

def Expiry.scope (a : Expiry) (source : String) : Guard := .all [
  .check "Der Gläubiger ist bezeichnet" (!a.creditor.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Expiry.expired (a : Expiry) : Guard := .all [
  a.scope expirySource,
  match a.lastDay with
  | some e => .check "Das Fristende liegt vor dem Prüftag" (compare e a.atTime.day == .lt)
  | none => .fact "Der Entstehungstag steht fest" .unknown [expirySource]]

def Expiry.preserved (a : Expiry) : Guard := .all [
  a.scope preservedSource,
  .check "Die Beschlagnahme wurde innerhalb der Frist erwirkt"
    (match a.lastDay, a.seizure with
     | some e, some x => onOrBefore x e
     | _, _ => false),
  .fact "Die Sache wird später im Wege der Zwangsvollstreckung veräußert" a.soldInEnforcement [preservedSource]]

def Expiry.lapsed (a : Expiry) : Guard := .all [a.expired, .deny a.preserved]

def Expiry.findings (a : Expiry) : List (Branch String) :=
  let b := branch a.creditor a.atTime.tick?
  [b "lapsed" [expirySource] "Das Pfandrecht ist ein Jahr nach Entstehung der Forderung erloschen" a.lapsed,
   b "preserved" [preservedSource] "Die Beschlagnahme innerhalb der Frist erhält das Pfandrecht" a.preserved]

structure Delivery where
  master : String
  atTime : Moment
  object : Object
  pledgeExists : Evidence := .unknown
  settled : Evidence := .unknown
  delivered : Bool := false
  masterAtFault : Evidence := .unknown
  damage : Nat := 0
  onReedersInstruction : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Delivery.scope (a : Delivery) (source : String) : Guard := .all [
  .check "Der Kapitän ist bezeichnet" (!a.master.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Delivery.forbidden (a : Delivery) : Guard := .all [
  a.scope noDeliverySource,
  .check "Es geht um Treibstoff oder Ladung" (a.object == .fuel || a.object == .cargo),
  .fact "Ein Pfandrecht nach Absatz 1 besteht an der Sache" a.pledgeExists [noDeliverySource],
  .deny (.fact "Die Beiträge sind berichtigt oder sichergestellt" a.settled [noDeliverySource])]

def Delivery.liable (a : Delivery) : Guard := .all [
  a.scope masterLiableSource, a.forbidden,
  .check "Der Kapitän hat die Sache ausgeliefert" a.delivered,
  .fact "Der Schaden beruht auf einem Verschulden des Kapitäns" a.masterAtFault [masterLiableSource],
  .check "Den Vergütungsberechtigten ist ein Schaden entstanden" (a.damage > 0)]

def Delivery.onInstruction (a : Delivery) : Guard := .all [
  a.scope instructionSource, a.liable,
  .fact "Der Kapitän hat auf Anweisung des Reeders gehandelt" a.onReedersInstruction [instructionSource]]

def Delivery.findings (a : Delivery) : List (Branch String) :=
  let b := branch a.master a.atTime.tick?
  [b "forbidden" [noDeliverySource] "Der Kapitän darf die Sachen vor Berichtigung oder Sicherstellung der Beiträge nicht ausliefern" a.forbidden,
   b "liable" [masterLiableSource] "Der Kapitän haftet für den durch sein Verschulden entstandenen Schaden" a.liable,
   b "on-instruction" [instructionSource] "Die Haftung besteht auch bei Anweisung des Reeders" a.onInstruction]

/-! ### § 595: Dispache -/

inductive Place where
  | destination | endPort | other
  deriving BEq, DecidableEq, Repr

inductive Appointee where
  | publicExpert | courtExpert | other
  deriving BEq, DecidableEq, Repr

structure Dispache where
  subject : String
  atTime : Moment
  participant : Evidence := .unknown
  destinationReached : Bool := true
  place : Place := .destination
  fuelOrCargoSacrificed : Evidence := .unknown
  reederInitiatedPromptly : Evidence := .unknown
  damageFromOmission : Evidence := .unknown
  appointee : Appointee := .publicExpert
  documentsHeld : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Dispache.scope (a : Dispache) (source : String) : Guard := .all [
  .check "Der Vorgang ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Dispache.placeOk (a : Dispache) : Bool :=
  if a.destinationReached then a.place == .destination else a.place == .endPort

def Dispache.right (a : Dispache) : Guard := .all [
  a.scope dispacheRightSource,
  .fact "Der Antragsteller ist Beteiligter" a.participant [dispacheRightSource],
  .check "Der Ort ist der Bestimmungsort oder, wenn dieser nicht erreicht wird, der Endhafen der Reise" a.placeOk]

def Dispache.reederDuty (a : Dispache) : Guard := .all [
  a.scope reederDutySource,
  .fact "Treibstoff oder Ladung wurden vorsätzlich beschädigt oder aufgeopfert" a.fuelOrCargoSacrificed [reederDutySource],
  .check "Der Ort ist der Bestimmungsort oder, wenn dieser nicht erreicht wird, der Endhafen der Reise" a.placeOk]

def Dispache.reederLiable (a : Dispache) : Guard := .all [
  a.scope reederLiabilitySource, a.reederDuty,
  .deny (.fact "Der Reeder hat die Aufmachung unverzüglich veranlasst" a.reederInitiatedPromptly [reederLiabilitySource]),
  .fact "Den Beteiligten ist aus der Unterlassung ein Schaden entstanden" a.damageFromOmission [reederLiabilitySource]]

def Dispache.expert (a : Dispache) : Guard := .all [
  a.scope dispacheurSource,
  .check "Die Dispache wird von einem öffentlich bestellten Sachverständigen oder einer vom Gericht ernannten Person aufgemacht"
    (a.appointee != .other)]

def Dispache.documents (a : Dispache) : Guard := .all [
  a.scope documentsSource,
  .fact "Der Antragsteller ist Beteiligter" a.participant [documentsSource],
  .fact "Er hat erforderliche Urkunden in seinen Händen" a.documentsHeld [documentsSource]]

def Dispache.findings (a : Dispache) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "right" [dispacheRightSource] "Der Beteiligte darf die Aufmachung der Dispache am maßgeblichen Ort veranlassen" a.right,
   b "reeder-duty" [reederDutySource] "Der Reeder muss die Aufmachung der Dispache unverzüglich veranlassen" a.reederDuty,
   b "reeder-liable" [reederLiabilitySource] "Der Reeder ist den Beteiligten für den Schaden aus der Unterlassung verantwortlich" a.reederLiable,
   b "expert" [dispacheurSource] "Die Dispache wird durch einen Dispacheur aufgemacht" a.expert,
   b "documents" [documentsSource] "Der Beteiligte muss dem Dispacheur seine Urkunden zur Verfügung stellen" a.documents]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def sacrificeEvent : Event :=
  { subject := "Überbordwerfen von Containern im Sturm", atTime := evaluation, measure := .sacrifice, commonDanger := .yes,
    orderedByMaster := .yes, intentional := .yes, forRescue := .yes, pinnedVersionApplies := .yes }

def expenseEvent : Event :=
  { sacrificeEvent with subject := "Nothafen und Schlepplohn", measure := .expense, intentional := .unknown }

def shipOwnerParty : Party :=
  { name := "Hanse Reederei GmbH", atTime := evaluation, stake := .shipOwner, heldAtCasualty := .yes, pinnedVersionApplies := .yes }

def faultByParticipant : Fault :=
  { subject := "Brand durch Unachtsamkeit des Ladungsabsenders", atTime := evaluation, event := sacrificeEvent,
    culprit := .participant, othersBurdened := .yes, pinnedVersionApplies := .yes }

def damagedValue : Valuation :=
  { subject := "Beschädigte Maschine", atTime := evaluation, kind := .damage, valueIntact := 80000, valueDamaged := 50000,
    claimed := 30000, pinnedVersionApplies := .yes }

def cargoContributor : Contributor :=
  { name := "Ladungseigner AG", atTime := evaluation, stake := .cargoRisk, endValue := 200000, remuneration := 100000,
    claimedBase := 300000, pinnedVersionApplies := .yes }

/-- Schiff 600.000, Ladung A 300.000 (davon 100.000 aufgeopfert), Ladung B 100.000: Summe 1.000.000, Vergütung 100.000. -/
def ship : Share := ⟨"Hanse Reederei GmbH", 600000, 600000, 0⟩
def cargoA : Share := ⟨"Ladungseigner AG", 300000, 200000, 100000⟩
def cargoB : Share := ⟨"Ladung B GmbH", 100000, 100000, 0⟩
def parties : List Share := [ship, cargoA, cargoB]

/-- Frachtforderung, von der dem Verfrachter nur 5.000 verbleiben: Beitragswert 100.000, Wert des Geretteten 5.000. -/
def freightShare : Share := ⟨"Verfrachter KG", 100000, 5000, 0⟩
def partiesWithFreight : List Share := [ship, cargoA, freightShare]

def claimDistribution : Distribution :=
  { atTime := evaluation, parties := parties, subject := cargoA, claimedPart := 30000, claimedClaim := 70000,
    pinnedVersionApplies := .yes }
def payDistribution : Distribution :=
  { claimDistribution with subject := ship, claimedPart := 60000, claimedClaim := 0, claimedPay := 60000 }
def capDistribution : Distribution :=
  { atTime := evaluation, parties := partiesWithFreight, subject := freightShare, claimedPart := 10000, claimedPay := 5000,
    pinnedVersionApplies := .yes }

def cargoPledge : Pledge :=
  { creditor := "Ladungseigner AG", atTime := evaluation, object := .cargo, debtor := .cargoOwner, entitled := .yes,
    belongsToDebtor := .yes, pinnedVersionApplies := .yes }

def averageRight : Right := { creditor := "Ladungseigner AG", kind := .averagePledge, arisen := some (date("2026-07-01")), casualty := some (date("2026-06-10")) }
def otherRight : Right := { creditor := "Spediteur Wulf", kind := .otherPledge, arisen := some (date("2026-03-01")) }

def ranking : Ranking := { atTime := evaluation, first := averageRight, second := otherRight, pinnedVersionApplies := .yes }

def expiry : Expiry :=
  { creditor := "Ladungseigner AG", atTime := evaluation, casualty := some (date("2026-06-10")), pinnedVersionApplies := .yes }

def delivery : Delivery :=
  { master := "Kapitän Jansen", atTime := evaluation, object := .cargo, pledgeExists := .yes, settled := .no, delivered := true,
    masterAtFault := .yes, damage := 12000, onReedersInstruction := .yes, pinnedVersionApplies := .yes }

def dispache : Dispache :=
  { subject := "Aufmachung der Dispache in Hamburg", atTime := evaluation, participant := .yes, fuelOrCargoSacrificed := .yes,
    reederInitiatedPromptly := .no, damageFromOmission := .yes, documentsHeld := .yes, pinnedVersionApplies := .yes }

theorem general_average_needs_common_danger_master_order_and_intent_and_fault_does_not_exclude_it :
    sacrificeEvent.sacrifice.established ∧ sacrificeEvent.sharedLoss.established ∧ !sacrificeEvent.expense.established ∧
    expenseEvent.expense.established ∧ expenseEvent.generalAverage.established ∧
    !({ sacrificeEvent with commonDanger := .no } : Event).generalAverage.established ∧
    !({ sacrificeEvent with orderedByMaster := .no } : Event).generalAverage.established ∧
    !({ sacrificeEvent with intentional := .no } : Event).generalAverage.established ∧
    !({ sacrificeEvent with intentional := .no } : Event).sharedLoss.established ∧
    shipOwnerParty.participant.established ∧
    !({ shipOwnerParty with heldAtCasualty := .no } : Party).participant.established ∧
    !({ shipOwnerParty with stake := .crewMember } : Party).participant.established ∧
    faultByParticipant.stillApplies.established ∧ faultByParticipant.noRemuneration.established ∧
    faultByParticipant.recourse.established ∧
    ({ faultByParticipant with culprit := .third } : Fault).stillApplies.established ∧
    !({ faultByParticipant with culprit := .third } : Fault).noRemuneration.established ∧
    !({ faultByParticipant with culprit := .third } : Fault).recourse.established ∧
    !({ faultByParticipant with event := { sacrificeEvent with intentional := .no } } : Fault).stillApplies.established := by
  decide +kernel

theorem remuneration_follows_value_loss_repair_cost_freight_and_invoice_price :
    ({ damagedValue with kind := .sacrifice, claimed := 80000 } : Valuation).sacrifice.established ∧
    !({ damagedValue with kind := .sacrifice, claimed := 30000 } : Valuation).sacrifice.established ∧
    damagedValue.damage.established ∧
    !({ damagedValue with claimed := 31000 } : Valuation).damage.established ∧
    ({ damagedValue with repaired := .yes, repairCost := 29000, claimed := 29000 } : Valuation).repair.established ∧
    !({ damagedValue with repaired := .no, repairCost := 29000, claimed := 29000 } : Valuation).repair.established ∧
    ({ damagedValue with kind := .freight, freightNotOwed := 12000, claimed := 12000 } : Valuation).freight.established ∧
    !({ damagedValue with kind := .freight, freightNotOwed := 12000, claimed := 11000 } : Valuation).freight.established ∧
    ({ damagedValue with boughtBeforeVoyage := .yes, invoicePrice := 80000 } : Valuation).purchase.established ∧
    !({ damagedValue with boughtBeforeVoyage := .no, invoicePrice := 80000 } : Valuation).purchase.established ∧
    !({ damagedValue with kind := .freight, boughtBeforeVoyage := .yes, invoicePrice := 80000 } : Valuation).purchase.established := by
  decide +kernel

theorem contributors_pay_by_value_plus_remuneration_except_crew_and_passengers :
    cargoContributor.liable.established ∧ cargoContributor.measured.established ∧ cargoContributor.thingBase.established ∧
    !cargoContributor.freightBase.established ∧
    !({ cargoContributor with crewOrPassenger := true } : Contributor).liable.established ∧
    !({ cargoContributor with stake := .passenger } : Contributor).liable.established ∧
    ({ cargoContributor with stake := .freightRisk, endValue := 0, grossFreight := 40000, remuneration := 5000, claimedBase := 45000 } : Contributor).freightBase.established ∧
    !({ cargoContributor with stake := .freightRisk, endValue := 0, grossFreight := 40000, remuneration := 5000, claimedBase := 40000 } : Contributor).measured.established ∧
    !({ cargoContributor with claimedBase := 200000 } : Contributor).thingBase.established := by
  decide +kernel

/-- Die Anteile summieren sich auf die Vergütung; die Beiträge decken die Ansprüche; die Begrenzung auf den Wert greift nur bei abweichendem Wert des Geretteten. -/
theorem the_shares_are_proportional_and_contributions_cover_the_remuneration :
    totalBase parties = 1000000 ∧ totalLoss parties = 100000 ∧
    ship.part parties = 60000 ∧ cargoA.part parties = 30000 ∧ cargoB.part parties = 10000 ∧
    totalParts parties = totalLoss parties ∧
    cargoA.claim parties = 70000 ∧ ship.pay parties = 60000 ∧ cargoB.pay parties = 10000 ∧
    totalPay parties = totalClaim parties ∧
    claimDistribution.proportional.established ∧ claimDistribution.entitled.established ∧
    !claimDistribution.mustPay.established ∧ payDistribution.mustPay.established ∧ !payDistribution.entitled.established ∧
    !({ claimDistribution with claimedPart := 30001 } : Distribution).proportional.established ∧
    !payDistribution.capped.established ∧ capDistribution.capped.established ∧ !capDistribution.mustPay.established ∧
    freightShare.cappedPay partiesWithFreight = 5000 ∧ freightShare.pay partiesWithFreight = 10000 ∧
    -- Rundung: drei gleiche Beteiligte, Vergütung 100: Anteile 33 + 33 + 33 = 99
    totalParts [⟨"a", 1, 1, 100⟩, ⟨"b", 1, 1, 0⟩, ⟨"c", 1, 1, 0⟩] = 99 := by
  decide +kernel

theorem the_pledges_rank_ahead_expire_after_a_year_and_bind_the_master :
    ({ cargoPledge with object := .ship, debtor := .freightCreditor } : Pledge).shipLien.established ∧
    !({ cargoPledge with object := .ship, debtor := .cargoOwner } : Pledge).shipLien.established ∧
    !({ cargoPledge with entitled := .no, object := .ship, debtor := .shipOwner } : Pledge).shipLien.established ∧
    cargoPledge.pledge.established ∧ cargoPledge.exercise.established ∧ cargoPledge.cargoExercise.established ∧
    ({ cargoPledge with object := .fuel } : Pledge).pledge.established ∧
    !({ cargoPledge with object := .fuel } : Pledge).cargoExercise.established ∧
    !({ cargoPledge with belongsToDebtor := .no } : Pledge).pledge.established ∧
    !({ cargoPledge with exercisedByReeder := false } : Pledge).exercise.established ∧
    ranking.overOthers.established ∧ !ranking.laterFirst.established ∧ ranking.deemedDate.established ∧
    ({ ranking with second := { otherRight with kind := .salvagePledge, arisen := some (date("2026-05-01")) } } : Ranking).laterFirst.established ∧
    !({ ranking with second := { otherRight with kind := .salvagePledge, arisen := some (date("2026-05-01")) } } : Ranking).overOthers.established ∧
    ({ ranking with second := { otherRight with kind := .salvagePledge, arisen := some (date("2026-06-10")) } } : Ranking).simultaneous.established ∧
    !({ ranking with first := otherRight } : Ranking).overOthers.established ∧
    !({ ranking with first := { averageRight with casualty := none } } : Ranking).deemedDate.established ∧
    expiry.lastDay = some (date("2027-06-10")) ∧ !expiry.lapsed.established ∧
    ({ expiry with atTime := ⟨date("2027-06-11"), 0⟩ } : Expiry).lapsed.established ∧
    ({ expiry with atTime := ⟨date("2027-06-11"), 0⟩, seizure := some (date("2027-05-01")), soldInEnforcement := .yes } : Expiry).preserved.established ∧
    !({ expiry with atTime := ⟨date("2027-06-11"), 0⟩, seizure := some (date("2027-05-01")), soldInEnforcement := .yes } : Expiry).lapsed.established ∧
    ({ expiry with atTime := ⟨date("2027-06-11"), 0⟩, seizure := some (date("2027-06-20")), soldInEnforcement := .yes } : Expiry).lapsed.established := by
  decide +kernel

theorem the_master_must_not_deliver_unsettled_goods_and_answers_for_culpable_delivery_even_on_instruction :
    delivery.forbidden.established ∧ delivery.liable.established ∧ delivery.onInstruction.established ∧
    !({ delivery with settled := .yes } : Delivery).forbidden.established ∧
    !({ delivery with settled := .yes } : Delivery).liable.established ∧
    !({ delivery with delivered := false } : Delivery).liable.established ∧
    !({ delivery with masterAtFault := .no } : Delivery).liable.established ∧
    !({ delivery with damage := 0 } : Delivery).liable.established ∧
    ({ delivery with onReedersInstruction := .no } : Delivery).liable.established ∧
    !({ delivery with onReedersInstruction := .no } : Delivery).onInstruction.established ∧
    !({ delivery with object := .ship } : Delivery).forbidden.established := by
  decide +kernel

theorem the_dispache_is_drawn_up_at_the_destination_or_end_port_by_an_expert :
    dispache.right.established ∧ dispache.reederDuty.established ∧ dispache.reederLiable.established ∧
    dispache.expert.established ∧ dispache.documents.established ∧
    ({ dispache with destinationReached := false, place := .endPort } : Dispache).right.established ∧
    !({ dispache with destinationReached := false } : Dispache).right.established ∧
    !({ dispache with place := .other } : Dispache).right.established ∧
    !({ dispache with participant := .no } : Dispache).right.established ∧
    !({ dispache with reederInitiatedPromptly := .yes } : Dispache).reederLiable.established ∧
    ({ dispache with reederInitiatedPromptly := .yes } : Dispache).reederDuty.established ∧
    !({ dispache with fuelOrCargoSacrificed := .no } : Dispache).reederDuty.established ∧
    !({ dispache with appointee := .other } : Dispache).expert.established ∧
    ({ dispache with appointee := .courtExpert } : Dispache).expert.established ∧
    !({ dispache with documentsHeld := .no } : Dispache).documents.established := by
  decide +kernel

private def eventCase (id description : String) (a : Event) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Gefahr, Anordnung, Vorsatz und Rettungszweck werden als Belege eingegeben."]⟩

private def partyCase (id description : String) (a : Party) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Die Stellung im Zeitpunkt des Havereifalls wird als Beleg eingegeben."]⟩

private def faultCase (id description : String) (a : Fault) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Wer die Gefahr verschuldet hat und ob die Beitragspflichtigen belastet sind, wird als Eingabe übernommen; Höhe und Verschuldensgrad des Ersatzanspruchs bleiben außer Betracht."]⟩

private def valuationCase (id description : String) (a : Valuation) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Die Verkehrswerte werden als Beträge in Euro eingegeben; die Vermutungen der Absätze 2 und 4 werden als Gleichheit der eingegebenen Beträge geprüft und nicht widerlegt."]⟩

private def contributorCase (id description : String) (a : Contributor) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Werte und Vergütung werden als Beträge in Euro eingegeben."]⟩

private def distributionCase (id description : String) (a : Distribution) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Der Anteil wird als Vergütung · Beitragswert / Summe der Beitragswerte in ganzen Euro (abgerundet) berechnet."]⟩

private def pledgeCase (id description : String) (a : Pledge) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Vergütungsberechtigung und Eigentum des Beitragspflichtigen am Gegenstand werden als Belege eingegeben."]⟩

private def rankingCase (id description : String) (a : Ranking) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Verglichen werden zwei Rechte an derselben Sache paarweise; für Beitragsforderungen gilt der Tag des Havereifalls."]⟩

private def expiryCase (id description : String) (a : Expiry) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Die Frist von einem Jahr wird ab dem Havereifall nach § 188 Absatz 2 BGB berechnet; die spätere Veräußerung im Wege der Zwangsvollstreckung wird als Beleg eingegeben."]⟩

private def deliveryCase (id description : String) (a : Delivery) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Berichtigung oder Sicherstellung, Verschulden des Kapitäns und Anweisung des Reeders werden als Belege eingegeben."]⟩

private def dispacheCase (id description : String) (a : Dispache) : PackageCase :=
  ⟨"hgb-general-average-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Ort, Bestellung des Dispacheurs und Besitz der Urkunden werden als Eingaben und Belege übernommen."]⟩

def cases : List PackageCase := [
  eventCase "sacrifice" "Der Kapitän lässt im Sturm Container über Bord werfen." sacrificeEvent,
  eventCase "expenses" "Der Kapitän läuft einen Nothafen an und lässt das Schiff schleppen." expenseEvent,
  eventCase "no-common-danger" "Das Schiff allein ist bedroht, die Ladung nicht."
    { sacrificeEvent with commonDanger := .no },
  eventCase "not-ordered" "Ein Matrose wirft eigenmächtig Ladung über Bord."
    { sacrificeEvent with orderedByMaster := .no },
  eventCase "not-intentional" "Die Ladung wird im Sturm unbeabsichtigt beschädigt."
    { sacrificeEvent with intentional := .no },
  partyCase "ship-owner" "Die Reederei war beim Havereifall Eigentümerin des Schiffes." shipOwnerParty,
  partyCase "buyer-after-casualty" "Der Käufer erwirbt das Schiff erst nach dem Havereifall."
    { shipOwnerParty with name := "Neue Reederei AG", heldAtCasualty := .no },
  partyCase "crew-member" "Ein Matrose verlangt, Beteiligter zu sein."
    { shipOwnerParty with name := "Matrose Berg", stake := .crewMember },
  faultCase "fault-participant" "Ein Brand entsteht durch Unachtsamkeit des Ladungsabsenders." faultByParticipant,
  faultCase "fault-third" "Ein fremdes Schiff verursacht durch einen Fehler die Gefahr."
    { faultByParticipant with subject := "Kollision durch ein fremdes Schiff", culprit := .third },
  faultCase "fault-no-average" "Der Beteiligte hat die Gefahr verschuldet, die Maßnahme war aber nicht vorsätzlich angeordnet."
    { faultByParticipant with event := { sacrificeEvent with intentional := .no } },
  valuationCase "sacrifice-value" "Ein aufgeopferter Container wird mit seinem Verkehrswert vergütet."
    { damagedValue with subject := "Aufgeopferter Container", kind := .sacrifice, claimed := 80000 },
  valuationCase "sacrifice-wrong" "Für den aufgeopferten Container wird nur der Wertverlust verlangt."
    { damagedValue with subject := "Aufgeopferter Container", kind := .sacrifice, claimed := 30000 },
  valuationCase "damage" "Eine beschädigte Maschine verliert 30.000 an Wert." damagedValue,
  valuationCase "repair" "Die Maschine wurde repariert; die Reparatur kostete 29.000."
    { damagedValue with repaired := .yes, repairCost := 29000, claimed := 29000 },
  valuationCase "freight" "Der Verfrachter schuldet wegen der Aufopferung 12.000 Fracht nicht."
    { damagedValue with subject := "Untergegangene Frachtforderung", kind := .freight, freightNotOwed := 12000, claimed := 12000 },
  valuationCase "purchase" "Die Maschine wurde unmittelbar vor der Reise gekauft; der Rechnungspreis gilt als Verkehrswert."
    { damagedValue with boughtBeforeVoyage := .yes, invoicePrice := 80000 },
  contributorCase "cargo-contributor" "Der Ladungseigner trägt mit Wert und Vergütung bei." cargoContributor,
  contributorCase "crew-contributor" "Ein Besatzungsmitglied mit eigener Ladung soll beitragen."
    { cargoContributor with name := "Matrose Berg", crewOrPassenger := true },
  contributorCase "freight-contributor" "Der Verfrachter trägt mit der Bruttofracht bei."
    { cargoContributor with
        name := "Verfrachter KG", stake := .freightRisk, endValue := 0, grossFreight := 40000, remuneration := 5000,
        claimedBase := 45000 },
  distributionCase "distribution-claim" "Die aufgeopferte Ladung A verliert 100.000 und trägt nur 30.000 selbst." claimDistribution,
  distributionCase "distribution-pay" "Die Reederei trägt 60.000 des Gesamtschadens von 100.000." payDistribution,
  distributionCase "distribution-cap" "Der Beitrag der Frachtforderung wird auf den Wert des Geretteten begrenzt." capDistribution,
  distributionCase "distribution-wrong-share" "Für Ladung A wird ein um einen Euro zu hoher Anteil verlangt."
    { claimDistribution with claimedPart := 30001 },
  pledgeCase "ship-lien" "Der Ladungseigner verlangt vom Gläubiger der Fracht den Beitrag mit Rechten am Schiff."
    { cargoPledge with object := .ship, debtor := .freightCreditor },
  pledgeCase "cargo-pledge" "Der Ladungseigner nimmt die Ladung des Beitragspflichtigen in Anspruch." cargoPledge,
  pledgeCase "ship-against-cargo-owner" "Der Beitrag soll gegen einen Ladungseigner an dem Schiff gesichert werden."
    { cargoPledge with object := .ship, debtor := .cargoOwner },
  pledgeCase "fuel-pledge-third-party" "Der Treibstoff gehört nicht dem Beitragspflichtigen."
    { cargoPledge with object := .fuel, belongsToDebtor := .no, exercisedByReeder := false },
  rankingCase "average-over-older-pledge" "Das Havereipfandrecht trifft auf ein älteres Pfandrecht des Spediteurs." ranking,
  rankingCase "later-average-first" "Das Havereipfandrecht trifft auf ein früher entstandenes Bergungspfandrecht."
    { ranking with second := { otherRight with creditor := "Bergungs GmbH", kind := .salvagePledge, arisen := some (date("2026-05-01")) } },
  rankingCase "simultaneous-average" "Das Havereipfandrecht trifft auf ein am selben Tag entstandenes Bergungspfandrecht."
    { ranking with second := { otherRight with creditor := "Bergungs GmbH", kind := .salvagePledge, arisen := some (date("2026-06-10")) } },
  rankingCase "other-before-average" "Das andere Pfandrecht soll dem Havereipfandrecht vorgehen."
    { ranking with first := otherRight, second := averageRight },
  expiryCase "within-year" "Das Pfandrecht wird innerhalb des Jahres nach dem Havereifall geltend gemacht." expiry,
  expiryCase "expired" "Ein Tag nach Ablauf des Jahres ist das Pfandrecht erloschen."
    { expiry with atTime := ⟨date("2027-06-11"), 0⟩ },
  expiryCase "seizure-preserves" "Die Ladung wird rechtzeitig beschlagnahmt und später versteigert."
    { expiry with atTime := ⟨date("2027-06-11"), 0⟩, seizure := some (date("2027-05-01")), soldInEnforcement := .yes },
  expiryCase "seizure-too-late" "Die Beschlagnahme erfolgt erst nach Fristablauf."
    { expiry with atTime := ⟨date("2027-06-11"), 0⟩, seizure := some (date("2027-06-20")), soldInEnforcement := .yes },
  deliveryCase "delivered-unsettled" "Der Kapitän liefert die Ladung vor Zahlung der Beiträge auf Anweisung des Reeders aus." delivery,
  deliveryCase "delivered-settled" "Die Beiträge sind sichergestellt, der Kapitän liefert aus."
    { delivery with settled := .yes },
  deliveryCase "not-delivered" "Der Kapitän behält die Ladung zurück." { delivery with delivered := false },
  deliveryCase "delivered-without-instruction" "Der Kapitän liefert schuldhaft aus eigenem Entschluss aus."
    { delivery with onReedersInstruction := .no },
  dispacheCase "destination" "Ein Ladungseigner veranlasst die Dispache am Bestimmungsort." dispache,
  dispacheCase "end-port" "Der Bestimmungsort wird nicht erreicht; die Reise endet in Bremerhaven."
    { dispache with destinationReached := false, place := .endPort },
  dispacheCase "wrong-place" "Die Dispache soll am Sitz der Reederei aufgemacht werden."
    { dispache with place := .other },
  dispacheCase "prompt-reeder" "Der Reeder veranlasst die Dispache unverzüglich."
    { dispache with reederInitiatedPromptly := .yes, appointee := .courtExpert },
  dispacheCase "private-expert" "Ein privater Gutachter ohne Bestellung soll die Dispache aufmachen."
    { dispache with appointee := .other, documentsHeld := .no }
]

end Examples

def package : Package :=
  ⟨"general-average", "Große Haverei nach §§ 588–595 HGB", Examples.cases⟩

end GermanLegalLean.HGB.GeneralAverage
