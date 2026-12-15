import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package
import Std.Time.Date.PlainDate

namespace GermanLegalLean.HGB.ShipCollision

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)
open Std.Time (PlainDate)

abbrev liabilitySource := "hgb.570.1.1.reeder-of-causing-ship-liable-for-collision-damage"
abbrev faultSource := "hgb.570.1.2.liability-requires-fault-of-reeder-or-person-under-480"
abbrev ratioSource := "hgb.571.1.1.damages-in-proportion-to-gravity-of-fault"
abbrev equalSource := "hgb.571.1.2.equal-shares-if-no-ratio-can-be-fixed"
abbrev jointSource := "hgb.571.2.1.joint-liability-for-death-and-bodily-injury"
abbrev internalSource := "hgb.571.2.2.internal-shares-under-paragraph-1"
abbrev distantSource := "hgb.572.1.1.sections-570-571-apply-without-collision"
abbrev inlandSource := "hgb.573.1.1.rules-apply-if-an-inland-vessel-is-involved"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-! ### §§ 570, 572, 573: Haftungsgrund -/

inductive Craft where
  | seaShip | inlandShip
  deriving BEq, DecidableEq, Repr

/-- Das verursachende Schiff (`craft`) und das andere beteiligte Schiff (`other`). -/
structure Incident where
  subject : String
  atTime : Moment
  craft : Craft := .seaShip
  other : Craft := .seaShip
  collided : Bool := true
  /-- Manöver, Unterlassung eines Manövers oder Nichtbeachtung einer Schifffahrtsregel. -/
  breach : Evidence := .unknown
  /-- Schaden am anderen Schiff oder an den an Bord befindlichen Personen und Sachen. -/
  damage : Evidence := .unknown
  causedByShip : Evidence := .unknown
  /-- Verschulden des Reeders oder einer in § 480 genannten Person. -/
  fault : Evidence := .unknown
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Incident.scope (a : Incident) (source : String) : Guard := .all [
  .check "Der Unfall ist bezeichnet" (!a.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" a.pinnedVersionApplies [source]]

def Incident.seaShips (a : Incident) : Bool := a.craft == .seaShip && a.other == .seaShip
def Incident.hasInland (a : Incident) : Bool := a.craft == .inlandShip || a.other == .inlandShip

def Incident.harm (a : Incident) (source : String) : Guard := .all [
  .fact "Das Schiff hat den Schaden verursacht" a.causedByShip [source],
  .fact "Am anderen Schiff oder an den Personen und Sachen an Bord ist ein Schaden entstanden" a.damage [source]]

def Incident.collision (a : Incident) (source : String) : Guard := .all [
  a.scope source,
  .check "Es handelt sich um Seeschiffe" a.seaShips,
  .check "Es hat ein Zusammenstoß stattgefunden" a.collided,
  a.harm source]

/-- § 570 Satz 1: Haftungsgrund. -/
def Incident.liability (a : Incident) : Guard := a.collision liabilitySource

/-- § 570 Satz 2: Die Ersatzpflicht tritt nur bei Verschulden ein. -/
def Incident.faultRequired (a : Incident) : Guard := .all [
  a.collision faultSource,
  .fact "Den Reeder oder eine in § 480 genannte Person trifft ein Verschulden" a.fault [faultSource]]

/-- § 572: Schaden ohne Zusammenstoß durch Manöver oder Regelverstoß; §§ 570, 571 gelten entsprechend. -/
def Incident.distant (a : Incident) : Guard := .all [
  a.scope distantSource,
  .check "Es handelt sich um Seeschiffe" a.seaShips,
  .check "Es hat kein Zusammenstoß stattgefunden" (!a.collided),
  .fact "Das Schiff hat ein Manöver ausgeführt oder unterlassen oder eine Schifffahrtsregel nicht beachtet" a.breach [distantSource],
  a.harm distantSource,
  .fact "Den Reeder oder eine in § 480 genannte Person trifft ein Verschulden" a.fault [distantSource]]

/-- § 573: Ist ein Binnenschiff beteiligt, gelten die Vorschriften entsprechend. -/
def Incident.inland (a : Incident) : Guard := .all [
  a.scope inlandSource,
  .check "An dem Unfall ist ein Binnenschiff beteiligt" a.hasInland,
  .any [.check "Es hat ein Zusammenstoß stattgefunden" a.collided,
        .fact "Das Schiff hat ein Manöver ausgeführt oder unterlassen oder eine Schifffahrtsregel nicht beachtet" a.breach [inlandSource]],
  a.harm inlandSource,
  .fact "Den Reeder oder eine in § 480 genannte Person trifft ein Verschulden" a.fault [inlandSource]]

def Incident.findings (a : Incident) : List (Branch String) :=
  let b := branch a.subject a.atTime.tick?
  [b "liability" [liabilitySource] "Der Reeder haftet für den durch den Zusammenstoß verursachten Schaden" a.liability,
   b "fault" [faultSource] "Die Ersatzpflicht tritt ein, weil den Reeder ein Verschulden trifft" a.faultRequired,
   b "distant" [distantSource] "Die §§ 570 und 571 gelten entsprechend, obwohl kein Zusammenstoß stattfand" a.distant,
   b "inland" [inlandSource] "Die Vorschriften gelten entsprechend, weil ein Binnenschiff beteiligt ist" a.inland]

/-! ### § 571: Mitverschulden -/

/-- Beträge in Euro; die Verschuldensgrade sind Gewichte (z. B. 3 : 1). -/
structure Split where
  subject : String
  atTime : Moment
  damage : Nat
  /-- Tod oder Körperverletzung einer an Bord befindlichen Person. -/
  personalInjury : Bool := false
  bothLiable : Evidence := .unknown
  gradeA : Option Nat := none
  gradeB : Option Nat := none
  /-- Vom Beteiligten behaupteter Betrag, den Reeder A leisten muss. -/
  claimed : Nat := 0
  pinnedVersionApplies : Evidence := .unknown
  deriving Repr

def Split.ratioKnown (s : Split) : Bool :=
  match s.gradeA, s.gradeB with
  | some a, some b => a + b > 0
  | _, _ => false

/-- Anteil des Reeders A. shortcut: ganzzahlige Division rundet ab; der Rest fällt Reeder B zu (shareB = damage - shareA). -/
def Split.shareA (s : Split) : Nat :=
  if s.ratioKnown then s.damage * s.gradeA.getD 0 / (s.gradeA.getD 0 + s.gradeB.getD 0) else s.damage / 2

def Split.shareB (s : Split) : Nat := s.damage - s.shareA

def Split.scope (s : Split) (source : String) : Guard := .all [
  .check "Der Fall ist bezeichnet" (!s.subject.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" s.pinnedVersionApplies [source],
  .fact "Die Reeder mehrerer beteiligter Schiffe sind zum Schadensersatz verpflichtet" s.bothLiable [source]]

def Split.ratio (s : Split) : Guard := .all [
  s.scope ratioSource,
  .check "Es geht nicht um Tod oder Körperverletzung" (!s.personalInjury),
  .check "Das Verhältnis der Verschuldensgrade ist feststellbar" s.ratioKnown,
  .check "Der Ersatz entspricht dem Verhältnis der Schwere des Verschuldens" (s.claimed == s.shareA)]

def Split.equal (s : Split) : Guard := .all [
  s.scope equalSource,
  .check "Es geht nicht um Tod oder Körperverletzung" (!s.personalInjury),
  .check "Ein Verhältnis kann nicht festgesetzt werden" (!s.ratioKnown),
  .check "Die Reeder haften zu gleichen Teilen" (s.claimed == s.shareA)]

def Split.joint (s : Split) : Guard := .all [
  s.scope jointSource,
  .check "Es geht um Tod oder Körperverletzung einer Person an Bord" s.personalInjury,
  .check "Jeder Reeder schuldet dem Geschädigten den gesamten Schaden" (s.claimed == s.damage)]

def Split.internal (s : Split) : Guard := .all [
  s.scope internalSource,
  .check "Es geht um Tod oder Körperverletzung einer Person an Bord" s.personalInjury,
  .check "Im Innenverhältnis gilt der Anteil nach Absatz 1" (s.claimed == s.shareA)]

def Split.findings (s : Split) : List (Branch String) :=
  let b := branch s.subject s.atTime.tick?
  [b "ratio" [ratioSource] "Der Reeder haftet im Verhältnis der Schwere seines Verschuldens" s.ratio,
   b "equal" [equalSource] "Mangels feststellbaren Verhältnisses haften die Reeder zu gleichen Teilen" s.equal,
   b "joint" [jointSource] "Die Reeder haften für Tod und Körperverletzung als Gesamtschuldner" s.joint,
   b "internal" [internalSource] "Im Verhältnis zueinander gilt der Anteil nach Absatz 1" s.internal]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-10"), 0⟩

def collision : Incident :=
  { subject := "Zusammenstoß zweier Frachter in der Deutschen Bucht", atTime := evaluation, causedByShip := .yes,
    damage := .yes, fault := .yes, pinnedVersionApplies := .yes }

def nearMiss : Incident :=
  { collision with subject := "Sog eines Containerschiffs beschädigt ein Fischereischiff", collided := false, breach := .yes }

def inlandBarge : Incident :=
  { collision with subject := "Seeschiff rammt Binnenschiff im Hafen", other := .inlandShip }

def split : Split :=
  { subject := "Sachschaden 100.000 Euro, Verschulden 3 : 1", atTime := evaluation, damage := 100000, bothLiable := .yes,
    gradeA := some 3, gradeB := some 1, claimed := 75000, pinnedVersionApplies := .yes }

def equalSplit : Split :=
  { split with subject := "Sachschaden 100.001 Euro, Verhältnis nicht feststellbar", damage := 100001, gradeA := none, gradeB := none, claimed := 50000 }

def injury : Split :=
  { split with subject := "Verletzter Matrose, Schaden 80.000 Euro", damage := 80000, personalInjury := true, claimed := 80000 }

theorem collision_needs_fault_and_causation_and_a_collision_of_sea_ships :
    collision.liability.established ∧ collision.faultRequired.established ∧
    ({ collision with fault := .no } : Incident).liability.established ∧
    !({ collision with fault := .no } : Incident).faultRequired.established ∧
    !({ collision with causedByShip := .no } : Incident).liability.established ∧
    !({ collision with damage := .no } : Incident).liability.established ∧
    !({ collision with collided := false } : Incident).liability.established ∧
    !inlandBarge.liability.established := by
  decide +kernel

theorem distant_damage_needs_a_breach_without_collision :
    nearMiss.distant.established ∧ !nearMiss.liability.established ∧
    !collision.distant.established ∧
    !({ nearMiss with breach := .no } : Incident).distant.established ∧
    !({ nearMiss with fault := .no } : Incident).distant.established ∧
    !({ nearMiss with damage := .unknown } : Incident).distant.established := by
  decide +kernel

theorem an_inland_vessel_extends_the_rules :
    inlandBarge.inland.established ∧
    ({ inlandBarge with collided := false, breach := .yes } : Incident).inland.established ∧
    !collision.inland.established ∧
    !({ inlandBarge with fault := .no } : Incident).inland.established ∧
    !({ inlandBarge with collided := false } : Incident).inland.established := by
  decide +kernel

theorem co_fault_splits_by_gravity_equally_if_unknown_and_jointly_for_personal_injury :
    split.shareA = 75000 ∧ split.shareB = 25000 ∧ split.shareA + split.shareB = split.damage ∧
    split.ratio.established ∧ !split.equal.established ∧
    !({ split with claimed := 50000 } : Split).ratio.established ∧
    equalSplit.shareA = 50000 ∧ equalSplit.shareB = 50001 ∧ equalSplit.equal.established ∧ !equalSplit.ratio.established ∧
    !({ split with gradeA := some 0, gradeB := some 0 } : Split).ratio.established ∧
    injury.joint.established ∧ !injury.ratio.established ∧
    ({ injury with claimed := 60000 } : Split).internal.established ∧
    !({ injury with claimed := 60000 } : Split).joint.established ∧
    !({ split with claimed := 100000, personalInjury := true } : Split).internal.established ∧
    !({ split with bothLiable := .no } : Split).ratio.established := by
  decide +kernel

private def incidentCase (id description : String) (a : Incident) : PackageCase :=
  ⟨"hgb-ship-collision-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Zusammenstoß, Verursachung, Schaden, Verschulden und die Art der Schiffe werden als Belege eingegeben."]⟩

private def splitCase (id description : String) (a : Split) : PackageCase :=
  ⟨"hgb-ship-collision-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Verschuldensgrade werden als Gewichte eingegeben; die Schwere des Verschuldens wird nicht hergeleitet."]⟩

def cases : List PackageCase := [
  incidentCase "collision" "Zwei Seeschiffe stoßen zusammen; den Reeder des verursachenden Schiffs trifft ein Verschulden." collision,
  incidentCase "chance" "Der Zusammenstoß beruht auf höherer Gewalt; ein Verschulden fehlt."
    { collision with fault := .no },
  incidentCase "no-damage" "Beim Zusammenstoß entsteht kein Schaden."
    { collision with damage := .no },
  incidentCase "not-causal" "Das Schiff hat den Schaden nicht verursacht."
    { collision with causedByShip := .no },
  incidentCase "distant" "Ein Schiff beschädigt durch ein Manöver ein anderes, ohne dass es zum Zusammenstoß kommt." nearMiss,
  incidentCase "distant-no-breach" "Ohne Manöver- oder Regelverstoß entsteht ohne Zusammenstoß kein Anspruch."
    { nearMiss with breach := .no },
  incidentCase "inland" "Ein Seeschiff stößt mit einem Binnenschiff zusammen." inlandBarge,
  incidentCase "inland-chance" "Der Zusammenstoß mit dem Binnenschiff geschieht ohne Verschulden."
    { inlandBarge with fault := .no },
  splitCase "ratio" "Der Schaden von 100.000 Euro wird nach Verschulden 3 : 1 verteilt." split,
  splitCase "ratio-wrong" "Reeder A soll nur die Hälfte tragen, obwohl sein Verschulden dreimal so schwer wiegt."
    { split with claimed := 50000 },
  splitCase "equal" "Das Verschuldensverhältnis ist nicht feststellbar; Reeder A trägt die Hälfte." equalSplit,
  splitCase "joint" "Ein Matrose wird verletzt; jeder Reeder schuldet ihm den gesamten Schaden." injury,
  splitCase "internal" "Im Innenverhältnis trägt Reeder A bei Verschulden 3 : 1 drei Viertel des Personenschadens."
    { injury with claimed := 60000 }
]

end Examples

def package : Package :=
  ⟨"ship-collision", "Schiffszusammenstoß nach §§ 570–573 HGB", Examples.cases⟩

end GermanLegalLean.HGB.ShipCollision
