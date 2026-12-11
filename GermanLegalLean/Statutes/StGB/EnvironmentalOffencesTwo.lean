import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.EnvironmentalOffencesTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev plantNuclearSource := "stgb.327.1.1.operate-without-permit"
abbrev plantListedSource := "stgb.327.2.1.listed-plants"
abbrev plantEuSource := "stgb.327.2.2.plant-in-other-member-state"
abbrev plantNegligentNr1Source := "stgb.327.3.1.1.negligent-nuclear"
abbrev plantNegligentNr2Source := "stgb.327.3.1.2.negligent-listed"
abbrev nuclearMaterialSource := "stgb.328.1.1.unauthorised-nuclear-handling"
abbrev nuclearEqualSource := "stgb.328.2.1.equal-acts"
abbrev nuclearEndangerSource := "stgb.328.3.1.endangering-handling"
abbrev nuclearAttemptSource := "stgb.328.4.1.attempt"
abbrev nuclearNegligentSource := "stgb.328.5.1.negligent"
abbrev nuclearExclusionSource := "stgb.328.6.1.exclusion"
abbrev areaOrdinanceSource := "stgb.329.1.1.ordinance-area"
abbrev areaOrderSource := "stgb.329.1.2.enforceable-order"
abbrev areaVehicleSource := "stgb.329.1.3.vehicles-excluded"
abbrev waterAreaSource := "stgb.329.2.1.water-protection-area"
abbrev publicEnterpriseSource := "stgb.329.2.2.public-enterprise"
abbrev natureReserveSource := "stgb.329.3.1.nature-reserve"
abbrev naturaSource := "stgb.329.4.1.natura-2000"
abbrev areaNegligentNr1Source := "stgb.329.5.1.1.negligent-air-water"
abbrev areaNegligentNr2Source := "stgb.329.5.1.2.negligent-nature"
abbrev areaRecklessSource := "stgb.329.6.1.reckless-natura"
abbrev severeSource := "stgb.330.1.1.especially-severe"
abbrev regularSource := "stgb.330.1.2.regular-examples"
abbrev regularNr1Source := "stgb.330.1.2.1.irreversible-damage"
abbrev regularNr2Source := "stgb.330.1.2.2.water-supply"
abbrev regularNr3Source := "stgb.330.1.2.3.protected-species"
abbrev regularNr4Source := "stgb.330.1.2.4.greed"
abbrev dangerSource := "stgb.330.2.1.danger-or-death"
abbrev dangerNr1Source := "stgb.330.2.1.1.danger"
abbrev dangerNr2Source := "stgb.330.2.1.2.death"
abbrev subsidiarySource := "stgb.330.2.1.subsidiary-to-330a"
abbrev minorSource := "stgb.330.3.1.minor-case"
abbrev poisonSource := "stgb.330a.1.1.release-poison"
abbrev poisonDeathSource := "stgb.330a.2.1.death"
abbrev poisonMinorSource := "stgb.330a.3.1.minor-case"
abbrev poisonNegligentSource := "stgb.330a.4.1.negligent-danger"
abbrev poisonRecklessSource := "stgb.330a.5.1.reckless"

/-- § 327 Abs. 1, § 328 Abs. 1 bis 3, § 329 Abs. 3 und 4: Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe. -/
def range5 : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 327 Abs. 2, 3 Nr. 1, § 328 Abs. 5, § 329 Abs. 1 bis 2 und 5 Nr. 2, 6: bis zu drei Jahren. -/
def range3 : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 327 Abs. 3 Nr. 2, § 329 Abs. 5 Nr. 1: bis zu zwei Jahren. -/
def range2 : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- § 330 Abs. 1 Satz 1: sechs Monate bis zehn Jahre. -/
def rangeSevere : Range := { minMonths := 6, maxMonths := 120 }
/-- § 330 Abs. 2 Nr. 1, § 330a Abs. 1 (und minder schwere Fälle des Todes): ein Jahr bis zehn Jahre. -/
def rangeDanger : Range := { minMonths := 12, maxMonths := 120 }
/-- § 330 Abs. 2 Nr. 2, § 330a Abs. 2: nicht unter drei Jahren (bis 15 Jahre). -/
def rangeDeath : Range := { minMonths := 36, maxMonths := 180 }
/-- § 330 Abs. 3, § 330a Abs. 3: minder schwerer Fall der Gefahr, sechs Monate bis fünf Jahre. -/
def rangeMinorDanger : Range := { minMonths := 6, maxMonths := 60 }

/-! ### § 327 -/

structure Plant where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  /-- Die erforderliche Genehmigung (Planfeststellung) liegt vor. -/
  permitted : Evidence := .no
  /-- Eine vollziehbare Untersagung besteht und der Täter handelt ihr zuwider. -/
  ban : Evidence := .no
  /-- Abs. 1: 1 = Nr. 1 (kerntechnische Anlage), 2 = Nr. 2 (Betriebsstätte mit Kernbrennstoffen), 0 = keine. -/
  abs1Kind : Nat := 0
  /-- Betreiben, Innehaben, Abbauen oder wesentliches Ändern. -/
  abs1Done : Evidence := .no
  /-- Abs. 2 Satz 1: Nr. 1 bis 4 als Code 1 bis 4 (Anlagenart), 0 = keine. -/
  abs2Kind : Nat := 0
  operates : Evidence := .no
  /-- Satz 2: Anlage mit gefährlichen Stoffen in einem anderen Mitgliedstaat der EU. -/
  euOperates : Evidence := .no
  /-- Der Betrieb ist geeignet, außerhalb der Anlage Leib oder Leben zu schädigen oder erhebliche Umweltschäden zu bewirken. -/
  euSuitable : Evidence := .no
  deriving Repr

def Plant.unauth (p : Plant) (src : String) : Guard := .any [
  .deny (.fact "Die erforderliche Genehmigung liegt vor" p.permitted [src]),
  .fact "Der Täter handelt einer vollziehbaren Untersagung zuwider" p.ban [src]]

def Plant.abs1Act (p : Plant) : Guard := .all [
  p.unauth plantNuclearSource,
  .check "Die Anlage ist nach Abs. 1 Nr. 1 oder 2 erfasst" (p.abs1Kind == 1 || p.abs1Kind == 2),
  .fact "Der Täter betreibt, innehat, baut ab oder ändert wesentlich" p.abs1Done [plantNuclearSource]]

def Plant.abs2Act (p : Plant) : Guard := .all [
  p.unauth plantListedSource,
  .check "Die Anlage ist nach Abs. 2 Nr. 1 bis 4 erfasst" (1 ≤ p.abs2Kind && p.abs2Kind ≤ 4),
  .fact "Der Täter betreibt die Anlage" p.operates [plantListedSource]]

def Plant.euAct (p : Plant) : Guard := .all [
  p.unauth plantEuSource,
  .fact "Der Täter betreibt die Anlage in einem anderen Mitgliedstaat" p.euOperates [plantEuSource],
  .fact "Der Betrieb ist geeignet, Leib oder Leben oder die Umwelt erheblich zu schädigen" p.euSuitable [plantEuSource]]

def Plant.abs1 (p : Plant) : Guard := .all [.fact "Vorsatz" p.intent [plantNuclearSource], p.abs1Act]
def Plant.abs2 (p : Plant) : Guard := .all [.fact "Vorsatz" p.intent [plantListedSource], p.abs2Act]
def Plant.abs2Eu (p : Plant) : Guard := .all [.fact "Vorsatz" p.intent [plantEuSource], p.euAct]
def Plant.negligentNr1 (p : Plant) : Guard :=
  .all [.fact "Fahrlässigkeit" p.negligent [plantNegligentNr1Source], p.abs1Act]
def Plant.negligentNr2 (p : Plant) : Guard :=
  .all [.fact "Fahrlässigkeit" p.negligent [plantNegligentNr2Source], .any [p.abs2Act, p.euAct]]

def Plant.findings (p : Plant) : List (Branch String) :=
  [⟨"stgb-327-1-nuclear", [plantNuclearSource], p.actor,
     s!"Unerlaubtes Betreiben kerntechnischer Anlagen: {range5.text}", p.abs1, none⟩,
   ⟨"stgb-327-2-listed", [plantListedSource], p.actor,
     s!"Unerlaubtes Betreiben genehmigungsbedürftiger Anlagen: {range3.text}", p.abs2, none⟩,
   ⟨"stgb-327-2-eu", [plantEuSource], p.actor,
     s!"Unerlaubtes Betreiben einer Anlage in einem anderen Mitgliedstaat: {range3.text}", p.abs2Eu, none⟩,
   ⟨"stgb-327-3-nr1", [plantNegligentNr1Source], p.actor,
     s!"Fahrlässige Tat nach Abs. 1: {range3.text}", p.negligentNr1, none⟩,
   ⟨"stgb-327-3-nr2", [plantNegligentNr2Source], p.actor,
     s!"Fahrlässige Tat nach Abs. 2: {range2.text}", p.negligentNr2, none⟩]

/-! ### § 328 -/

structure Nuclear where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  permitted : Evidence := .no
  ban : Evidence := .no
  /-- Abs. 1: 1 = Nr. 1 (Kernbrennstoffe), 2 = Nr. 2 (sonstige radioaktive Stoffe), 0 = keine. -/
  abs1Kind : Nat := 0
  /-- Herstellen, Aufbewahren, Befördern, Bearbeiten, Verarbeiten, sonst Verwenden, Ein- oder Ausführen. -/
  handled : Evidence := .no
  /-- Nr. 2: die Stoffe sind nach Art, Beschaffenheit oder Menge geeignet, Tod, schwere Schäden oder erhebliche Umweltschäden herbeizuführen. -/
  suitable : Evidence := .no
  /-- Abs. 2: Nr. 1 (nicht abgeliefert), 2 (Abgabe an Unberechtigte), 3 (nukleare Explosion), 4 (Verleiten oder Fördern). -/
  abs2Kind : Nat := 0
  abs2Done : Evidence := .no
  /-- Abs. 3: 1 = Nr. 1 (radioaktive oder gefährliche Stoffe beim Betrieb einer Anlage), 2 = Nr. 2 (gefährliche Güter). -/
  abs3Kind : Nat := 0
  adminBreach : Evidence := .yes
  abs3Done : Evidence := .no
  endangered : Evidence := .no
  attemptStarted : Evidence := .no
  deriving Repr

def Nuclear.unauth (n : Nuclear) (src : String) : Guard := .any [
  .deny (.fact "Die erforderliche Genehmigung liegt vor" n.permitted [src]),
  .fact "Der Täter handelt einer vollziehbaren Untersagung zuwider" n.ban [src]]

def Nuclear.abs1Act (n : Nuclear) : Guard := .all [
  n.unauth nuclearMaterialSource,
  .fact "Der Täter stellt her, bewahrt auf, befördert, verarbeitet, verwendet, führt ein oder aus" n.handled [nuclearMaterialSource],
  .any [.check "Es handelt sich um Kernbrennstoffe (Nr. 1)" (n.abs1Kind == 1),
        .all [.check "Es handelt sich um sonstige radioaktive Stoffe (Nr. 2)" (n.abs1Kind == 2),
              .fact "Die Stoffe sind zur Schädigung geeignet" n.suitable [nuclearMaterialSource]]]]

def Nuclear.abs2Act (n : Nuclear) : Guard := .all [
  .check "Eine Handlung nach Abs. 2 Nr. 1 bis 4" (1 ≤ n.abs2Kind && n.abs2Kind ≤ 4),
  .fact "Der Täter begeht die Handlung" n.abs2Done [nuclearEqualSource]]

def Nuclear.abs3Act (n : Nuclear) : Guard := .all [
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" n.adminBreach [nuclearEndangerSource],
  .check "Eine Handlung nach Abs. 3 Nr. 1 oder 2" (n.abs3Kind == 1 || n.abs3Kind == 2),
  .fact "Der Täter lagert, verwendet oder befördert" n.abs3Done [nuclearEndangerSource],
  .fact "Dadurch werden Gesundheit, Tiere, Pflanzen, Gewässer, Luft, Boden oder fremde Sachen von bedeutendem Wert gefährdet" n.endangered [nuclearEndangerSource]]

def Nuclear.abs1 (n : Nuclear) : Guard := .all [.fact "Vorsatz" n.intent [nuclearMaterialSource], n.abs1Act]
def Nuclear.abs2 (n : Nuclear) : Guard := .all [.fact "Vorsatz" n.intent [nuclearEqualSource], n.abs2Act]
def Nuclear.abs3 (n : Nuclear) : Guard := .all [.fact "Vorsatz" n.intent [nuclearEndangerSource], n.abs3Act]

def Nuclear.attemptable (n : Nuclear) : Guard := .any [
  .all [n.unauth nuclearAttemptSource, .check "Abs. 1 Nr. 1 oder 2" (n.abs1Kind == 1 || n.abs1Kind == 2)],
  .check "Abs. 2 Nr. 1 bis 3" (1 ≤ n.abs2Kind && n.abs2Kind ≤ 3),
  .check "Abs. 3 Nr. 1 oder 2" (n.abs3Kind == 1 || n.abs3Kind == 2)]

def Nuclear.attempt (n : Nuclear) : Guard := .all [
  .fact "Vorsatz" n.intent [nuclearAttemptSource],
  .fact "Der Täter setzt zur Tat an" n.attemptStarted [nuclearAttemptSource],
  n.attemptable,
  .check "Es liegt nicht Abs. 2 Nr. 4 vor (Abs. 6)" (n.abs2Kind != 4),
  .deny (.any [n.abs1, n.abs2, n.abs3])]

def Nuclear.negligentOffence (n : Nuclear) : Guard := .all [
  .fact "Fahrlässigkeit" n.negligent [nuclearNegligentSource],
  .any [n.abs1Act, .all [n.abs2Act, .check "Nicht Abs. 2 Nr. 4 (Abs. 6)" (n.abs2Kind != 4)], n.abs3Act]]

def Nuclear.exclusion (n : Nuclear) : Guard := .all [
  .check "Die Tat ist Verleiten oder Fördern nach Abs. 2 Nr. 4" (n.abs2Kind == 4),
  .fact "Der Täter begeht die Handlung" n.abs2Done [nuclearExclusionSource],
  .deny n.attempt, .deny n.negligentOffence]

def Nuclear.findings (n : Nuclear) : List (Branch String) :=
  [⟨"stgb-328-1-material", [nuclearMaterialSource], n.actor,
     s!"Unerlaubter Umgang mit Kernbrennstoffen oder radioaktiven Stoffen: {range5.text}", n.abs1, none⟩,
   ⟨"stgb-328-2-equal", [nuclearEqualSource], n.actor,
     s!"Nichtablieferung, Abgabe an Unberechtigte, nukleare Explosion oder Verleiten: {range5.text}", n.abs2, none⟩,
   ⟨"stgb-328-3-endanger", [nuclearEndangerSource], n.actor,
     s!"Gefährdender Umgang mit Stoffen oder Gütern: {range5.text}", n.abs3, none⟩,
   ⟨"stgb-328-4-attempt", [nuclearAttemptSource], n.actor,
     "Der Versuch ist strafbar", n.attempt, none⟩,
   ⟨"stgb-328-5-negligent", [nuclearNegligentSource], n.actor,
     s!"Fahrlässige Tat: {range3.text}", n.negligentOffence, none⟩,
   ⟨"stgb-328-6-exclusion", [nuclearExclusionSource], n.actor,
     "Versuch und Fahrlässigkeit sind bei Abs. 2 Nr. 4 nicht strafbar", n.exclusion, none⟩]

/-! ### § 329 -/

structure Area where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  reckless : Evidence := .no
  /-- Abs. 1: Gebiet nach einer Rechtsverordnung auf Grund des BImSchG; Anlage wird dort betrieben. -/
  inArea : Evidence := .no
  plantInArea : Evidence := .no
  contraryOrdinance : Evidence := .no
  contraryOrder : Evidence := .no
  vehicle : Evidence := .no
  /-- Abs. 2: Nr. 1 (Anlage), 2 (Rohrleitung), 3 (Abbau) als Code 1 bis 3. -/
  waterKind : Nat := 0
  waterViolation : Evidence := .no
  businessPlant : Evidence := .no
  publicEnterprise : Evidence := .no
  /-- Abs. 3: Nr. 1 bis 8 als Code 1 bis 8. -/
  natureKind : Nat := 0
  natureViolation : Evidence := .no
  /-- Der Schutzzweck wird nicht unerheblich beeinträchtigt. -/
  impaired : Evidence := .no
  /-- Abs. 4: Nr. 1 (Lebensraum einer Art), 2 (Lebensraumtyp). -/
  naturaKind : Nat := 0
  adminBreach : Evidence := .yes
  significantDamage : Evidence := .no
  deriving Repr

def Area.sat1Act (a : Area) : Guard := .all [
  .fact "Das Gebiet ist durch Rechtsverordnung besonders geschützt" a.inArea [areaOrdinanceSource],
  .fact "Der Täter betreibt Anlagen innerhalb des Gebiets" a.plantInArea [areaOrdinanceSource],
  .fact "Das geschieht der Rechtsverordnung zuwider" a.contraryOrdinance [areaOrdinanceSource],
  .deny (.fact "Die Anlage ist ein Fahrzeug (Satz 3)" a.vehicle [areaVehicleSource])]

def Area.sat2Act (a : Area) : Guard := .all [
  .fact "Das Gebiet ist durch Rechtsverordnung besonders geschützt" a.inArea [areaOrderSource],
  .fact "Der Täter betreibt Anlagen innerhalb des Gebiets" a.plantInArea [areaOrderSource],
  .fact "Das geschieht einer vollziehbaren Anordnung zuwider" a.contraryOrder [areaOrderSource],
  .deny (.fact "Die Anlage ist ein Fahrzeug (Satz 3)" a.vehicle [areaVehicleSource])]

def Area.isBusiness (a : Area) : Guard := .any [
  .fact "Die Anlage ist eine betriebliche Anlage" a.businessPlant [waterAreaSource],
  .fact "Die Anlage liegt in einem öffentlichen Unternehmen" a.publicEnterprise [publicEnterpriseSource]]

def Area.abs2Act (a : Area) : Guard := .all [
  .check "Eine Handlung nach Abs. 2 Nr. 1 bis 3" (1 ≤ a.waterKind && a.waterKind ≤ 3),
  .fact "Das geschieht einer Rechtsvorschrift oder vollziehbaren Untersagung zum Schutz des Gebiets zuwider" a.waterViolation [waterAreaSource],
  .any [.check "Keine betriebliche Anlage nach Nr. 1 nötig" (a.waterKind != 1), a.isBusiness]]

def Area.abs3Act (a : Area) : Guard := .all [
  .check "Eine Handlung nach Abs. 3 Nr. 1 bis 8" (1 ≤ a.natureKind && a.natureKind ≤ 8),
  .fact "Das geschieht einer Schutzvorschrift oder vollziehbaren Untersagung zuwider" a.natureViolation [natureReserveSource],
  .fact "Der Schutzzweck wird nicht unerheblich beeinträchtigt" a.impaired [natureReserveSource]]

def Area.abs4Act (a : Area) : Guard := .all [
  .fact "Der Täter verletzt verwaltungsrechtliche Pflichten" a.adminBreach [naturaSource],
  .check "Ein Lebensraum oder Lebensraumtyp nach Abs. 4 Nr. 1 oder 2" (a.naturaKind == 1 || a.naturaKind == 2),
  .fact "Der Lebensraum wird erheblich geschädigt" a.significantDamage [naturaSource]]

def Area.sat1 (a : Area) : Guard := .all [.fact "Vorsatz" a.intent [areaOrdinanceSource], a.sat1Act]
def Area.sat2 (a : Area) : Guard := .all [.fact "Vorsatz" a.intent [areaOrderSource], a.sat2Act]
def Area.vehicleExempt (a : Area) : Guard := .all [
  .fact "Die Anlage ist ein Fahrzeug" a.vehicle [areaVehicleSource],
  .fact "Das Gebiet ist durch Rechtsverordnung besonders geschützt" a.inArea [areaVehicleSource],
  .fact "Der Täter betreibt Anlagen innerhalb des Gebiets" a.plantInArea [areaVehicleSource],
  .deny (.any [a.sat1Act, a.sat2Act])]
def Area.abs2 (a : Area) : Guard := .all [.fact "Vorsatz" a.intent [waterAreaSource], a.abs2Act]
def Area.publicDefinition (a : Area) : Guard :=
  .fact "Die Anlage liegt in einem öffentlichen Unternehmen und gilt als betriebliche Anlage" a.publicEnterprise [publicEnterpriseSource]
def Area.abs3 (a : Area) : Guard := .all [.fact "Vorsatz" a.intent [natureReserveSource], a.abs3Act]
def Area.abs4 (a : Area) : Guard := .all [.fact "Vorsatz" a.intent [naturaSource], a.abs4Act]
def Area.negligentNr1 (a : Area) : Guard := .all [
  .fact "Fahrlässigkeit" a.negligent [areaNegligentNr1Source], .any [a.sat1Act, a.sat2Act, a.abs2Act]]
def Area.negligentNr2 (a : Area) : Guard := .all [
  .fact "Fahrlässigkeit" a.negligent [areaNegligentNr2Source], a.abs3Act]
def Area.recklessNatura (a : Area) : Guard := .all [
  .fact "Leichtfertigkeit" a.reckless [areaRecklessSource], a.abs4Act]

def Area.findings (a : Area) : List (Branch String) :=
  [⟨"stgb-329-1-ordinance", [areaOrdinanceSource], a.actor,
     s!"Betreiben von Anlagen im Schutzgebiet entgegen einer Rechtsverordnung: {range3.text}", a.sat1, none⟩,
   ⟨"stgb-329-1-order", [areaOrderSource], a.actor,
     s!"Betreiben von Anlagen entgegen einer vollziehbaren Anordnung: {range3.text}", a.sat2, none⟩,
   ⟨"stgb-329-1-vehicle", [areaVehicleSource], a.actor,
     "Die Sätze 1 und 2 gelten nicht für Fahrzeuge", a.vehicleExempt, none⟩,
   ⟨"stgb-329-2-water", [waterAreaSource], a.actor,
     s!"Verstoß im Wasser- oder Heilquellenschutzgebiet: {range3.text}", a.abs2, none⟩,
   ⟨"stgb-329-2-public", [publicEnterpriseSource], a.actor,
     "Auch die Anlage in einem öffentlichen Unternehmen ist betriebliche Anlage", a.publicDefinition, none⟩,
   ⟨"stgb-329-3-nature", [natureReserveSource], a.actor,
     s!"Verstoß im Naturschutzgebiet oder Nationalpark: {range5.text}", a.abs3, none⟩,
   ⟨"stgb-329-4-natura", [naturaSource], a.actor,
     s!"Erhebliche Schädigung in einem Natura 2000-Gebiet: {range5.text}", a.abs4, none⟩,
   ⟨"stgb-329-5-nr1", [areaNegligentNr1Source], a.actor,
     s!"Fahrlässige Tat nach Abs. 1 oder 2: {range2.text}", a.negligentNr1, none⟩,
   ⟨"stgb-329-5-nr2", [areaNegligentNr2Source], a.actor,
     s!"Fahrlässige Tat nach Abs. 3: {range3.text}", a.negligentNr2, none⟩,
   ⟨"stgb-329-6-reckless", [areaRecklessSource], a.actor,
     s!"Leichtfertige Tat nach Abs. 4: {range3.text}", a.recklessNatura, none⟩]

/-! ### § 330 -/

structure Severe where
  actor : String
  intent : Evidence := .yes
  /-- Der Tatbestand einer Tat nach §§ 324 bis 329 ist erfüllt. -/
  baseOffence : Evidence := .yes
  /-- Regelbeispiele Nr. 1 bis 4. -/
  irreversible : Evidence := .no
  waterSupply : Evidence := .no
  protectedSpecies : Evidence := .no
  greed : Evidence := .no
  /-- Die Indizwirkung des Regelbeispiels ist bei Gesamtwürdigung widerlegt. -/
  rebutted : Evidence := .no
  /-- Ein nicht benanntes Gewicht begründet einen besonders schweren Fall. -/
  otherSevere : Evidence := .no
  /-- Abs. 2 Nr. 1: Gefahr des Todes oder einer schweren Gesundheitsschädigung eines Menschen oder einer Gesundheitsschädigung vieler. -/
  danger : Evidence := .no
  /-- Abs. 2 Nr. 2: Tod eines Menschen verursacht. -/
  death : Evidence := .no
  /-- Die Tat ist in § 330a Abs. 1 bis 3 mit Strafe bedroht. -/
  covered330a : Evidence := .no
  /-- Minder schwerer Fall. -/
  minor : Evidence := .no
  deriving Repr

def Severe.base (s : Severe) (src : String) : Guard := .all [
  .fact "Vorsatz" s.intent [src],
  .fact "Eine Tat nach §§ 324 bis 329 liegt vor" s.baseOffence [src]]

def Severe.nr1 (s : Severe) : Guard := .fact "Beeinträchtigung kaum oder nur langwierig behebbar (Nr. 1)" s.irreversible [regularNr1Source]
def Severe.nr2 (s : Severe) : Guard := .fact "Gefährdung der öffentlichen Wasserversorgung (Nr. 2)" s.waterSupply [regularNr2Source]
def Severe.nr3 (s : Severe) : Guard := .fact "Nachhaltige Schädigung einer streng geschützten Art (Nr. 3)" s.protectedSpecies [regularNr3Source]
def Severe.nr4 (s : Severe) : Guard := .fact "Gewinnsucht (Nr. 4)" s.greed [regularNr4Source]

def Severe.example (s : Severe) : Guard := .any [s.nr1, s.nr2, s.nr3, s.nr4]

def Severe.regular (s : Severe) : Guard := .all [s.base regularSource, s.example]
def Severe.regularNr (s : Severe) (src : String) (g : Guard) : Guard := .all [s.base src, g]

def Severe.severeCase (s : Severe) : Guard := .all [
  s.base severeSource,
  .any [.all [s.example, .deny (.fact "Die Indizwirkung ist widerlegt" s.rebutted [severeSource])],
        .fact "Ein anderer besonders schwerer Fall liegt vor" s.otherSevere [severeSource]]]

def Severe.abs2Base (s : Severe) (src : String) : Guard := .all [
  s.base src,
  .deny (.fact "Die Tat ist in § 330a Abs. 1 bis 3 mit Strafe bedroht" s.covered330a [src])]

def Severe.abs2 (s : Severe) : Guard := .all [
  s.abs2Base dangerSource,
  .any [.fact "Gefahr (Nr. 1)" s.danger [dangerSource], .fact "Tod (Nr. 2)" s.death [dangerSource]]]
def Severe.abs2Nr1 (s : Severe) : Guard := .all [
  s.abs2Base dangerNr1Source, .fact "Gefahr des Todes oder einer schweren Gesundheitsschädigung (Nr. 1)" s.danger [dangerNr1Source]]
def Severe.abs2Nr2 (s : Severe) : Guard := .all [
  s.abs2Base dangerNr2Source, .fact "Tod eines Menschen verursacht (Nr. 2)" s.death [dangerNr2Source]]
def Severe.subsidiary (s : Severe) : Guard := .all [
  s.base subsidiarySource,
  .any [.fact "Gefahr" s.danger [subsidiarySource], .fact "Tod" s.death [subsidiarySource]],
  .fact "Die Tat ist in § 330a Abs. 1 bis 3 mit Strafe bedroht" s.covered330a [subsidiarySource]]
def Severe.minorCase (s : Severe) : Guard := .all [
  s.abs2Base minorSource,
  .any [.fact "Gefahr" s.danger [minorSource], .fact "Tod" s.death [minorSource]],
  .fact "Ein minder schwerer Fall liegt vor" s.minor [minorSource]]

def Severe.findings (s : Severe) : List (Branch String) :=
  [⟨"stgb-330-1-severe", [severeSource], s.actor,
     s!"Besonders schwerer Fall einer Umweltstraftat: {rangeSevere.text}", s.severeCase, none⟩,
   ⟨"stgb-330-1-regular", [regularSource], s.actor,
     "Ein Regelbeispiel für einen besonders schweren Fall liegt vor", s.regular, none⟩,
   ⟨"stgb-330-1-nr1", [regularNr1Source], s.actor,
     "Regelbeispiel: nicht oder nur schwer behebbare Beeinträchtigung", s.regularNr regularNr1Source s.nr1, none⟩,
   ⟨"stgb-330-1-nr2", [regularNr2Source], s.actor,
     "Regelbeispiel: Gefährdung der öffentlichen Wasserversorgung", s.regularNr regularNr2Source s.nr2, none⟩,
   ⟨"stgb-330-1-nr3", [regularNr3Source], s.actor,
     "Regelbeispiel: nachhaltige Schädigung einer streng geschützten Art", s.regularNr regularNr3Source s.nr3, none⟩,
   ⟨"stgb-330-1-nr4", [regularNr4Source], s.actor,
     "Regelbeispiel: Gewinnsucht", s.regularNr regularNr4Source s.nr4, none⟩,
   ⟨"stgb-330-2-danger", [dangerSource], s.actor,
     s!"Gefahr oder Tod durch eine Umweltstraftat: Gefahr {rangeDanger.text}; Tod {rangeDeath.text}", s.abs2, none⟩,
   ⟨"stgb-330-2-nr1", [dangerNr1Source], s.actor,
     s!"Gefahr des Todes oder einer schweren Gesundheitsschädigung: {rangeDanger.text}", s.abs2Nr1, none⟩,
   ⟨"stgb-330-2-nr2", [dangerNr2Source], s.actor,
     s!"Tod eines Menschen verursacht: {rangeDeath.text}", s.abs2Nr2, none⟩,
   ⟨"stgb-330-2-subsidiary", [subsidiarySource], s.actor,
     "Abs. 2 tritt hinter § 330a Abs. 1 bis 3 zurück", s.subsidiary, none⟩,
   ⟨"stgb-330-3-minor", [minorSource], s.actor,
     s!"Minder schwerer Fall: Gefahr {rangeMinorDanger.text}; Tod {rangeDanger.text}", s.minorCase, none⟩]

/-! ### § 330a -/

structure Poison where
  actor : String
  intent : Evidence := .yes
  negligent : Evidence := .no
  reckless : Evidence := .no
  /-- Stoffe, die Gifte enthalten oder hervorbringen können, werden verbreitet oder freigesetzt. -/
  spreads : Evidence := .no
  /-- Gefahr des Todes oder einer schweren Gesundheitsschädigung eines Menschen oder einer Gesundheitsschädigung vieler. -/
  danger : Evidence := .no
  death : Evidence := .no
  minor : Evidence := .no
  deriving Repr

def Poison.act (p : Poison) (src : String) : Guard := .all [
  .fact "Der Täter verbreitet oder setzt giftige Stoffe frei" p.spreads [src],
  .fact "Dadurch entsteht die Gefahr des Todes, einer schweren oder einer Massen-Gesundheitsschädigung" p.danger [src]]

def Poison.abs1 (p : Poison) : Guard := .all [.fact "Vorsatz" p.intent [poisonSource], p.act poisonSource]
def Poison.abs2 (p : Poison) : Guard := .all [
  .fact "Vorsatz" p.intent [poisonDeathSource], p.act poisonDeathSource,
  .fact "Der Täter verursacht den Tod eines anderen Menschen" p.death [poisonDeathSource]]
def Poison.abs3 (p : Poison) : Guard := .all [
  .fact "Vorsatz" p.intent [poisonMinorSource], p.act poisonMinorSource,
  .fact "Ein minder schwerer Fall liegt vor" p.minor [poisonMinorSource]]
def Poison.abs4 (p : Poison) : Guard := .all [
  .fact "Fahrlässigkeit" p.negligent [poisonNegligentSource], p.act poisonNegligentSource,
  .deny (.fact "Vorsatz" p.intent [poisonNegligentSource])]
def Poison.abs5 (p : Poison) : Guard := .all [
  .fact "Leichtfertigkeit" p.reckless [poisonRecklessSource],
  .fact "Fahrlässigkeit hinsichtlich der Gefahr" p.negligent [poisonRecklessSource],
  p.act poisonRecklessSource]

def Poison.findings (p : Poison) : List (Branch String) :=
  [⟨"stgb-330a-1-poison", [poisonSource], p.actor,
     s!"Schwere Gefährdung durch Freisetzen von Giften: {rangeDanger.text}", p.abs1, none⟩,
   ⟨"stgb-330a-2-death", [poisonDeathSource], p.actor,
     s!"Tod eines Menschen verursacht: {rangeDeath.text}", p.abs2, none⟩,
   ⟨"stgb-330a-3-minor", [poisonMinorSource], p.actor,
     s!"Minder schwerer Fall: Gefahr {rangeMinorDanger.text}; Tod {rangeDanger.text}", p.abs3, none⟩,
   ⟨"stgb-330a-4-negligent", [poisonNegligentSource], p.actor,
     s!"Fahrlässig verursachte Gefahr: {range5.text}", p.abs4, none⟩,
   ⟨"stgb-330a-5-reckless", [poisonRecklessSource], p.actor,
     s!"Leichtfertige Handlung und fahrlässige Gefahr: {range3.text}", p.abs5, none⟩]

namespace Examples

def op : Plant := { actor := "Ida Kern" }
def nuc : Nuclear := { actor := "Max Strahl" }
def reg : Area := { actor := "Tom Wald" }
def sev : Severe := { actor := "Eva Gift" }
def poi : Poison := { actor := "Jan Dampf" }

theorem plant_needs_missing_permit_or_enforceable_ban :
    ({ op with abs1Kind := 1, abs1Done := .yes } : Plant).abs1.established ∧
    ({ op with abs1Kind := 2, abs1Done := .yes, permitted := .yes } : Plant).abs1.established false ∧
    ({ op with abs1Kind := 2, abs1Done := .yes, permitted := .yes, ban := .yes } : Plant).abs1.established ∧
    ({ op with abs1Kind := 1 } : Plant).abs1.established false ∧
    ({ op with abs2Kind := 3, operates := .yes } : Plant).abs2.established ∧
    ({ op with abs2Kind := 1, operates := .yes, permitted := .yes } : Plant).abs2.established false ∧
    ({ op with abs2Kind := 5, operates := .yes } : Plant).abs2.established false ∧
    ({ op with euOperates := .yes, euSuitable := .yes } : Plant).abs2Eu.established ∧
    ({ op with euOperates := .yes } : Plant).abs2Eu.established false ∧
    ({ op with intent := .no, negligent := .yes, abs1Kind := 1, abs1Done := .yes } : Plant).negligentNr1.established ∧
    ({ op with intent := .no, negligent := .yes, abs1Kind := 1, abs1Done := .yes } : Plant).abs1.established false ∧
    ({ op with intent := .no, negligent := .yes, abs2Kind := 2, operates := .yes } : Plant).negligentNr2.established ∧
    range5.maxMonths = 60 ∧ range3.maxMonths = 36 ∧ range2.maxMonths = 24 := by decide

theorem nuclear_handling_needs_permit_absent_and_attempt_and_exclusion_rules :
    ({ nuc with abs1Kind := 1, handled := .yes } : Nuclear).abs1.established ∧
    ({ nuc with abs1Kind := 2, handled := .yes } : Nuclear).abs1.established false ∧
    ({ nuc with abs1Kind := 2, handled := .yes, suitable := .yes } : Nuclear).abs1.established ∧
    ({ nuc with abs1Kind := 1, handled := .yes, permitted := .yes } : Nuclear).abs1.established false ∧
    ({ nuc with abs2Kind := 1, abs2Done := .yes } : Nuclear).abs2.established ∧
    ({ nuc with abs3Kind := 1, abs3Done := .yes, endangered := .yes } : Nuclear).abs3.established ∧
    ({ nuc with abs3Kind := 2, abs3Done := .yes } : Nuclear).abs3.established false ∧
    ({ nuc with abs3Kind := 2, abs3Done := .yes, endangered := .yes, adminBreach := .no } : Nuclear).abs3.established false ∧
    ({ nuc with abs1Kind := 1, attemptStarted := .yes } : Nuclear).attempt.established ∧
    ({ nuc with abs1Kind := 1, handled := .yes, attemptStarted := .yes } : Nuclear).attempt.established false ∧
    ({ nuc with abs2Kind := 4, abs2Done := .yes, attemptStarted := .yes } : Nuclear).attempt.established false ∧
    ({ nuc with intent := .no, negligent := .yes, abs1Kind := 1, handled := .yes } : Nuclear).negligentOffence.established ∧
    ({ nuc with intent := .no, negligent := .yes, abs2Kind := 4, abs2Done := .yes } : Nuclear).negligentOffence.established false ∧
    ({ nuc with intent := .no, negligent := .yes, abs2Kind := 4, abs2Done := .yes } : Nuclear).exclusion.established := by decide

theorem protected_areas_need_a_violation_and_vehicles_are_excluded :
    ({ reg with inArea := .yes, plantInArea := .yes, contraryOrdinance := .yes } : Area).sat1.established ∧
    ({ reg with inArea := .yes, plantInArea := .yes, contraryOrder := .yes } : Area).sat2.established ∧
    ({ reg with inArea := .yes, plantInArea := .yes } : Area).sat1.established false ∧
    ({ reg with inArea := .yes, plantInArea := .yes, contraryOrdinance := .yes, vehicle := .yes } : Area).sat1.established false ∧
    ({ reg with inArea := .yes, plantInArea := .yes, contraryOrdinance := .yes, vehicle := .yes } : Area).vehicleExempt.established ∧
    ({ reg with waterKind := 2, waterViolation := .yes } : Area).abs2.established ∧
    ({ reg with waterKind := 1, waterViolation := .yes } : Area).abs2.established false ∧
    ({ reg with waterKind := 1, waterViolation := .yes, publicEnterprise := .yes } : Area).abs2.established ∧
    ({ reg with waterKind := 1, waterViolation := .yes, publicEnterprise := .yes } : Area).publicDefinition.established ∧
    ({ reg with natureKind := 5, natureViolation := .yes, impaired := .yes } : Area).abs3.established ∧
    ({ reg with natureKind := 5, natureViolation := .yes } : Area).abs3.established false ∧
    ({ reg with naturaKind := 1, significantDamage := .yes } : Area).abs4.established ∧
    ({ reg with naturaKind := 1, significantDamage := .yes, adminBreach := .no } : Area).abs4.established false ∧
    ({ reg with intent := .no, negligent := .yes, waterKind := 3, waterViolation := .yes } : Area).negligentNr1.established ∧
    ({ reg with intent := .no, negligent := .yes, natureKind := 8, natureViolation := .yes, impaired := .yes } : Area).negligentNr2.established ∧
    ({ reg with intent := .no, reckless := .yes, naturaKind := 2, significantDamage := .yes } : Area).recklessNatura.established ∧
    range2.maxMonths = 24 ∧ range3.maxMonths = 36 := by decide

theorem regular_examples_need_a_base_offence_and_can_be_rebutted :
    ({ sev with greed := .yes } : Severe).severeCase.established ∧
    ({ sev with greed := .yes } : Severe).regular.established ∧
    (({ sev with irreversible := .yes } : Severe).regularNr regularNr1Source ({ sev with irreversible := .yes } : Severe).nr1).established ∧
    ({ sev with greed := .yes, baseOffence := .no } : Severe).severeCase.established false ∧
    ({ sev with greed := .yes, baseOffence := .no } : Severe).regular.established false ∧
    ({ sev with greed := .yes, intent := .no } : Severe).severeCase.established false ∧
    ({ sev with greed := .yes, rebutted := .yes } : Severe).regular.established ∧
    ({ sev with greed := .yes, rebutted := .yes } : Severe).severeCase.established false ∧
    ({ sev with otherSevere := .yes } : Severe).severeCase.established ∧
    sev.severeCase.established false ∧
    rangeSevere.minMonths = 6 ∧ rangeSevere.maxMonths = 120 := by decide

theorem danger_and_death_qualify_unless_330a_applies :
    ({ sev with danger := .yes } : Severe).abs2.established ∧
    ({ sev with danger := .yes } : Severe).abs2Nr1.established ∧
    ({ sev with danger := .yes } : Severe).abs2Nr2.established false ∧
    ({ sev with death := .yes } : Severe).abs2Nr2.established ∧
    ({ sev with danger := .yes, covered330a := .yes } : Severe).abs2.established false ∧
    ({ sev with danger := .yes, covered330a := .yes } : Severe).subsidiary.established ∧
    ({ sev with danger := .yes, baseOffence := .no } : Severe).abs2.established false ∧
    ({ sev with danger := .yes, minor := .yes } : Severe).minorCase.established ∧
    ({ sev with danger := .yes } : Severe).minorCase.established false ∧
    rangeDanger.maxMonths = 120 ∧ rangeDeath.minMonths = 36 ∧ rangeMinorDanger.maxMonths = 60 := by decide

theorem poison_release_needs_danger_and_scales_with_fault_and_death :
    ({ poi with spreads := .yes, danger := .yes } : Poison).abs1.established ∧
    ({ poi with spreads := .yes } : Poison).abs1.established false ∧
    ({ poi with spreads := .yes, danger := .yes, death := .yes } : Poison).abs2.established ∧
    ({ poi with spreads := .yes, danger := .yes } : Poison).abs2.established false ∧
    ({ poi with spreads := .yes, danger := .yes, minor := .yes } : Poison).abs3.established ∧
    ({ poi with intent := .no, negligent := .yes, spreads := .yes, danger := .yes } : Poison).abs4.established ∧
    ({ poi with negligent := .yes, spreads := .yes, danger := .yes } : Poison).abs4.established false ∧
    ({ poi with intent := .no, reckless := .yes, negligent := .yes, spreads := .yes, danger := .yes } : Poison).abs5.established ∧
    ({ poi with intent := .no, reckless := .yes, spreads := .yes, danger := .yes } : Poison).abs5.established false ∧
    range5.maxMonths = 60 ∧ range3.maxMonths = 36 := by decide

private def pla (id description : String) (p : Plant) : PackageCase :=
  ⟨"stgb-" ++ id, description, p.findings, none, [],
    ["Genehmigung, vollziehbare Untersagung, Anlagenart, Betrieb, Eignung zur Schädigung und Verschuldensgrad sind festgestellt."]⟩

private def nuk (id description : String) (n : Nuclear) : PackageCase :=
  ⟨"stgb-" ++ id, description, n.findings, none, [],
    ["Genehmigung, Untersagung, Stoffart, Umgang, Eignung, Pflichtverletzung, Gefährdung und Verschuldensgrad sind festgestellt."]⟩

private def are (id description : String) (a : Area) : PackageCase :=
  ⟨"stgb-" ++ id, description, a.findings, none, [],
    ["Schutzgebiet, Verstoß gegen Rechtsvorschrift oder Untersagung, Handlungsart, Beeinträchtigung und Verschuldensgrad sind festgestellt."]⟩

private def sv (id description : String) (s : Severe) : PackageCase :=
  ⟨"stgb-" ++ id, description, s.findings, none, [],
    ["Grunddelikt nach §§ 324 bis 329, Regelbeispiele, Gefahr, Tod und die Anwendbarkeit des § 330a sind festgestellt."]⟩

private def poa (id description : String) (p : Poison) : PackageCase :=
  ⟨"stgb-" ++ id, description, p.findings, none, [],
    ["Freisetzen giftiger Stoffe, Gefahr, Tod, minder schwerer Fall und Verschuldensgrad sind festgestellt."]⟩

def cases : List PackageCase := [
  pla "327-nuclear-no-permit" "Kern betreibt ohne Genehmigung eine kerntechnische Anlage."
    { op with abs1Kind := 1, abs1Done := .yes },
  pla "327-permit" "Kern betreibt die kerntechnische Anlage mit der erforderlichen Genehmigung."
    { op with abs1Kind := 1, abs1Done := .yes, permitted := .yes },
  pla "327-listed-plant" "Kern betreibt ohne Genehmigung eine Abfallentsorgungsanlage."
    { op with abs2Kind := 3, operates := .yes },
  pla "327-ban-enforceable" "Kern betreibt eine genehmigte Anlage weiter, obwohl der Betrieb vollziehbar untersagt ist."
    { op with abs2Kind := 1, operates := .yes, permitted := .yes, ban := .yes },
  pla "327-ban-not-enforceable" "Kern betreibt die genehmigte Anlage weiter; die Untersagung ist nicht vollziehbar."
    { op with abs2Kind := 1, operates := .yes, permitted := .yes },
  pla "327-eu-plant" "Kern betreibt ohne Genehmigung eine Anlage mit gefährlichen Stoffen in Polen, die Leib und Leben außerhalb gefährdet."
    { op with euOperates := .yes, euSuitable := .yes },
  pla "327-negligent-nuclear" "Kern ändert aus Unachtsamkeit eine kerntechnische Anlage wesentlich ohne Genehmigung."
    { op with intent := .no, negligent := .yes, abs1Kind := 1, abs1Done := .yes },
  pla "327-negligent-listed" "Kern betreibt fahrlässig ohne Genehmigung eine Abwasserbehandlungsanlage."
    { op with intent := .no, negligent := .yes, abs2Kind := 4, operates := .yes },
  nuk "328-nuclear-fuel" "Strahl lagert ohne Genehmigung Kernbrennstoffe."
    { nuc with abs1Kind := 1, handled := .yes },
  nuk "328-radioactive-suitable" "Strahl führt ohne Genehmigung große Mengen strahlender Stoffe aus, die Tod oder schwere Schäden bewirken können."
    { nuc with abs1Kind := 2, handled := .yes, suitable := .yes },
  nuk "328-radioactive-harmless" "Strahl verwendet ohne Genehmigung eine kleine Menge radioaktiver Stoffe, die nicht zur Schädigung geeignet ist."
    { nuc with abs1Kind := 2, handled := .yes },
  nuk "328-permit" "Strahl verwendet Kernbrennstoffe mit Genehmigung."
    { nuc with abs1Kind := 1, handled := .yes, permitted := .yes },
  nuk "328-delivery-failure" "Strahl liefert Kernbrennstoffe trotz Ablieferungspflicht nicht unverzüglich ab."
    { nuc with abs2Kind := 1, abs2Done := .yes },
  nuk "328-hazardous-plant" "Strahl lagert beim Betrieb einer Anlage unter Pflichtverletzung gefährliche Stoffe und gefährdet das Grundwasser."
    { nuc with abs3Kind := 1, abs3Done := .yes, endangered := .yes },
  nuk "328-no-endangerment" "Strahl verpackt gefährliche Güter pflichtwidrig, es entsteht aber keine Gefährdung."
    { nuc with abs3Kind := 2, abs3Done := .yes },
  nuk "328-attempt" "Strahl setzt zur Beförderung ungenehmigter Kernbrennstoffe an, wird aber vorher gestoppt."
    { nuc with abs1Kind := 1, attemptStarted := .yes },
  nuk "328-negligent" "Strahl bewahrt aus Nachlässigkeit ohne Genehmigung Kernbrennstoffe auf."
    { nuc with intent := .no, negligent := .yes, abs1Kind := 1, handled := .yes },
  nuk "328-incitement" "Strahl verleitet einen anderen zu einer nuklearen Explosion; Versuch und Fahrlässigkeit sind bei Nr. 4 nicht strafbar."
    { nuc with intent := .no, negligent := .yes, abs2Kind := 4, abs2Done := .yes, attemptStarted := .yes },
  are "329-air-ordinance" "Wald betreibt im Smog-Gebiet eine Anlage entgegen der Rechtsverordnung."
    { reg with inArea := .yes, plantInArea := .yes, contraryOrdinance := .yes },
  are "329-air-order" "Wald betreibt im Smog-Gebiet eine Anlage entgegen einer vollziehbaren Anordnung."
    { reg with inArea := .yes, plantInArea := .yes, contraryOrder := .yes },
  are "329-vehicle" "Wald fährt im Smog-Gebiet mit einem Kraftfahrzeug; Satz 3 nimmt Fahrzeuge aus."
    { reg with inArea := .yes, plantInArea := .yes, contraryOrdinance := .yes, vehicle := .yes },
  are "329-water-area" "Wald baut im Wasserschutzgebiet gewerblich Kies ab, obwohl es untersagt ist."
    { reg with waterKind := 3, waterViolation := .yes },
  are "329-public-enterprise" "Wald betreibt in einem öffentlichen Unternehmen im Wasserschutzgebiet verbotswidrig eine Anlage für wassergefährdende Stoffe."
    { reg with waterKind := 1, waterViolation := .yes, publicEnterprise := .yes },
  are "329-private-plant" "Wald betreibt außerhalb von Gewerbe und Unternehmen privat eine Anlage im Wasserschutzgebiet."
    { reg with waterKind := 1, waterViolation := .yes },
  are "329-nature-reserve" "Wald rodet im Naturschutzgebiet verbotswidrig Wald und beeinträchtigt den Schutzzweck erheblich."
    { reg with natureKind := 5, natureViolation := .yes, impaired := .yes },
  are "329-nature-trivial" "Wald rodet im Naturschutzgebiet verbotswidrig einen Streifen, der den Schutzzweck nicht erheblich berührt."
    { reg with natureKind := 5, natureViolation := .yes },
  are "329-natura-2000" "Wald schädigt unter Pflichtverletzung einen maßgeblichen Lebensraum im Natura 2000-Gebiet erheblich."
    { reg with naturaKind := 1, significantDamage := .yes },
  are "329-negligent-water" "Wald betreibt fahrlässig eine Rohrleitung im Wasserschutzgebiet verbotswidrig."
    { reg with intent := .no, negligent := .yes, waterKind := 2, waterViolation := .yes },
  are "329-negligent-nature" "Wald lässt fahrlässig im Naturschutzgebiet Moore entwässern."
    { reg with intent := .no, negligent := .yes, natureKind := 4, natureViolation := .yes, impaired := .yes },
  are "329-reckless-natura" "Wald schädigt leichtfertig einen Lebensraumtyp im Natura 2000-Gebiet."
    { reg with intent := .no, reckless := .yes, naturaKind := 2, significantDamage := .yes },
  sv "330-greed" "Gift verunreinigt aus Gewinnsucht vorsätzlich ein Gewässer (§ 324)."
    { sev with greed := .yes },
  sv "330-irreversible" "Gift verunreinigt vorsätzlich den Boden so, dass der Schaden erst nach Jahrzehnten behebbar ist."
    { sev with irreversible := .yes },
  sv "330-water-supply" "Gift gefährdet durch eine Verunreinigung die öffentliche Wasserversorgung."
    { sev with waterSupply := .yes },
  sv "330-species" "Gift schädigt nachhaltig einen Bestand einer streng geschützten Art."
    { sev with protectedSpecies := .yes },
  sv "330-no-base-offence" "Gift handelt aus Gewinnsucht, erfüllt aber keinen Tatbestand der §§ 324 bis 329."
    { sev with greed := .yes, baseOffence := .no },
  sv "330-rebutted" "Gift handelt aus Gewinnsucht, die Indizwirkung ist wegen des geringen Gewichts im Einzelfall widerlegt."
    { sev with greed := .yes, rebutted := .yes },
  sv "330-danger" "Gift bringt durch Abfallablagerung einen Menschen in die Gefahr einer schweren Gesundheitsschädigung."
    { sev with danger := .yes },
  sv "330-death" "Gift verursacht durch eine Umweltstraftat den Tod eines Menschen."
    { sev with death := .yes },
  sv "330-poison-priority" "Gift bringt Menschen durch Freisetzen von Giften in Lebensgefahr; § 330a geht § 330 Abs. 2 vor."
    { sev with danger := .yes, covered330a := .yes },
  sv "330-minor-danger" "Gift gefährdet einen Menschen, der Fall ist aber minder schwer."
    { sev with danger := .yes, minor := .yes },
  poa "330a-poison" "Dampf setzt Giftgas frei und bringt Anwohner in die Gefahr schwerer Gesundheitsschäden."
    { poi with spreads := .yes, danger := .yes },
  poa "330a-no-danger" "Dampf setzt giftige Stoffe frei, eine Gefahr für Menschen entsteht nicht."
    { poi with spreads := .yes },
  poa "330a-death" "Dampf setzt Gift frei; ein Anwohner stirbt."
    { poi with spreads := .yes, danger := .yes, death := .yes },
  poa "330a-minor" "Dampf setzt Gift frei, der Fall ist wegen geringer Dosis minder schwer."
    { poi with spreads := .yes, danger := .yes, minor := .yes },
  poa "330a-negligent-danger" "Dampf setzt vorsätzlich Stoffe frei, führt die Gefahr aber nur fahrlässig herbei."
    { poi with intent := .no, negligent := .yes, spreads := .yes, danger := .yes },
  poa "330a-reckless" "Dampf handelt leichtfertig und verursacht die Gefahr fahrlässig."
    { poi with intent := .no, reckless := .yes, negligent := .yes, spreads := .yes, danger := .yes }
]

end Examples

def package : Package := ⟨"environmental-offences-2","Umweltstraftaten, zweiter Teil: Anlagen, radioaktive und gefährliche Stoffe, Schutzgebiete, besonders schwere Fälle und Freisetzen von Giften nach §§ 327 bis 330a StGB",Examples.cases⟩

end GermanLegalLean.StGB.EnvironmentalOffencesTwo
