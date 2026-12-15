import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.RailAirInterference

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev sAbs1 := "stgb.315.1.1.impairing-rail-suspension-ship-or-air-traffic-safety"
abbrev sNr1 := "stgb.315.1.1.1.destroying-damaging-or-removing-facilities-or-vehicles"
abbrev sNr2 := "stgb.315.1.1.2.creating-obstacles"
abbrev sNr3 := "stgb.315.1.1.3.giving-false-signs-or-signals"
abbrev sNr4 := "stgb.315.1.1.4.similar-equally-dangerous-intervention"
abbrev sDanger := "stgb.315.1.1.endangering-a-person-or-a-thing-of-significant-value"
abbrev sPenalty := "stgb.315.1.1.punishment-six-months-to-ten-years"
abbrev sAttempt := "stgb.315.2.1.attempt-is-punishable"
abbrev sQual := "stgb.315.3.1.not-below-one-year-for-the-qualifying-features"
abbrev sQualNr1 := "stgb.315.3.1.1.intent-to-cause-an-accident-or-to-enable-or-cover-an-offence"
abbrev sQualA := "stgb.315.3.1.1.a.intent-to-cause-an-accident"
abbrev sQualB := "stgb.315.3.1.1.b.intent-to-enable-or-cover-another-offence"
abbrev sQualNr2 := "stgb.315.3.1.2.severe-harm-to-a-person-or-harm-to-many-people"
abbrev sMinor1 := "stgb.315.4.1.minor-case-of-paragraph-1"
abbrev sMinor3 := "stgb.315.4.1.minor-case-of-paragraph-3"
abbrev sNeg5 := "stgb.315.5.1.negligently-caused-danger"
abbrev sNeg6 := "stgb.315.6.1.negligent-act-and-negligently-caused-danger"

/-- § 315 Abs. 1: sechs Monate bis zehn Jahre. -/
def basicRange : Range := { minMonths := 6, maxMonths := 120 }
/-- § 315 Abs. 3: nicht unter einem Jahr. -/
def qualifiedRange : Range := { minMonths := 12 }
/-- § 315 Abs. 4 Alt. 1: drei Monate bis fünf Jahre. -/
def minorBasicRange : Range := { minMonths := 3, maxMonths := 60 }
/-- § 315 Abs. 4 Alt. 2: sechs Monate bis fünf Jahre. -/
def minorQualifiedRange : Range := { minMonths := 6, maxMonths := 60 }
/-- § 315 Abs. 5: bis zu fünf Jahren oder Geldstrafe. -/
def negligentDangerRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 315 Abs. 6: bis zu zwei Jahren oder Geldstrafe. -/
def negligentBothRange : Range := { maxMonths := 24, fineMaxRates := some 360 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Handlung. -/
  intent : Evidence := .unknown
  negligent : Evidence := .unknown
  dangerIntent : Evidence := .unknown
  negligentDanger : Evidence := .unknown
  -- Verkehrsart und Beeinträchtigung
  rail : Evidence := .unknown
  suspension : Evidence := .unknown
  ship : Evidence := .unknown
  air : Evidence := .unknown
  impaired : Evidence := .unknown
  -- Tathandlungen
  facility : Evidence := .unknown
  destroys : Evidence := .unknown
  damages : Evidence := .unknown
  removes : Evidence := .unknown
  obstacle : Evidence := .unknown
  falseSignal : Evidence := .unknown
  similar : Evidence := .unknown
  -- konkrete Gefahr
  lifeDanger : Evidence := .unknown
  thingDanger : Evidence := .unknown
  -- Versuch
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- Abs. 3, 4
  accidentAim : Evidence := .unknown
  enableAim : Evidence := .unknown
  coverAim : Evidence := .unknown
  severeHarm : Evidence := .unknown
  massHarm : Evidence := .unknown
  negligentConsequence : Evidence := .unknown
  minor : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz hinsichtlich der Handlung" h.intent s
def Act.fahrl (h : Act) (s : String) : Guard := f "Fahrlässigkeit hinsichtlich der Handlung" h.negligent s
def Act.dolusDanger (h : Act) (s : String) : Guard := f "Vorsatz hinsichtlich der Gefahr" h.dangerIntent s
def Act.fahrlDanger (h : Act) (s : String) : Guard := f "Die Gefahr wird fahrlässig verursacht" h.negligentDanger s

def Act.kind (h : Act) (s : String) : Guard := .all [
  f "Die Sicherheit des Verkehrs wird beeinträchtigt" h.impaired s,
  .any [f "Schienenbahnverkehr" h.rail s, f "Schwebebahnverkehr" h.suspension s,
    f "Schiffsverkehr" h.ship s, f "Luftverkehr" h.air s]]
def Act.nr1 (h : Act) (s : String) : Guard := .all [
  f "Anlagen oder Beförderungsmittel" h.facility s,
  .any [f "Zerstört" h.destroys s, f "Beschädigt" h.damages s, f "Beseitigt" h.removes s]]
def Act.nr2 (h : Act) (s : String) : Guard := f "Bereitet Hindernisse" h.obstacle s
def Act.nr3 (h : Act) (s : String) : Guard := f "Gibt falsche Zeichen oder Signale" h.falseSignal s
def Act.nr4 (h : Act) (s : String) : Guard := f "Nimmt einen ähnlichen, ebenso gefährlichen Eingriff vor" h.similar s
def Act.conduct (h : Act) (s : String) : Guard := .any [h.nr1 s, h.nr2 s, h.nr3 s, h.nr4 s]
def Act.danger (h : Act) (s : String) : Guard := .any [
  f "Gefahr für Leib oder Leben eines anderen Menschen" h.lifeDanger s,
  f "Gefahr für fremde Sachen von bedeutendem Wert" h.thingDanger s]
def Act.abs1 (h : Act) (s : String) : Guard := .all [h.vors s, h.kind s, h.conduct s, h.dolusDanger s, h.danger s]
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestellte fehlende Vollendung. -/
def Act.attempt (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will den Eingriff mit Gefährdung begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat nach Absatz 1 ist vollendet" h.completed s)]
def Act.aimA (h : Act) (s : String) : Guard := f "Absicht, einen Unglücksfall herbeizuführen" h.accidentAim s
def Act.aimB (h : Act) (s : String) : Guard := .any [
  f "Absicht, eine andere Straftat zu ermöglichen" h.enableAim s,
  f "Absicht, eine andere Straftat zu verdecken" h.coverAim s]
def Act.aim (h : Act) (s : String) : Guard := .any [h.aimA s, h.aimB s]
def Act.harm (h : Act) (s : String) : Guard := .all [.any [
  f "Schwere Gesundheitsschädigung eines anderen Menschen" h.severeHarm s,
  f "Gesundheitsschädigung einer großen Zahl von Menschen" h.massHarm s],
  f "Wenigstens fahrlässig verursacht (§ 18)" h.negligentConsequence s]
def Act.abs3 (h : Act) (s : String) : Guard := .all [h.abs1 s, .any [h.aim s, h.harm s]]
def Act.minorBasic (h : Act) (s : String) : Guard := .all [h.abs1 s, .neg (h.abs3 s),
  f "Minder schwerer Fall" h.minor s]
def Act.minorQualified (h : Act) (s : String) : Guard := .all [h.abs3 s, f "Minder schwerer Fall" h.minor s]
def Act.abs5 (h : Act) (s : String) : Guard := .all [h.vors s, h.kind s, h.conduct s,
  .neg (h.dolusDanger s), h.fahrlDanger s, h.danger s]
def Act.abs6 (h : Act) (s : String) : Guard := .all [.neg (h.vors s), h.fahrl s, h.kind s, h.conduct s,
  h.fahrlDanger s, h.danger s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-315-1" sAbs1 "Beeinträchtigung der Sicherheit des Bahn-, Schwebebahn-, Schiffs- oder Luftverkehrs" (h.kind sAbs1),
   b "stgb-315-1-nr1" sNr1 "Zerstören, Beschädigen oder Beseitigen von Anlagen oder Beförderungsmitteln" (h.nr1 sNr1),
   b "stgb-315-1-nr2" sNr2 "Bereiten von Hindernissen" (h.nr2 sNr2),
   b "stgb-315-1-nr3" sNr3 "Geben falscher Zeichen oder Signale" (h.nr3 sNr3),
   b "stgb-315-1-nr4" sNr4 "Ähnlicher, ebenso gefährlicher Eingriff" (h.nr4 sNr4),
   b "stgb-315-1-danger" sDanger "Konkrete Gefahr für Leib oder Leben eines Menschen oder fremde Sachen von bedeutendem Wert" (h.danger sDanger),
   b "stgb-315-1-penalty" sPenalty (t "Gefährlicher Eingriff in den Bahn-, Schiffs- und Luftverkehr" basicRange) (h.abs1 sPenalty),
   b "stgb-315-2" sAttempt "Der Versuch des gefährlichen Eingriffs ist strafbar" (h.attempt sAttempt),
   b "stgb-315-3" sQual (t "Qualifizierter gefährlicher Eingriff" qualifiedRange) (h.abs3 sQual),
   b "stgb-315-3-nr1" sQualNr1 "Absicht, einen Unglücksfall herbeizuführen oder eine andere Straftat zu ermöglichen oder zu verdecken" (h.aim sQualNr1),
   b "stgb-315-3-nr1-a" sQualA "Absicht, einen Unglücksfall herbeizuführen" (h.aimA sQualA),
   b "stgb-315-3-nr1-b" sQualB "Absicht, eine andere Straftat zu ermöglichen oder zu verdecken" (h.aimB sQualB),
   b "stgb-315-3-nr2" sQualNr2 "Schwere Gesundheitsschädigung eines Menschen oder Gesundheitsschädigung einer großen Zahl von Menschen" (h.harm sQualNr2),
   b "stgb-315-4-basic" sMinor1 (t "Minder schwerer Fall des Absatzes 1" minorBasicRange) (h.minorBasic sMinor1),
   b "stgb-315-4-qualified" sMinor3 (t "Minder schwerer Fall des Absatzes 3" minorQualifiedRange) (h.minorQualified sMinor3),
   b "stgb-315-5" sNeg5 (t "Fahrlässig verursachte Gefahr" negligentDangerRange) (h.abs5 sNeg5),
   b "stgb-315-6" sNeg6 (t "Fahrlässiges Handeln und fahrlässig verursachte Gefahr" negligentBothRange) (h.abs6 sNeg6)]

namespace Examples

/-- Ein Täter lockert Schienen, ein Zug gerät in Lebensgefahr. -/
def sabotage : Act := { actor := "Tobias Lang", intent := .yes, negligent := .no, dangerIntent := .yes, negligentDanger := .no,
                        rail := .yes, suspension := .no, ship := .no, air := .no, impaired := .yes,
                        facility := .yes, destroys := .yes, damages := .no, removes := .no, obstacle := .no, falseSignal := .no, similar := .no,
                        lifeDanger := .yes, thingDanger := .no, aims := .yes, begun := .yes, completed := .yes,
                        accidentAim := .no, enableAim := .no, coverAim := .no, severeHarm := .no, massHarm := .no,
                        negligentConsequence := .no, minor := .no }
def boatObstacle : Act := { sabotage with rail := .no, ship := .yes, facility := .no, destroys := .no, obstacle := .yes }
def falseSignal : Act := { sabotage with rail := .no, air := .yes, facility := .no, destroys := .no, falseSignal := .yes }
def laser : Act := { sabotage with rail := .no, air := .yes, facility := .no, destroys := .no, similar := .yes }

theorem gefaehrlicher_eingriff_needs_the_traffic_kind_a_conduct_the_danger_and_intent_towards_both :
    (sabotage.abs1 sAbs1).established ∧
    (({ sabotage with rail := .no } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with rail := .no, suspension := .yes } : Act).abs1 sAbs1).established ∧
    (({ sabotage with impaired := .no } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with lifeDanger := .no } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with lifeDanger := .no, thingDanger := .yes } : Act).abs1 sAbs1).established ∧
    (({ sabotage with intent := .no } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with dangerIntent := .no } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with dangerIntent := .unknown } : Act).abs1 sAbs1).established == false ∧
    (({ sabotage with destroys := .no } : Act).abs1 sAbs1).established == false ∧
    basicRange.valid := by
  decide +kernel

theorem each_conduct_alternative_suffices_alone_and_the_facility_needs_an_act :
    (sabotage.nr1 sNr1).established ∧ (sabotage.nr2 sNr2).established == false ∧
    (({ sabotage with destroys := .no, damages := .yes } : Act).nr1 sNr1).established ∧
    (({ sabotage with destroys := .no, removes := .yes } : Act).abs1 sAbs1).established ∧
    (({ sabotage with facility := .no } : Act).nr1 sNr1).established == false ∧
    (({ sabotage with destroys := .no } : Act).nr1 sNr1).established == false ∧
    (boatObstacle.nr2 sNr2).established ∧ (boatObstacle.nr1 sNr1).established == false ∧ (boatObstacle.abs1 sAbs1).established ∧
    (falseSignal.nr3 sNr3).established ∧ (falseSignal.abs1 sAbs1).established ∧
    (laser.nr4 sNr4).established ∧ (laser.nr3 sNr3).established == false ∧
    (({ laser with similar := .no } : Act).abs1 sAbs1).established == false := by
  decide +kernel

theorem attempt_needs_the_resolve_the_beginning_and_no_completion :
    (({ sabotage with completed := .no } : Act).attempt sAttempt).established ∧
    (sabotage.attempt sAttempt).established == false ∧
    (({ sabotage with completed := .no, begun := .no } : Act).attempt sAttempt).established == false ∧
    (({ sabotage with completed := .no, aims := .no } : Act).attempt sAttempt).established == false ∧
    (({ sabotage with completed := .unknown } : Act).attempt sAttempt).established == false ∧
    (({ sabotage with completed := .no, intent := .no } : Act).attempt sAttempt).established == false := by
  decide +kernel

theorem the_qualification_needs_the_basic_offence_and_an_intent_or_a_negligently_caused_harm :
    (({ sabotage with accidentAim := .yes } : Act).abs3 sQual).established ∧
    (({ sabotage with enableAim := .yes } : Act).abs3 sQual).established ∧
    (({ sabotage with coverAim := .yes } : Act).aimB sQualB).established ∧
    (({ sabotage with coverAim := .yes } : Act).aimA sQualA).established == false ∧
    (sabotage.abs3 sQual).established == false ∧
    (({ sabotage with accidentAim := .yes, lifeDanger := .no } : Act).abs3 sQual).established == false ∧
    (({ sabotage with severeHarm := .yes, negligentConsequence := .yes } : Act).abs3 sQual).established ∧
    (({ sabotage with massHarm := .yes, negligentConsequence := .yes } : Act).abs3 sQual).established ∧
    (({ sabotage with severeHarm := .yes } : Act).abs3 sQual).established == false ∧
    (({ sabotage with severeHarm := .yes, negligentConsequence := .no } : Act).harm sQualNr2).established == false ∧
    (({ sabotage with minor := .yes } : Act).minorBasic sMinor1).established ∧
    (({ sabotage with minor := .yes } : Act).minorQualified sMinor3).established == false ∧
    (({ sabotage with minor := .yes, accidentAim := .yes } : Act).minorQualified sMinor3).established ∧
    (({ sabotage with minor := .yes, accidentAim := .yes } : Act).minorBasic sMinor1).established == false ∧
    (({ sabotage with minor := .unknown, accidentAim := .yes } : Act).minorQualified sMinor3).established == false ∧
    qualifiedRange.valid ∧ minorBasicRange.valid ∧ minorQualifiedRange.valid := by
  decide +kernel

theorem the_negligence_variants_split_by_the_fault_towards_the_act_and_need_a_negligently_caused_danger :
    (({ sabotage with dangerIntent := .no, negligentDanger := .yes } : Act).abs5 sNeg5).established ∧
    (({ sabotage with dangerIntent := .no, negligentDanger := .yes } : Act).abs1 sAbs1).established == false ∧
    (sabotage.abs5 sNeg5).established == false ∧
    (({ sabotage with dangerIntent := .no, negligentDanger := .no } : Act).abs5 sNeg5).established == false ∧
    (({ sabotage with intent := .no, negligent := .yes, dangerIntent := .no, negligentDanger := .yes } : Act).abs6 sNeg6).established ∧
    (({ sabotage with intent := .no, negligent := .yes, dangerIntent := .no, negligentDanger := .yes } : Act).abs5 sNeg5).established == false ∧
    (({ sabotage with intent := .no, negligent := .no, negligentDanger := .yes } : Act).abs6 sNeg6).established == false ∧
    (({ sabotage with negligentDanger := .yes } : Act).abs6 sNeg6).established == false ∧
    negligentDangerRange.valid ∧ negligentBothRange.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Verkehrsart, Tathandlung, konkrete Gefahr, Absichten, Folgen sowie Vorsatz und Fahrlässigkeit sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "315-rail-destroyed" "Der Täter lockert Schienen einer Bahnstrecke; ein Zug gerät in Lebensgefahr." sabotage,
  demo "315-rail-removed" "Der Täter entfernt Schienenschrauben und beseitigt damit Teile der Bahnanlage." ({ sabotage with destroys := .no, removes := .yes }),
  demo "315-suspension-damaged" "Der Täter beschädigt ein Tragseil einer Schwebebahn und gefährdet fremde Sachen von bedeutendem Wert." ({ sabotage with rail := .no, suspension := .yes, damages := .yes, destroys := .no, lifeDanger := .no, thingDanger := .yes }),
  demo "315-ship-obstacle" "Der Täter legt ein Hindernis in eine Schiffsfahrrinne; ein Schiff gerät in Gefahr." boatObstacle,
  demo "315-air-false-signal" "Der Täter gibt einem Flugzeug falsche Lichtsignale und gefährdet die Besatzung." falseSignal,
  demo "315-air-laser" "Der Täter blendet Piloten im Anflug mit einem Laser; ähnlicher, ebenso gefährlicher Eingriff." laser,
  demo "315-road-only" "Der Eingriff betrifft nur den Straßenverkehr, nicht die in § 315 genannten Verkehrsarten." ({ sabotage with rail := .no }),
  demo "315-no-impairment" "Die Sicherheit des Bahnverkehrs wird nicht beeinträchtigt." ({ sabotage with impaired := .no }),
  demo "315-no-danger" "Niemand wird gefährdet; ein Bahnangestellter bemerkt die Störung rechtzeitig." ({ sabotage with lifeDanger := .no, thingDanger := .no }),
  demo "315-no-intent" "Der Täter handelt weder vorsätzlich noch fahrlässig." ({ sabotage with intent := .no }),
  demo "315-attempt" "Der Täter beginnt, Schienen zu lösen, wird aber gestört; es tritt weder Beeinträchtigung noch Gefahr ein." ({ sabotage with completed := .no, impaired := .no, lifeDanger := .no, thingDanger := .no }),
  demo "315-attempt-not-begun" "Der Täter plant den Eingriff, setzt aber noch nicht unmittelbar an." ({ sabotage with completed := .no, begun := .no, impaired := .no, lifeDanger := .no, thingDanger := .no }),
  demo "315-accident-aim" "Der Täter handelt in der Absicht, einen Unglücksfall herbeizuführen." ({ sabotage with accidentAim := .yes }),
  demo "315-enable-offence" "Der Täter will durch einen Zugunfall einen Raub am liegen gebliebenen Zug ermöglichen." ({ sabotage with enableAim := .yes }),
  demo "315-cover-offence" "Der Täter will durch den Eingriff eine frühere Straftat verdecken." ({ sabotage with coverAim := .yes }),
  demo "315-severe-harm" "Ein Fahrgast erleidet eine schwere Gesundheitsschädigung, die dem Täter fahrlässig zuzurechnen ist." ({ sabotage with severeHarm := .yes, negligentConsequence := .yes }),
  demo "315-mass-harm" "Viele Fahrgäste werden verletzt; dem Täter fällt hinsichtlich der Folge Fahrlässigkeit zur Last." ({ sabotage with massHarm := .yes, negligentConsequence := .yes }),
  demo "315-harm-not-attributable" "Die schwere Gesundheitsschädigung ist dem Täter nicht einmal fahrlässig zuzurechnen." ({ sabotage with severeHarm := .yes, negligentConsequence := .no }),
  demo "315-minor-basic" "Der Eingriff ist ein minder schwerer Fall des Absatzes 1." ({ sabotage with minor := .yes }),
  demo "315-minor-qualified" "Der Eingriff mit Unglücksfallabsicht ist ausnahmsweise ein minder schwerer Fall." ({ sabotage with accidentAim := .yes, minor := .yes }),
  demo "315-negligent-danger" "Der Täter handelt vorsätzlich, verursacht die Gefahr aber nur fahrlässig." ({ sabotage with dangerIntent := .no, negligentDanger := .yes }),
  demo "315-negligent-both" "Ein Bauarbeiter lässt fahrlässig Material auf die Gleise fallen und gefährdet fahrlässig einen Zug." ({ sabotage with intent := .no, negligent := .yes, dangerIntent := .no, negligentDanger := .yes })
]

end Examples

def package : Package := ⟨"rail-air-interference",
  "Gefährliche Eingriffe in den Bahn-, Schiffs- und Luftverkehr nach § 315 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.RailAirInterference
