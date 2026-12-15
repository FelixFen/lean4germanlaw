import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PublicDangerTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range discretionary)

abbrev s306e_1 := "stgb.306e.1.1.court-may-mitigate-or-forgo-punishment-for-arson-repentance"
abbrev s306e_2 := "stgb.306e.2.1.no-punishment-for-negligent-arson-after-voluntary-extinguishing"
abbrev s306e_3 := "stgb.306e.3.1.serious-voluntary-effort-suffices-if-others-extinguish-the-fire"
abbrev s306f_1a := "stgb.306f.1.1.foreign-thing-set-in-fire-danger"
abbrev s306f_1n1 := "stgb.306f.1.1.1.fire-prone-plants-or-facilities"
abbrev s306f_1n2 := "stgb.306f.1.1.2.agricultural-or-food-facilities-with-their-products"
abbrev s306f_1n3 := "stgb.306f.1.1.3.forests-heaths-or-moors"
abbrev s306f_1n4 := "stgb.306f.1.1.4.planted-fields-or-stored-farm-products"
abbrev s306f_1p := "stgb.306f.1.1.punishment-for-causing-a-fire-danger"
abbrev s306f_2 := "stgb.306f.2.1.fire-danger-with-endangerment"
abbrev s306f_3n1 := "stgb.306f.3.1.negligent-fire-danger"
abbrev s306f_3n2 := "stgb.306f.3.1.negligently-caused-danger-in-paragraph-2-cases"
abbrev s315a_1 := "stgb.315a.1.1.endangering-rail-ship-and-air-traffic"
abbrev s315a_1n1 := "stgb.315a.1.1.1.driving-while-unfit-to-drive-safely"
abbrev s315a_1n2 := "stgb.315a.1.1.2.gross-breach-of-safety-rules"
abbrev s315a_1d := "stgb.315a.1.1.endangerment-of-a-person-or-a-thing-of-significant-value"
abbrev s315a_2 := "stgb.315a.2.1.attempt-punishable-in-the-driving-case"
abbrev s315a_3n1 := "stgb.315a.3.1.1.negligently-caused-danger"
abbrev s315a_3n2 := "stgb.315a.3.1.2.negligent-conduct-and-negligently-caused-danger"
abbrev s315d_1a := "stgb.315d.1.1.offender-in-road-traffic"
abbrev s315d_1n1 := "stgb.315d.1.1.1.organising-or-running-an-unauthorised-race"
abbrev s315d_1n2 := "stgb.315d.1.1.2.taking-part-in-an-unauthorised-race-as-a-driver"
abbrev s315d_1n3 := "stgb.315d.1.1.3.racing-for-maximum-speed-recklessly"
abbrev s315d_1p := "stgb.315d.1.1.punishment-for-forbidden-motor-vehicle-races"
abbrev s315d_2 := "stgb.315d.2.1.race-with-endangerment"
abbrev s315d_3 := "stgb.315d.3.1.attempt-punishable-for-organising-or-running"
abbrev s315d_4 := "stgb.315d.4.1.negligently-caused-danger-in-paragraph-2-cases"
abbrev s315d_5a := "stgb.315d.5.1.death-severe-or-mass-harm-in-paragraph-2-cases"
abbrev s315d_5p := "stgb.315d.5.1.punishment-for-the-aggravated-consequence"
abbrev s315d_5m := "stgb.315d.5.1.minor-case-of-the-aggravated-consequence"
abbrev s315e_1 := "stgb.315e.1.rail-in-road-traffic-only-road-protection-rules-apply"
abbrev s315f_1 := "stgb.315f.1.vehicles-of-a-race-offence-may-be-confiscated"
abbrev s315f_2 := "stgb.315f.2.section-74a-applies"
abbrev s316c_1p := "stgb.316c.1.1.attack-on-air-and-sea-traffic"
abbrev s316c_1n1 := "stgb.316c.1.1.1.violence-or-schemes-to-gain-control"
abbrev s316c_1n1a := "stgb.316c.1.1.1.a.civil-aircraft-in-flight"
abbrev s316c_1n1b := "stgb.316c.1.1.1.b.civil-ship"
abbrev s316c_1n2 := "stgb.316c.1.1.2.firearms-explosion-or-fire-to-destroy"
abbrev s316c_1s2 := "stgb.316c.1.2.aircraft-before-take-off-and-after-landing-are-equated"
abbrev s316c_2 := "stgb.316c.2.1.minor-case"
abbrev s316c_3 := "stgb.316c.3.1.death-recklessly-caused"
abbrev s316c_4 := "stgb.316c.4.1.preparation-with-weapons-or-explosives"
abbrev s323b_a := "stgb.323b.1.person-placed-for-a-withdrawal-cure"
abbrev s323b_b := "stgb.323b.1.supplying-leaving-or-inducing-intoxicants-without-permission"
abbrev s323b_p := "stgb.323b.1.punishment-for-endangering-a-withdrawal-cure"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def oneYearOrFine : Range := { maxMonths := 12, fineMaxRates := some 360 }
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 316c Abs. 4, § 315d Abs. 5 (minder schwer): sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := { minMonths := 6, maxMonths := 60 }
/-- §§ 315d Abs. 5, 316c Abs. 2: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := { minMonths := 12, maxMonths := 120 }
/-- § 316c Abs. 1: nicht unter fünf Jahren. -/
def fiveUp : Range := { minMonths := 60 }
/-- § 316c Abs. 3: nicht unter zehn Jahren. -/
def tenUp : Range := { minMonths := 120 }
def lifeSentence : Range := { life := true }
/-- Regelstrafrahmen des § 306 (ein bis fünfzehn Jahre) als Bezug der Ermessensmilderung. -/
def arsonBasic : Range := { minMonths := 12, maxMonths := 120 }  -- § 306 Abs. 1: ein Jahr bis zehn Jahre

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  negligent : Evidence := .unknown
  dangerIntent : Evidence := .unknown
  negligentDanger : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  minor : Evidence := .unknown
  lifeDanger : Evidence := .unknown
  thingDanger : Evidence := .unknown
  -- § 306e
  arson1 : Evidence := .unknown
  arson306d : Evidence := .unknown
  extinguishes : Evidence := .unknown
  voluntary : Evidence := .unknown
  beforeDamage : Evidence := .unknown
  extinguishedByOthers : Evidence := .unknown
  voluntaryEffort : Evidence := .unknown
  seriousEffort : Evidence := .unknown
  -- § 306f
  foreignThing : Evidence := .unknown
  firePlant : Evidence := .unknown
  agriPlant : Evidence := .unknown
  woodland : Evidence := .unknown
  cropField : Evidence := .unknown
  bringsDanger : Evidence := .unknown
  -- § 315a
  drivesVehicle : Evidence := .unknown
  intoxicated : Evidence := .unknown
  impaired : Evidence := .unknown
  unableSafe : Evidence := .unknown
  responsible : Evidence := .unknown
  grossBreach : Evidence := .unknown
  breachesRules : Evidence := .unknown
  railInRoad : Evidence := .unknown
  -- §§ 315d, 315f
  inRoad : Evidence := .unknown
  unauthorisedRace : Evidence := .unknown
  organises : Evidence := .unknown
  takesPart : Evidence := .unknown
  drivesMotor : Evidence := .unknown
  unadaptedSpeed : Evidence := .unknown
  grossWrong : Evidence := .unknown
  ruthless : Evidence := .unknown
  maxSpeedAim : Evidence := .unknown
  death : Evidence := .unknown
  severeHarm : Evidence := .unknown
  massHarm : Evidence := .unknown
  negligentConsequence : Evidence := .unknown
  isMotorVehicle : Evidence := .unknown
  vehicleRelated : Evidence := .unknown
  thirdParty : Evidence := .unknown
  -- § 316c
  violence : Evidence := .unknown
  attacksFreedom : Evidence := .unknown
  schemes : Evidence := .unknown
  controlAim : Evidence := .unknown
  civilAircraft : Evidence := .unknown
  civilShip : Evidence := .unknown
  inFlight : Evidence := .unknown
  boarded : Evidence := .unknown
  loadingBegun : Evidence := .unknown
  notYetLeft : Evidence := .unknown
  unloadingOngoing : Evidence := .unknown
  destroyAim : Evidence := .unknown
  firearm : Evidence := .unknown
  undertakesBlast : Evidence := .unknown
  reckless : Evidence := .unknown
  prepFor316c : Evidence := .unknown
  materials : Evidence := .unknown
  prepares : Evidence := .unknown
  -- § 323b
  knowing : Evidence := .unknown
  placedByOrder : Evidence := .unknown
  placedNoConsent : Evidence := .unknown
  inCure : Evidence := .unknown
  noPermission : Evidence := .unknown
  intoxicant : Evidence := .unknown
  supplies : Evidence := .unknown
  leaves : Evidence := .unknown
  induces : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.fahrl (h : Act) (s : String) : Guard := f "Fahrlässigkeit hinsichtlich der Handlung" h.negligent s
def Act.dolusDanger (h : Act) (s : String) : Guard := f "Vorsatz hinsichtlich der Gefahr" h.dangerIntent s
def Act.fahrlDanger (h : Act) (s : String) : Guard := f "Die Gefahr wird fahrlässig verursacht" h.negligentDanger s
def Act.lifeOrThing (h : Act) (s : String) : Guard := .any [
  f "Gefahr für Leib oder Leben eines anderen Menschen" h.lifeDanger s,
  f "Gefahr für fremde Sachen von bedeutendem Wert" h.thingDanger s]
/-- Fahrlässig verursachte konkrete Gefahr bei vorsätzlicher Grundtat: kein Gefährdungsvorsatz. -/
def Act.negDanger (h : Act) (s : String) : Guard := .all [.neg (h.dolusDanger s), h.fahrlDanger s, h.lifeOrThing s]
/-- Versuch: Tatentschluss, unmittelbares Ansetzen und festgestelltes Fehlen der Vollendung. -/
def Act.attemptOf (h : Act) (subject : Guard) (s : String) : Guard := .all [subject, h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 306e: tätige Reue bei Brandstiftung
def Act.effort306e (h : Act) (s : String) : Guard := .all [
  f "Der Brand wird ohne Zutun des Täters gelöscht" h.extinguishedByOthers s,
  f "Freiwilliges Bemühen des Täters, den Brand zu löschen" h.voluntaryEffort s,
  f "Ernsthaftes Bemühen des Täters, den Brand zu löschen" h.seriousEffort s]
def Act.repent306e (h : Act) (s : String) : Guard := .all [
  .any [.all [f "Der Täter löscht den Brand" h.extinguishes s, f "Freiwillig" h.voluntary s], h.effort306e s],
  f "Bevor ein erheblicher Schaden entsteht" h.beforeDamage s]
def Act.abs1_306e (h : Act) (s : String) : Guard := .all [
  f "Fall der §§ 306, 306a oder 306b" h.arson1 s, h.repent306e s]
def Act.abs2_306e (h : Act) (s : String) : Guard := .all [
  f "Fall des § 306d" h.arson306d s, h.repent306e s]
def Act.abs3_306e (h : Act) (s : String) : Guard := .all [h.effort306e s,
  f "Bevor ein erheblicher Schaden entstanden ist" h.beforeDamage s]

-- § 306f
def Act.foreignG (h : Act) (s : String) : Guard := f "Fremde Sache" h.foreignThing s
def Act.n1_306f (h : Act) (s : String) : Guard := f "Feuergefährdeter Betrieb oder feuergefährdete Anlage" h.firePlant s
def Act.n2_306f (h : Act) (s : String) : Guard :=
  f "Anlage oder Betrieb der Land- oder Ernährungswirtschaft, in dem sich deren Erzeugnisse befinden" h.agriPlant s
def Act.n3_306f (h : Act) (s : String) : Guard := f "Wald, Heide oder Moor" h.woodland s
def Act.n4_306f (h : Act) (s : String) : Guard :=
  f "Bestelltes Feld oder auf Feldern lagernde leicht entzündliche Erzeugnisse der Landwirtschaft" h.cropField s
def Act.objects306f (h : Act) (s : String) : Guard := .any [h.n1_306f s, h.n2_306f s, h.n3_306f s, h.n4_306f s]
def Act.brings306f (h : Act) (s : String) : Guard := f "Bringt die Sache in Brandgefahr" h.bringsDanger s
def Act.base306f (h : Act) (s : String) : Guard := .all [h.foreignG s, h.objects306f s, h.brings306f s]
def Act.abs1_306f (h : Act) (s : String) : Guard := .all [h.vors s, h.base306f s]
def Act.abs2_306f (h : Act) (s : String) : Guard := .all [h.vors s, h.dolusDanger s, h.base306f s, h.lifeOrThing s]
def Act.abs3a_306f (h : Act) (s : String) : Guard := .all [.neg (h.vors s), h.fahrl s, h.base306f s]
def Act.abs3b_306f (h : Act) (s : String) : Guard := .all [h.vors s, h.base306f s, h.negDanger s]

-- § 315e (Ausschluss des § 315a bei Schienenbahnen im Straßenverkehr)
def Act.rail315e (h : Act) (s : String) : Guard :=
  f "Eine Schienenbahn nimmt am Straßenverkehr teil" h.railInRoad s

-- § 315a
def Act.noRoad315a (h : Act) (s : String) : Guard :=
  .neg (f "Die Schienenbahn nimmt am Straßenverkehr teil (§ 315e)" h.railInRoad s)
def Act.unfit315a (h : Act) (s : String) : Guard := .all [.any [
  f "Infolge des Genusses alkoholischer Getränke oder anderer berauschender Mittel" h.intoxicated s,
  f "Infolge geistiger oder körperlicher Mängel" h.impaired s],
  f "Nicht in der Lage, das Fahrzeug sicher zu führen" h.unableSafe s]
def Act.nr1_315a (h : Act) (s : String) : Guard := .all [
  f "Führt ein Schienenbahn- oder Schwebebahnfahrzeug, ein Schiff oder ein Luftfahrzeug" h.drivesVehicle s,
  h.unfit315a s]
def Act.nr2conduct_315a (h : Act) (s : String) : Guard := .all [
  f "Führer des Fahrzeugs oder sonst für die Sicherheit Verantwortlicher" h.responsible s,
  f "Grob pflichtwidriges Verhalten" h.grossBreach s,
  f "Verstoß gegen Rechtsvorschriften zur Sicherung des Verkehrs" h.breachesRules s]
def Act.abs1_315a (h : Act) (s : String) : Guard := .all [h.noRoad315a s, h.vors s, .any [h.nr1_315a s,
  .all [h.nr2conduct_315a s, h.dolusDanger s, h.lifeOrThing s]]]
def Act.attempt315a (h : Act) (s : String) : Guard := .all [h.noRoad315a s, h.attemptOf (h.unfit315a s) s]
def Act.abs3n1_315a (h : Act) (s : String) : Guard := .all [h.noRoad315a s, h.vors s,
  .any [h.nr1_315a s, h.nr2conduct_315a s], h.negDanger s]
def Act.abs3n2_315a (h : Act) (s : String) : Guard := .all [h.noRoad315a s, .neg (h.vors s), h.fahrl s,
  .any [h.nr1_315a s, h.nr2conduct_315a s], h.fahrlDanger s, h.lifeOrThing s]

-- § 315d
def Act.road315d (h : Act) (s : String) : Guard := f "Im Straßenverkehr" h.inRoad s
def Act.nr1_315d (h : Act) (s : String) : Guard := .all [
  f "Nicht erlaubtes Kraftfahrzeugrennen" h.unauthorisedRace s,
  f "Richtet es aus oder führt es durch" h.organises s]
def Act.nr2_315d (h : Act) (s : String) : Guard := .all [
  f "Kraftfahrzeugführer" h.drivesMotor s,
  f "Nicht erlaubtes Kraftfahrzeugrennen" h.unauthorisedRace s,
  f "Nimmt daran teil" h.takesPart s]
def Act.nr3_315d (h : Act) (s : String) : Guard := .all [
  f "Kraftfahrzeugführer" h.drivesMotor s,
  f "Nicht angepasste Geschwindigkeit" h.unadaptedSpeed s,
  f "Grob verkehrswidrig" h.grossWrong s,
  f "Rücksichtslos" h.ruthless s,
  f "Um eine höchstmögliche Geschwindigkeit zu erreichen" h.maxSpeedAim s]
def Act.abs1_315d (h : Act) (s : String) : Guard := .all [h.vors s, h.road315d s,
  .any [h.nr1_315d s, h.nr2_315d s, h.nr3_315d s]]
def Act.abs2_315d (h : Act) (s : String) : Guard := .all [h.vors s, h.dolusDanger s, h.road315d s,
  .any [h.nr2_315d s, h.nr3_315d s], h.lifeOrThing s]
def Act.attempt315d (h : Act) (s : String) : Guard := .all [h.road315d s, h.attemptOf (h.nr1_315d s) s]
def Act.abs4_315d (h : Act) (s : String) : Guard := .all [h.vors s, h.road315d s,
  .any [h.nr2_315d s, h.nr3_315d s], h.negDanger s]
def Act.conseq315d (h : Act) (s : String) : Guard := .all [.any [
  f "Tod eines anderen Menschen" h.death s,
  f "Schwere Gesundheitsschädigung eines anderen Menschen" h.severeHarm s,
  f "Gesundheitsschädigung einer großen Zahl von Menschen" h.massHarm s],
  f "Wenigstens fahrlässig verursacht (§ 18)" h.negligentConsequence s]
def Act.abs5_315d (h : Act) (s : String) : Guard := .all [h.abs2_315d s, h.conseq315d s]
def Act.minor315d (h : Act) (s : String) : Guard := .all [h.abs5_315d s, f "Minder schwerer Fall" h.minor s]

-- § 315f (Kann-Vorschrift: nur Voraussetzungen)
def Act.eligible315f (h : Act) (s : String) : Guard := .all [
  f "Kraftfahrzeug" h.isMotorVehicle s,
  f "Die Tat bezieht sich auf das Fahrzeug" h.vehicleRelated s,
  .any [.all [h.vors s, h.road315d s, .any [h.nr2_315d s, h.nr3_315d s]],
    h.abs2_315d s, h.abs4_315d s, h.abs5_315d s]]
def Act.thirdParty315f (h : Act) (s : String) : Guard := .all [h.eligible315f s,
  f "Das Fahrzeug gehört einem Dritten" h.thirdParty s]

-- § 316c
def Act.equalised316c (h : Act) (s : String) : Guard := .any [
  f "Von Mitgliedern der Besatzung oder von Fluggästen bereits betreten" h.boarded s,
  f "Die Beladung hat bereits begonnen" h.loadingBegun s,
  f "Von Besatzung oder Fluggästen noch nicht planmäßig verlassen" h.notYetLeft s,
  f "Die planmäßige Entladung ist noch nicht abgeschlossen" h.unloadingOngoing s]
def Act.aircraft316c (h : Act) (s : String) : Guard := .all [
  f "Im zivilen Luftverkehr eingesetztes Luftfahrzeug" h.civilAircraft s,
  .any [f "Im Flug befindlich" h.inFlight s, h.equalised316c s]]
def Act.ship316c (h : Act) (s : String) : Guard := f "Im zivilen Seeverkehr eingesetztes Schiff" h.civilShip s
def Act.nr1_316c (h : Act) (s : String) : Guard := .all [.any [
  f "Wendet Gewalt an" h.violence s,
  f "Greift die Entschlußfreiheit einer Person an" h.attacksFreedom s,
  f "Nimmt sonstige Machenschaften vor" h.schemes s],
  f "Um die Herrschaft zu erlangen oder auf die Führung einzuwirken" h.controlAim s,
  .any [h.aircraft316c s, h.ship316c s]]
def Act.nr2_316c (h : Act) (s : String) : Guard := .all [
  f "Um das Luftfahrzeug oder Schiff oder dessen Ladung zu zerstören oder zu beschädigen" h.destroyAim s,
  .any [h.aircraft316c s, h.ship316c s],
  .any [f "Gebraucht Schußwaffen" h.firearm s,
    f "Unternimmt es, eine Explosion oder einen Brand herbeizuführen" h.undertakesBlast s]]
def Act.abs1_316c (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.nr1_316c s, h.nr2_316c s]]
def Act.minor316c (h : Act) (s : String) : Guard := .all [h.abs1_316c s, f "Minder schwerer Fall" h.minor s]
def Act.abs3_316c (h : Act) (s : String) : Guard := .all [h.abs1_316c s,
  f "Tod eines anderen Menschen durch die Tat" h.death s, f "Wenigstens leichtfertig" h.reckless s]
def Act.abs4_316c (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Zur Vorbereitung einer Straftat nach Absatz 1" h.prepFor316c s,
  f "Schußwaffen, Sprengstoffe oder zur Herbeiführung einer Explosion oder eines Brandes bestimmte Stoffe oder Vorrichtungen" h.materials s,
  f "Stellt her, verschafft sich oder einem anderen, verwahrt oder überlässt einem anderen" h.prepares s]

-- § 323b
def Act.placed323b (h : Act) (s : String) : Guard := .all [f "Wissentlich" h.knowing s, .any [
  f "Auf Grund behördlicher Anordnung untergebracht" h.placedByOrder s,
  f "Ohne seine Einwilligung untergebracht" h.placedNoConsent s],
  f "Zu einer Entziehungskur in einer Anstalt" h.inCure s]
def Act.act323b (h : Act) (s : String) : Guard := .all [
  f "Ohne Erlaubnis des Anstaltsleiters oder seines Beauftragten" h.noPermission s,
  f "Alkoholische Getränke oder andere berauschende Mittel" h.intoxicant s,
  .any [f "Verschafft" h.supplies s, f "Überlässt" h.leaves s, f "Verleitet zum Genuss" h.induces s]]
def Act.abs_323b (h : Act) (s : String) : Guard := .all [h.placed323b s, h.act323b s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-306e-1" s306e_1 (s!"Kann-Vorschrift: Ermessensmilderung nach § 49 Abs. 2 ({(discretionary arsonBasic).text}) oder Absehen von Strafe") (h.abs1_306e s306e_1),
   b "stgb-306e-2" s306e_2 ("Straflosigkeit nach § 306d wegen tätiger Reue") (h.abs2_306e s306e_2),
   b "stgb-306e-3" s306e_3 ("Freiwilliges und ernsthaftes Bemühen genügt, wenn der Brand ohne Zutun des Täters gelöscht wird") (h.abs3_306e s306e_3),
   b "stgb-306f-1a" s306f_1a ("Fremde Sache") (h.foreignG s306f_1a),
   b "stgb-306f-1n1" s306f_1n1 ("Feuergefährdete Betriebe oder Anlagen") (h.n1_306f s306f_1n1),
   b "stgb-306f-1n2" s306f_1n2 ("Anlagen oder Betriebe der Land- oder Ernährungswirtschaft mit Erzeugnissen") (h.n2_306f s306f_1n2),
   b "stgb-306f-1n3" s306f_1n3 ("Wälder, Heiden oder Moore") (h.n3_306f s306f_1n3),
   b "stgb-306f-1n4" s306f_1n4 ("Bestellte Felder oder leicht entzündliche Erzeugnisse auf Feldern") (h.n4_306f s306f_1n4),
   b "stgb-306f-1p" s306f_1p (t "Herbeiführen einer Brandgefahr" threeYearsOrFine) (h.abs1_306f s306f_1p),
   b "stgb-306f-2" s306f_2 (t "Brandgefahr mit Gefährdung" threeYearsOrFine) (h.abs2_306f s306f_2),
   b "stgb-306f-3n1" s306f_3n1 (t "Fahrlässige Brandgefahr" oneYearOrFine) (h.abs3a_306f s306f_3n1),
   b "stgb-306f-3n2" s306f_3n2 (t "Fahrlässig verursachte Gefahr" oneYearOrFine) (h.abs3b_306f s306f_3n2),
   b "stgb-315a-1" s315a_1 (t "Gefährdung des Bahn-, Schiffs- und Luftverkehrs" fiveYearsOrFine) (h.abs1_315a s315a_1),
   b "stgb-315a-1n1" s315a_1n1 ("Führen eines Fahrzeugs trotz Fahruntüchtigkeit") (h.nr1_315a s315a_1n1),
   b "stgb-315a-1n2" s315a_1n2 ("Grob pflichtwidriger Verstoß gegen Sicherheitsvorschriften") (h.nr2conduct_315a s315a_1n2),
   b "stgb-315a-1d" s315a_1d ("Dadurch Gefährdung von Leib oder Leben oder fremden Sachen von bedeutendem Wert") (h.lifeOrThing s315a_1d),
   b "stgb-315a-2" s315a_2 ("Der Versuch ist in den Fällen des Absatzes 1 Nr. 1 strafbar") (h.attempt315a s315a_2),
   b "stgb-315a-3n1" s315a_3n1 (t "Fahrlässig verursachte Gefahr" twoYearsOrFine) (h.abs3n1_315a s315a_3n1),
   b "stgb-315a-3n2" s315a_3n2 (t "Fahrlässiges Handeln und fahrlässig verursachte Gefahr" twoYearsOrFine) (h.abs3n2_315a s315a_3n2),
   b "stgb-315d-1a" s315d_1a ("Tat im Straßenverkehr") (h.road315d s315d_1a),
   b "stgb-315d-1n1" s315d_1n1 ("Ausrichten oder Durchführen eines nicht erlaubten Kraftfahrzeugrennens") (h.nr1_315d s315d_1n1),
   b "stgb-315d-1n2" s315d_1n2 ("Teilnahme als Kraftfahrzeugführer an einem nicht erlaubten Rennen") (h.nr2_315d s315d_1n2),
   b "stgb-315d-1n3" s315d_1n3 ("Fortbewegen mit nicht angepasster Geschwindigkeit, grob verkehrswidrig und rücksichtslos, um höchstmögliche Geschwindigkeit zu erreichen") (h.nr3_315d s315d_1n3),
   b "stgb-315d-1p" s315d_1p (t "Verbotenes Kraftfahrzeugrennen" twoYearsOrFine) (h.abs1_315d s315d_1p),
   b "stgb-315d-2" s315d_2 (t "Rennen mit Gefährdung" fiveYearsOrFine) (h.abs2_315d s315d_2),
   b "stgb-315d-3" s315d_3 ("Der Versuch ist beim Ausrichten oder Durchführen strafbar") (h.attempt315d s315d_3),
   b "stgb-315d-4" s315d_4 (t "Fahrlässig verursachte Gefahr" threeYearsOrFine) (h.abs4_315d s315d_4),
   b "stgb-315d-5a" s315d_5a ("Tod, schwere Gesundheitsschädigung oder Massenschädigung durch die Tat") (h.conseq315d s315d_5a),
   b "stgb-315d-5p" s315d_5p (t "Erfolgsqualifikation" oneToTen) (h.abs5_315d s315d_5p),
   b "stgb-315d-5m" s315d_5m (t "Minder schwerer Fall" sixMonthsToFive) (h.minor315d s315d_5m),
   b "stgb-315e-1" s315e_1 ("Es gelten nur die §§ 315b und 315c, nicht die §§ 315 und 315a") (h.rail315e s315e_1),
   b "stgb-315f-1" s315f_1 ("Kann-Vorschrift: Einziehung des Kraftfahrzeugs im Ermessen des Gerichts") (h.eligible315f s315f_1),
   b "stgb-315f-2" s315f_2 ("Einziehung auch bei Dritteigentum nach § 74a (Ermessen)") (h.thirdParty315f s315f_2),
   b "stgb-316c-1p" s316c_1p (t "Angriff auf den Luft- und Seeverkehr" fiveUp) (h.abs1_316c s316c_1p),
   b "stgb-316c-1n1" s316c_1n1 ("Gewalt, Angriff auf die Entschlußfreiheit oder Machenschaften, um die Herrschaft zu erlangen") (h.nr1_316c s316c_1n1),
   b "stgb-316c-1n1a" s316c_1n1a ("Im zivilen Luftverkehr eingesetztes Luftfahrzeug im Flug") (h.aircraft316c s316c_1n1a),
   b "stgb-316c-1n1b" s316c_1n1b ("Im zivilen Seeverkehr eingesetztes Schiff") (h.ship316c s316c_1n1b),
   b "stgb-316c-1n2" s316c_1n2 ("Schusswaffengebrauch oder Unternehmen einer Explosion oder eines Brandes, um zu zerstören oder zu beschädigen") (h.nr2_316c s316c_1n2),
   b "stgb-316c-1s2" s316c_1s2 ("Dem Luftfahrzeug im Flug gleichgestellt") (h.equalised316c s316c_1s2),
   b "stgb-316c-2" s316c_2 (t "Minder schwerer Fall" oneToTen) (h.minor316c s316c_2),
   b "stgb-316c-3" s316c_3 (s!"Todesfolge: {lifeSentence.text} oder {tenUp.text}") (h.abs3_316c s316c_3),
   b "stgb-316c-4" s316c_4 (t "Vorbereitung" sixMonthsToFive) (h.abs4_316c s316c_4),
   b "stgb-323b-a" s323b_a ("Wissentliches Handeln gegenüber einem zur Entziehungskur Untergebrachten") (h.placed323b s323b_a),
   b "stgb-323b-b" s323b_b ("Verschaffen, Überlassen oder Verleiten zum Genuss ohne Erlaubnis") (h.act323b s323b_b),
   b "stgb-323b-p" s323b_p (t "Gefährdung einer Entziehungskur" oneYearOrFine) (h.abs_323b s323b_p)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Der Täter löscht den Brand freiwillig vor Eintritt eines erheblichen Schadens. -/
def repent : Act := { base with arson1 := .yes, arson306d := .no, extinguishes := .yes, voluntary := .yes, beforeDamage := .yes, extinguishedByOthers := .no, voluntaryEffort := .no, seriousEffort := .no }
/-- Fremder feuergefährdeter Betrieb, Brandgefahr ohne Gefährdung. -/
def fire : Act := { base with intent := .yes, negligent := .no, dangerIntent := .no, negligentDanger := .no, foreignThing := .yes, firePlant := .yes, agriPlant := .no, woodland := .no, cropField := .no, bringsDanger := .yes, lifeDanger := .no, thingDanger := .no }
/-- Führen eines Luftfahrzeugs im Rausch. -/
def air : Act := { base with intent := .yes, negligent := .no, dangerIntent := .no, negligentDanger := .no, drivesVehicle := .yes, intoxicated := .yes, impaired := .no, unableSafe := .yes, responsible := .no, grossBreach := .no, breachesRules := .no, railInRoad := .no, lifeDanger := .no, thingDanger := .no, aims := .yes, begun := .yes, completed := .yes }
/-- Teilnahme an einem nicht erlaubten Rennen im Straßenverkehr. -/
def race : Act := { base with intent := .yes, dangerIntent := .no, negligentDanger := .no, inRoad := .yes, unauthorisedRace := .yes, organises := .no, takesPart := .yes, drivesMotor := .yes, unadaptedSpeed := .no, grossWrong := .no, ruthless := .no, maxSpeedAim := .no, lifeDanger := .no, thingDanger := .no, death := .no, severeHarm := .no, massHarm := .no, negligentConsequence := .no, minor := .no, isMotorVehicle := .yes, vehicleRelated := .yes, thirdParty := .no, aims := .yes, begun := .yes, completed := .yes }
/-- Gewalt, um die Herrschaft über ein Flugzeug im Flug zu erlangen. -/
def hijack : Act := { base with intent := .yes, violence := .yes, attacksFreedom := .no, schemes := .no, controlAim := .yes, civilAircraft := .yes, civilShip := .no, inFlight := .yes, boarded := .no, loadingBegun := .no, notYetLeft := .no, unloadingOngoing := .no, destroyAim := .no, firearm := .no, undertakesBlast := .no, death := .no, reckless := .no, minor := .no, prepFor316c := .no, materials := .no, prepares := .no }
/-- Alkohol an einen Untergebrachten ohne Erlaubnis. -/
def cure : Act := { base with knowing := .yes, placedByOrder := .yes, placedNoConsent := .no, inCure := .yes, noPermission := .yes, intoxicant := .yes, supplies := .yes, leaves := .no, induces := .no }

def dangerRace : Act := { race with dangerIntent := .yes, lifeDanger := .yes }
def negAir : Act := { air with dangerIntent := .no, negligentDanger := .yes, lifeDanger := .yes }
def raceAttack : Act := { race with takesPart := .no, drivesMotor := .no, organises := .yes }

theorem taetige_reue_bei_brandstiftung_needs_the_fire_case_voluntary_extinguishing_and_the_time_before_damage :
    (repent.abs1_306e s306e_1).established ∧
    (({ repent with arson1 := .no } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with voluntary := .no } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with beforeDamage := .no } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with extinguishes := .no } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with voluntary := .unknown } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with extinguishes := .no, extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .yes } : Act).abs1_306e s306e_1).established ∧
    (({ repent with extinguishes := .no, extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .no } : Act).abs1_306e s306e_1).established == false ∧
    (({ repent with arson1 := .no, arson306d := .yes } : Act).abs2_306e s306e_2).established ∧
    (repent.abs2_306e s306e_2).established == false ∧
    (({ repent with arson1 := .no, arson306d := .yes, beforeDamage := .no } : Act).abs2_306e s306e_2).established == false ∧
    (({ repent with extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .yes } : Act).abs3_306e s306e_3).established ∧
    (({ repent with extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .no } : Act).abs3_306e s306e_3).established == false ∧
    (({ repent with extinguishedByOthers := .no, voluntaryEffort := .yes, seriousEffort := .yes } : Act).abs3_306e s306e_3).established == false ∧
    (({ repent with extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .yes, beforeDamage := .no } : Act).abs3_306e s306e_3).established == false ∧
    arsonBasic.valid := by
  decide +kernel

theorem brandgefahr_needs_a_foreign_listed_object_the_fire_danger_and_the_fault_form :
    (fire.abs1_306f s306f_1p).established ∧
    (fire.n1_306f s306f_1n1).established ∧
    (fire.n3_306f s306f_1n3).established == false ∧
    (({ fire with firePlant := .no, agriPlant := .yes } : Act).n2_306f s306f_1n2).established ∧
    (({ fire with firePlant := .no, woodland := .yes } : Act).abs1_306f s306f_1p).established ∧
    (({ fire with firePlant := .no, cropField := .yes } : Act).n4_306f s306f_1n4).established ∧
    (({ fire with firePlant := .no } : Act).abs1_306f s306f_1p).established == false ∧
    (({ fire with foreignThing := .no } : Act).abs1_306f s306f_1p).established == false ∧
    (({ fire with bringsDanger := .no } : Act).abs1_306f s306f_1p).established == false ∧
    (({ fire with intent := .no } : Act).abs1_306f s306f_1p).established == false ∧
    (({ fire with intent := .unknown } : Act).abs1_306f s306f_1p).established == false ∧
    (({ fire with dangerIntent := .yes, lifeDanger := .yes } : Act).abs2_306f s306f_2).established ∧
    (({ fire with dangerIntent := .yes, thingDanger := .yes } : Act).abs2_306f s306f_2).established ∧
    (({ fire with dangerIntent := .yes } : Act).abs2_306f s306f_2).established == false ∧
    (({ fire with lifeDanger := .yes } : Act).abs2_306f s306f_2).established == false ∧
    (({ fire with intent := .no, negligent := .yes } : Act).abs3a_306f s306f_3n1).established ∧
    (({ fire with intent := .no, negligent := .no } : Act).abs3a_306f s306f_3n1).established == false ∧
    (fire.abs3a_306f s306f_3n1).established == false ∧
    (({ fire with negligentDanger := .yes, lifeDanger := .yes } : Act).abs3b_306f s306f_3n2).established ∧
    (({ fire with negligentDanger := .yes, lifeDanger := .yes, dangerIntent := .yes } : Act).abs3b_306f s306f_3n2).established == false ∧
    (({ fire with negligentDanger := .yes } : Act).abs3b_306f s306f_3n2).established == false ∧
    (({ fire with negligentDanger := .yes, lifeDanger := .yes, intent := .no } : Act).abs3b_306f s306f_3n2).established == false ∧
    threeYearsOrFine.valid ∧ oneYearOrFine.valid := by
  decide +kernel

theorem verkehrsgefaehrdung_needs_the_unfitness_or_the_gross_breach_with_danger_and_the_rail_exception :
    (air.abs1_315a s315a_1).established ∧
    (air.nr1_315a s315a_1n1).established ∧
    (({ air with intoxicated := .no, impaired := .yes } : Act).abs1_315a s315a_1).established ∧
    (({ air with unableSafe := .no } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with drivesVehicle := .no } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with intoxicated := .no } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with intent := .no } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with railInRoad := .yes } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with railInRoad := .unknown } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with railInRoad := .yes } : Act).rail315e s315e_1).established ∧
    (air.rail315e s315e_1).established == false ∧
    (({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .yes, breachesRules := .yes, dangerIntent := .yes, lifeDanger := .yes } : Act).abs1_315a s315a_1).established ∧
    (({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .yes, breachesRules := .yes, dangerIntent := .yes } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .no, breachesRules := .yes, dangerIntent := .yes, lifeDanger := .yes } : Act).abs1_315a s315a_1).established == false ∧
    (({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .yes, breachesRules := .yes, thingDanger := .yes } : Act).nr2conduct_315a s315a_1n2).established ∧
    (({ air with completed := .no } : Act).attempt315a s315a_2).established ∧
    (air.attempt315a s315a_2).established == false ∧
    (({ air with completed := .no, aims := .no } : Act).attempt315a s315a_2).established == false ∧
    (negAir.abs3n1_315a s315a_3n1).established ∧
    (({ negAir with dangerIntent := .yes } : Act).abs3n1_315a s315a_3n1).established == false ∧
    (({ negAir with lifeDanger := .no } : Act).abs3n1_315a s315a_3n1).established == false ∧
    (negAir.abs3n2_315a s315a_3n2).established == false ∧
    (({ negAir with intent := .no, negligent := .yes } : Act).abs3n2_315a s315a_3n2).established ∧
    (({ negAir with intent := .no, negligent := .yes, negligentDanger := .no } : Act).abs3n2_315a s315a_3n2).established == false ∧
    fiveYearsOrFine.valid ∧ twoYearsOrFine.valid := by
  decide +kernel

theorem kraftfahrzeugrennen_need_the_race_the_driver_status_the_danger_and_the_consequence :
    (race.abs1_315d s315d_1p).established ∧
    (race.nr2_315d s315d_1n2).established ∧
    (race.nr1_315d s315d_1n1).established == false ∧
    (raceAttack.nr1_315d s315d_1n1).established ∧
    (raceAttack.abs1_315d s315d_1p).established ∧
    (({ race with takesPart := .no, unauthorisedRace := .no, unadaptedSpeed := .yes, grossWrong := .yes, ruthless := .yes, maxSpeedAim := .yes } : Act).nr3_315d s315d_1n3).established ∧
    (({ race with takesPart := .no, unadaptedSpeed := .yes, grossWrong := .yes, ruthless := .yes, maxSpeedAim := .no } : Act).abs1_315d s315d_1p).established == false ∧
    (({ race with inRoad := .no } : Act).abs1_315d s315d_1p).established == false ∧
    (({ race with drivesMotor := .no } : Act).abs1_315d s315d_1p).established == false ∧
    (({ race with intent := .no } : Act).abs1_315d s315d_1p).established == false ∧
    (dangerRace.abs2_315d s315d_2).established ∧
    (race.abs2_315d s315d_2).established == false ∧
    (({ dangerRace with lifeDanger := .no, thingDanger := .yes } : Act).abs2_315d s315d_2).established ∧
    (({ dangerRace with lifeDanger := .no } : Act).abs2_315d s315d_2).established == false ∧
    (({ raceAttack with dangerIntent := .yes, lifeDanger := .yes } : Act).abs2_315d s315d_2).established == false ∧
    (({ raceAttack with completed := .no } : Act).attempt315d s315d_3).established ∧
    (raceAttack.attempt315d s315d_3).established == false ∧
    (({ race with negligentDanger := .yes, lifeDanger := .yes } : Act).abs4_315d s315d_4).established ∧
    (({ race with negligentDanger := .yes, lifeDanger := .yes, dangerIntent := .yes } : Act).abs4_315d s315d_4).established == false ∧
    (({ dangerRace with death := .yes, negligentConsequence := .yes } : Act).abs5_315d s315d_5p).established ∧
    (({ dangerRace with massHarm := .yes, negligentConsequence := .yes } : Act).abs5_315d s315d_5p).established ∧
    (({ dangerRace with death := .yes } : Act).abs5_315d s315d_5p).established == false ∧
    (({ dangerRace with death := .yes, negligentConsequence := .no } : Act).abs5_315d s315d_5p).established == false ∧
    (({ race with death := .yes, negligentConsequence := .yes } : Act).abs5_315d s315d_5p).established == false ∧
    (({ dangerRace with severeHarm := .yes, negligentConsequence := .yes, minor := .yes } : Act).minor315d s315d_5m).established ∧
    (({ dangerRace with severeHarm := .yes, negligentConsequence := .yes } : Act).minor315d s315d_5m).established == false ∧
    (dangerRace.eligible315f s315f_1).established ∧
    (race.eligible315f s315f_1).established ∧
    (({ race with isMotorVehicle := .no } : Act).eligible315f s315f_1).established == false ∧
    (({ race with vehicleRelated := .no } : Act).eligible315f s315f_1).established == false ∧
    (raceAttack.eligible315f s315f_1).established == false ∧
    (({ race with negligentDanger := .yes, lifeDanger := .yes } : Act).eligible315f s315f_1).established ∧
    (({ race with thirdParty := .yes } : Act).thirdParty315f s315f_2).established ∧
    (race.thirdParty315f s315f_2).established == false ∧
    (({ raceAttack with thirdParty := .yes } : Act).thirdParty315f s315f_2).established == false ∧
    twoYearsOrFine.valid ∧ threeYearsOrFine.valid ∧ oneToTen.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem angriffe_auf_den_luft_und_seeverkehr_need_the_means_the_aim_the_craft_and_distinguish_the_consequence :
    (hijack.abs1_316c s316c_1p).established ∧
    (hijack.nr1_316c s316c_1n1).established ∧
    (hijack.aircraft316c s316c_1n1a).established ∧
    (hijack.ship316c s316c_1n1b).established == false ∧
    (({ hijack with civilAircraft := .no, civilShip := .yes } : Act).ship316c s316c_1n1b).established ∧
    (({ hijack with civilAircraft := .no, civilShip := .yes } : Act).abs1_316c s316c_1p).established ∧
    (({ hijack with violence := .no } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with violence := .no, schemes := .yes } : Act).abs1_316c s316c_1p).established ∧
    (({ hijack with controlAim := .no } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with inFlight := .no } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with inFlight := .no, boarded := .yes } : Act).abs1_316c s316c_1p).established ∧
    (({ hijack with inFlight := .no, boarded := .yes } : Act).equalised316c s316c_1s2).established ∧
    (({ hijack with inFlight := .no, unloadingOngoing := .yes } : Act).equalised316c s316c_1s2).established ∧
    (({ hijack with inFlight := .no, loadingBegun := .yes } : Act).equalised316c s316c_1s2).established ∧
    (({ hijack with inFlight := .no, notYetLeft := .yes } : Act).equalised316c s316c_1s2).established ∧
    (({ hijack with inFlight := .no } : Act).equalised316c s316c_1s2).established == false ∧
    (({ hijack with intent := .no } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with violence := .no, controlAim := .no, destroyAim := .yes, firearm := .yes } : Act).nr2_316c s316c_1n2).established ∧
    (({ hijack with violence := .no, controlAim := .no, destroyAim := .yes, undertakesBlast := .yes } : Act).abs1_316c s316c_1p).established ∧
    (({ hijack with violence := .no, controlAim := .no, destroyAim := .yes } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with violence := .no, controlAim := .no, destroyAim := .yes, firearm := .yes, civilAircraft := .no } : Act).abs1_316c s316c_1p).established == false ∧
    (({ hijack with minor := .yes } : Act).minor316c s316c_2).established ∧
    (hijack.minor316c s316c_2).established == false ∧
    (({ hijack with death := .yes, reckless := .yes } : Act).abs3_316c s316c_3).established ∧
    (({ hijack with death := .yes, reckless := .no } : Act).abs3_316c s316c_3).established == false ∧
    (({ hijack with death := .no, reckless := .yes } : Act).abs3_316c s316c_3).established == false ∧
    (({ hijack with violence := .no, death := .yes, reckless := .yes } : Act).abs3_316c s316c_3).established == false ∧
    (({ hijack with prepFor316c := .yes, materials := .yes, prepares := .yes } : Act).abs4_316c s316c_4).established ∧
    (({ hijack with prepFor316c := .yes, materials := .yes, prepares := .no } : Act).abs4_316c s316c_4).established == false ∧
    (({ hijack with prepFor316c := .no, materials := .yes, prepares := .yes } : Act).abs4_316c s316c_4).established == false ∧
    (({ hijack with prepFor316c := .yes, materials := .no, prepares := .yes } : Act).abs4_316c s316c_4).established == false ∧
    fiveUp.valid ∧ oneToTen.valid ∧ tenUp.valid ∧ lifeSentence.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem gefaehrdung_einer_entziehungskur_needs_knowledge_the_placement_the_lack_of_permission_and_the_act :
    (cure.abs_323b s323b_p).established ∧
    (cure.placed323b s323b_a).established ∧
    (cure.act323b s323b_b).established ∧
    (({ cure with placedByOrder := .no, placedNoConsent := .yes } : Act).abs_323b s323b_p).established ∧
    (({ cure with placedByOrder := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with inCure := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with knowing := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with knowing := .unknown } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with noPermission := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with intoxicant := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with supplies := .no } : Act).abs_323b s323b_p).established == false ∧
    (({ cure with supplies := .no, leaves := .yes } : Act).abs_323b s323b_p).established ∧
    (({ cure with supplies := .no, induces := .yes } : Act).abs_323b s323b_p).established ∧
    oneYearOrFine.valid := by
  decide +kernel


private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und Fahrlässigkeit, Gefährdung, Erfolge, Fahrzeug- und Tatbezug, Freiwilligkeit und Brandentwicklung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "306e-fire-extinguished" "Der Täter löscht den Brand freiwillig, bevor ein erheblicher Schaden entsteht." (repent),
  demo "306e-negligent-arson" "Tätige Reue bei fahrlässiger Brandstiftung nach § 306d." ({ repent with arson1 := .no, arson306d := .yes }),
  demo "306e-others-extinguish" "Andere löschen den Brand; der Täter bemüht sich freiwillig und ernsthaft." ({ repent with extinguishes := .no, extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .yes }),
  demo "306e-effort-not-serious" "Der Täter bemüht sich nicht ernsthaft." ({ repent with extinguishes := .no, extinguishedByOthers := .yes, voluntaryEffort := .yes, seriousEffort := .no }),
  demo "306e-late" "Der erhebliche Schaden ist bereits entstanden." ({ repent with beforeDamage := .no }),
  demo "306e-not-voluntary" "Der Täter löscht den Brand nicht freiwillig." ({ repent with voluntary := .no }),
  demo "306e-other-offence" "Es liegt kein Fall der §§ 306 bis 306b vor." ({ repent with arson1 := .no }),
  demo "306f-plant" "Ein fremder feuergefährdeter Betrieb wird durch Rauchen in Brandgefahr gebracht." (fire),
  demo "306f-agri" "Eine fremde Anlage der Landwirtschaft mit Erzeugnissen." ({ fire with firePlant := .no, agriPlant := .yes }),
  demo "306f-woodland" "Ein fremder Wald." ({ fire with firePlant := .no, woodland := .yes }),
  demo "306f-field" "Ein fremdes bestelltes Feld." ({ fire with firePlant := .no, cropField := .yes }),
  demo "306f-endangering" "Die Brandgefahr gefährdet Leib oder Leben eines Menschen." ({ fire with dangerIntent := .yes, lifeDanger := .yes }),
  demo "306f-negligent" "Der Täter handelt fahrlässig." ({ fire with intent := .no, negligent := .yes }),
  demo "306f-negligent-danger" "Die Gefahr wird fahrlässig verursacht." ({ fire with negligentDanger := .yes, lifeDanger := .yes }),
  demo "306f-own-thing" "Die Sache gehört dem Täter." ({ fire with foreignThing := .no }),
  demo "306f-other-object" "Keine der aufgezählten Sachen." ({ fire with firePlant := .no }),
  demo "306f-no-fire-danger" "Es entsteht keine Brandgefahr." ({ fire with bringsDanger := .no }),
  demo "315a-drunk-pilot" "Ein Pilot führt ein Luftfahrzeug im Rausch." (air),
  demo "315a-impaired" "Der Führer ist durch einen körperlichen Mangel fahruntüchtig." ({ air with intoxicated := .no, impaired := .yes }),
  demo "315a-able-to-drive" "Der Führer ist fahrtüchtig." ({ air with unableSafe := .no }),
  demo "315a-gross-breach" "Der Verantwortliche verstößt grob pflichtwidrig und gefährdet einen Menschen." ({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .yes, breachesRules := .yes, dangerIntent := .yes, lifeDanger := .yes }),
  demo "315a-no-endangerment" "Der grobe Verstoß führt zu keiner Gefährdung." ({ air with drivesVehicle := .no, intoxicated := .no, unableSafe := .no, responsible := .yes, grossBreach := .yes, breachesRules := .yes, dangerIntent := .yes }),
  demo "315a-attempt" "Der Führer setzt zur Fahrt an, sie beginnt nicht." ({ air with completed := .no }),
  demo "315a-negligent-danger" "Der Führer fährt im Rausch und verursacht die Gefahr fahrlässig." (negAir),
  demo "315a-negligent-both" "Der Führer handelt fahrlässig und verursacht die Gefahr fahrlässig." ({ negAir with intent := .no, negligent := .yes }),
  demo "315e-rail-in-road" "Die Schienenbahn nimmt am Straßenverkehr teil." ({ air with railInRoad := .yes }),
  demo "315d-participant" "Der Fahrer nimmt an einem nicht erlaubten Rennen teil." (race),
  demo "315d-organiser" "Der Täter richtet ein nicht erlaubtes Rennen aus." (raceAttack),
  demo "315d-speed" "Der Fahrer fährt rücksichtslos, um die höchstmögliche Geschwindigkeit zu erreichen." ({ race with takesPart := .no, unauthorisedRace := .no, unadaptedSpeed := .yes, grossWrong := .yes, ruthless := .yes, maxSpeedAim := .yes }),
  demo "315d-no-speed-aim" "Die Fahrt dient nicht dem Erreichen der Höchstgeschwindigkeit." ({ race with takesPart := .no, unadaptedSpeed := .yes, grossWrong := .yes, ruthless := .yes, maxSpeedAim := .no }),
  demo "315d-endangering" "Das Rennen gefährdet einen Menschen." (dangerRace),
  demo "315d-attempt" "Der Veranstalter setzt an, das Rennen findet nicht statt." ({ raceAttack with completed := .no }),
  demo "315d-negligent-danger" "Die Gefahr wird fahrlässig verursacht." ({ race with negligentDanger := .yes, lifeDanger := .yes }),
  demo "315d-death" "Das Rennen führt zum Tod eines Menschen." ({ dangerRace with death := .yes, negligentConsequence := .yes }),
  demo "315d-death-minor" "Minder schwerer Fall der Erfolgsqualifikation." ({ dangerRace with severeHarm := .yes, negligentConsequence := .yes, minor := .yes }),
  demo "315d-no-fault-for-consequence" "Der Erfolg ist dem Täter nicht einmal fahrlässig zuzurechnen." ({ dangerRace with death := .yes, negligentConsequence := .no }),
  demo "315d-not-in-road-traffic" "Die Fahrt findet nicht im Straßenverkehr statt." ({ race with inRoad := .no }),
  demo "315f-third-party-vehicle" "Das Fahrzeug gehört einem Dritten." ({ race with thirdParty := .yes }),
  demo "315f-organiser-vehicle" "Das Fahrzeug des Veranstalters bezieht sich nur auf Nummer 1." ({ raceAttack with thirdParty := .yes }),
  demo "315f-no-motor-vehicle" "Das Fahrzeug ist kein Kraftfahrzeug." ({ race with isMotorVehicle := .no }),
  demo "315f-race-vehicle" "Das Fahrzeug eines Rennteilnehmers." (race),
  demo "315e-road-vehicle" "Ein Luftfahrzeug ohne Schienenbahn im Straßenverkehr." (air),
  demo "316c-aircraft" "Gewalt, um die Herrschaft über ein Flugzeug im Flug zu erlangen." (hijack),
  demo "316c-ship" "Machenschaften, um die Herrschaft über ein Schiff zu erlangen." ({ hijack with civilAircraft := .no, civilShip := .yes, violence := .no, schemes := .yes }),
  demo "316c-boarded" "Das Flugzeug ist bereits betreten." ({ hijack with inFlight := .no, boarded := .yes }),
  demo "316c-unloading" "Die Entladung ist noch nicht abgeschlossen." ({ hijack with inFlight := .no, unloadingOngoing := .yes }),
  demo "316c-parked" "Das Flugzeug ist weder im Flug noch beladen oder entladen." ({ hijack with inFlight := .no }),
  demo "316c-destroy" "Schusswaffengebrauch, um das Flugzeug zu zerstören." ({ hijack with violence := .no, controlAim := .no, destroyAim := .yes, firearm := .yes }),
  demo "316c-explosion" "Der Täter unternimmt eine Explosion." ({ hijack with violence := .no, controlAim := .no, destroyAim := .yes, undertakesBlast := .yes }),
  demo "316c-no-means" "Ohne Waffengebrauch und ohne Unternehmen einer Explosion." ({ hijack with violence := .no, controlAim := .no, destroyAim := .yes }),
  demo "316c-minor" "Minder schwerer Fall." ({ hijack with minor := .yes }),
  demo "316c-death" "Der Täter verursacht leichtfertig den Tod." ({ hijack with death := .yes, reckless := .yes }),
  demo "316c-death-not-reckless" "Der Tod ist nicht leichtfertig verursacht." ({ hijack with death := .yes, reckless := .no }),
  demo "316c-preparation" "Der Täter verschafft sich Sprengstoff zur Vorbereitung." ({ hijack with prepFor316c := .yes, materials := .yes, prepares := .yes }),
  demo "316c-preparation-other-aim" "Der Sprengstoff dient keiner Tat nach Absatz 1." ({ hijack with prepFor316c := .no, materials := .yes, prepares := .yes }),
  demo "316c-no-control-aim" "Es fehlt die Absicht, die Herrschaft zu erlangen." ({ hijack with controlAim := .no }),
  demo "323b-alcohol" "Der Täter verschafft einem Untergebrachten Alkohol." (cure),
  demo "323b-no-consent" "Der Untergebrachte ist ohne Einwilligung untergebracht." ({ cure with placedByOrder := .no, placedNoConsent := .yes }),
  demo "323b-leaves" "Der Täter überlässt Rauschmittel." ({ cure with supplies := .no, leaves := .yes }),
  demo "323b-induces" "Der Täter verleitet zum Genuss." ({ cure with supplies := .no, induces := .yes }),
  demo "323b-permitted" "Der Anstaltsleiter hat es erlaubt." ({ cure with noPermission := .no }),
  demo "323b-no-knowledge" "Der Täter handelt nicht wissentlich." ({ cure with knowing := .no }),
  demo "323b-no-cure" "Der andere ist nicht zu einer Entziehungskur untergebracht." ({ cure with inCure := .no })
]

end Examples

def package : Package := ⟨"public-danger-two",
  "Tätige Reue bei Brandstiftung, Brandgefahr, Gefährdung des Bahn-, Schiffs- und Luftverkehrs, verbotene Kraftfahrzeugrennen, Einziehung, Angriffe auf den Luft- und Seeverkehr und Gefährdung einer Entziehungskur nach §§ 306e bis 323b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PublicDangerTwo
