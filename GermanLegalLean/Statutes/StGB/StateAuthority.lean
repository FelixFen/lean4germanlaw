import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.StateAuthority

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 111
abbrev s111A1a := "stgb.111.1.1.public-call-by-assembly-or-content-to-an-unlawful-act"
abbrev s111A1r := "stgb.111.1.1.punishment-like-an-instigator"
abbrev s111A2 := "stgb.111.2.1.call-without-success"
abbrev s111A2c := "stgb.111.2.2.cap-at-the-penalty-for-a-successful-call"
abbrev s111A2m := "stgb.111.2.2.mitigation-under-section-49-paragraph-1-number-2"
-- § 115
abbrev s115A1 := "stgb.115.1.1.protection-of-police-powers-holders-and-investigators"
abbrev s115A2 := "stgb.115.2.1.protection-of-persons-called-in-to-assist"
abbrev s115A3a := "stgb.115.3.1.resistance-to-rescue-workers"
abbrev s115A3b := "stgb.115.3.2.assault-on-rescue-workers"
-- § 120
abbrev s120A1 := "stgb.120.1.1.freeing-inducing-or-aiding-the-escape-of-a-prisoner"
abbrev s120R1 := "stgb.120.1.1.punishment-for-freeing-a-prisoner"
abbrev s120A2 := "stgb.120.2.1.offender-bound-to-prevent-the-escape"
abbrev s120R2 := "stgb.120.2.1.punishment-of-the-bound-offender"
abbrev s120A3 := "stgb.120.3.1.attempt-punishable"
abbrev s120A4 := "stgb.120.4.1.persons-detained-by-official-order-equated"
-- § 121
abbrev s121A1 := "stgb.121.1.1.prisoners-banding-together-with-united-forces"
abbrev s121N1 := "stgb.121.1.1.1.coercing-or-assaulting-an-official"
abbrev s121N2 := "stgb.121.1.1.2.breaking-out-by-force"
abbrev s121N3 := "stgb.121.1.1.3.helping-another-prisoner-break-out-by-force"
abbrev s121R1 := "stgb.121.1.1.punishment-for-prisoner-mutiny"
abbrev s121A2 := "stgb.121.2.1.attempt-punishable"
abbrev s121A3s := "stgb.121.3.1.especially-serious-case"
abbrev s121A3r := "stgb.121.3.2.regular-examples-of-especially-serious-cases"
abbrev s121R1n := "stgb.121.3.2.1.carrying-a-firearm"
abbrev s121R2n := "stgb.121.3.2.2.carrying-another-weapon-to-use-it"
abbrev s121R3n := "stgb.121.3.2.3.endangering-life-or-health-by-violence"
abbrev s121A4 := "stgb.121.4.1.persons-in-preventive-detention-equated"
-- § 152c
abbrev s152cA1 := "stgb.152c.1.1.preparing-a-theft-or-embezzlement-of-payment-instruments"
abbrev s152cN1 := "stgb.152c.1.1.1.programs-or-devices-for-the-offence"
abbrev s152cN2 := "stgb.152c.1.1.2.passwords-or-security-codes"
abbrev s152cR1 := "stgb.152c.1.1.punishment-for-preparing-the-theft-of-payment-instruments"
abbrev s152cA2a := "stgb.152c.2.1.voluntary-withdrawal-by-reference-to-section-149"
abbrev s152cA2b := "stgb.152c.2.2.secured-instruments-by-reference-to-section-152a"
-- § 282
abbrev s282A1 := "stgb.282.1.objects-of-the-listed-forgery-offences"
abbrev s282A1k := "stgb.282.1.may-be-confiscated"
abbrev s282A2 := "stgb.282.2.cases-of-section-275"
abbrev s282A2m := "stgb.282.2.forgery-means-must-be-confiscated"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- §§ 114 Abs. 1, 121 Abs. 1: drei Monate bis fünf Jahre. -/
def threeMonthsToFive : Range := { minMonths := 3, maxMonths := 60 }
/-- § 121 Abs. 3: sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := { minMonths := 6, maxMonths := 120 }

/-- § 111 Abs. 2 Satz 2: höchstens die gemilderte (§ 49 Abs. 1 Nr. 2) Höchststrafe der Haupttat, nie über fünf Jahren. -/
def failedCall (target : Range) : Range :=
  { maxMonths := Nat.min 60 (Mitigation.mandatory target).maxMonths, fineMaxRates := some 360 }

structure Act where
  actor : String
  /-- Strafrahmen der rechtswidrigen Tat, zu der aufgefordert wird (§ 111). -/
  targetRange : Range := {}
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  -- Versuch
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 111
  publicly : Evidence := .unknown
  inAssembly : Evidence := .unknown
  spreadsContent : Evidence := .unknown
  callsToAct : Evidence := .unknown
  unlawfulDeed : Evidence := .unknown
  success : Evidence := .unknown
  -- § 115
  policeRights : Evidence := .unknown
  investigator : Evidence := .unknown
  notOfficial : Evidence := .unknown
  assistant : Evidence := .unknown
  resists : Evidence := .unknown
  attacks : Evidence := .unknown
  enforcement : Evidence := .unknown
  inDuty : Evidence := .unknown
  lawfulAct : Evidence := .unknown
  rescueWorker : Evidence := .unknown
  emergency : Evidence := .unknown
  hindersRescue : Evidence := .unknown
  attacksRescue : Evidence := .unknown
  -- §§ 120, 121
  prisoner : Evidence := .unknown
  frees : Evidence := .unknown
  induces : Evidence := .unknown
  aids : Evidence := .unknown
  dutyToPrevent : Evidence := .unknown
  byOrder : Evidence := .unknown
  inInstitution : Evidence := .unknown
  preventiveDetention : Evidence := .unknown
  gathered : Evidence := .unknown
  unitedForces : Evidence := .unknown
  victimOfficial : Evidence := .unknown
  coerces : Evidence := .unknown
  attacksVictim : Evidence := .unknown
  breaksOut : Evidence := .unknown
  helpsBreakOut : Evidence := .unknown
  severeCase : Evidence := .unknown
  firearm : Evidence := .unknown
  weapon : Evidence := .unknown
  weaponToUse : Evidence := .unknown
  violence : Evidence := .unknown
  deathDanger : Evidence := .unknown
  ruleRebutted : Evidence := .unknown
  -- § 152c
  theftOrEmbezzlement : Evidence := .unknown
  aimedAtInstruments : Evidence := .unknown
  prepares : Evidence := .unknown
  secured : Evidence := .unknown
  programs : Evidence := .unknown
  codes : Evidence := .unknown
  handles : Evidence := .unknown
  voluntary : Evidence := .unknown
  givesUp : Evidence := .unknown
  dangerAverted : Evidence := .unknown
  avertedByOthers : Evidence := .unknown
  seriousEffort : Evidence := .unknown
  meansHandled : Evidence := .unknown
  -- § 282
  relates : Evidence := .unknown
  o267 : Evidence := .unknown
  o268 : Evidence := .unknown
  o271 : Evidence := .unknown
  o273 : Evidence := .unknown
  o276 : Evidence := .unknown
  o279 : Evidence := .unknown
  o275 : Evidence := .unknown
  forgeryMeans : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.attempt (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will die Tat begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 111
def Act.call111 (h : Act) (s : String) : Guard := .all [h.vors s,
  .any [f "Öffentlich" h.publicly s, f "In einer Versammlung" h.inAssembly s,
        f "Durch Verbreiten eines Inhalts (§ 11 Abs. 3)" h.spreadsContent s],
  f "Fordert zu einer Tat auf" h.callsToAct s,
  f "Die Tat, zu der aufgefordert wird, ist rechtswidrig" h.unlawfulDeed s]
def Act.succeeded111 (h : Act) (s : String) : Guard := .all [h.call111 s, f "Die Aufforderung hat Erfolg" h.success s]
def Act.failed111 (h : Act) (s : String) : Guard := .all [h.call111 s, .neg (f "Die Aufforderung hat Erfolg" h.success s)]

-- § 115
def Act.police115 (h : Act) (s : String) : Guard := .all [
  f "Ohne Amtsträger zu sein" h.notOfficial s,
  .any [f "Hat die Rechte und Pflichten eines Polizeibeamten" h.policeRights s,
        f "Ermittlungsperson der Staatsanwaltschaft" h.investigator s]]
def Act.assist115 (h : Act) (s : String) : Guard := f "Zur Unterstützung bei der Diensthandlung hinzugezogen" h.assistant s
/-- Widerstand im Sinne des § 113: Gewalt oder Drohung mit Gewalt bei einer rechtmäßigen Vollstreckungshandlung. -/
def Act.res113 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Leistet Widerstand mit Gewalt oder durch Drohung mit Gewalt" h.resists s,
  f "Bei einer Vollstreckungshandlung" h.enforcement s,
  f "Die Diensthandlung ist rechtmäßig (§ 113 Abs. 3)" h.lawfulAct s]
/-- Tätlicher Angriff im Sinne des § 114; die Rechtmäßigkeit gilt nur bei Vollstreckungshandlungen (§ 114 Abs. 3). -/
def Act.att114 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Greift tätlich an" h.attacks s,
  f "Bei einer Diensthandlung" h.inDuty s,
  .any [.neg (f "Die Diensthandlung ist eine Vollstreckungshandlung" h.enforcement s),
        f "Die Diensthandlung ist rechtmäßig" h.lawfulAct s]]
def Act.res115 (h : Act) (prot : Guard) (s : String) : Guard := .all [prot, h.res113 s]
def Act.att115 (h : Act) (prot : Guard) (s : String) : Guard := .all [prot, h.att114 s]
def Act.rescue115 (h : Act) (s : String) : Guard := .all [
  f "Hilfeleistender der Feuerwehr, des Katastrophenschutzes, eines Rettungsdienstes, eines ärztlichen Notdienstes oder einer Notaufnahme" h.rescueWorker s,
  f "Bei Unglücksfällen, gemeiner Gefahr oder Not" h.emergency s]
def Act.rescueRes115 (h : Act) (s : String) : Guard := .all [h.vors s, h.rescue115 s,
  f "Behindert durch Gewalt oder durch Drohung mit Gewalt" h.hindersRescue s]
def Act.rescueAtt115 (h : Act) (s : String) : Guard := .all [h.vors s, h.rescue115 s,
  f "Greift die Hilfeleistenden tätlich an" h.attacksRescue s]

-- § 120
def Act.prisoner120 (h : Act) (s : String) : Guard := .any [
  f "Gefangener" h.prisoner s,
  .all [f "Auf behördliche Anordnung" h.byOrder s, f "In einer Anstalt verwahrt" h.inInstitution s]]
def Act.abs1_120 (h : Act) (s : String) : Guard := .all [h.vors s, h.prisoner120 s,
  .any [f "Befreit den Gefangenen" h.frees s, f "Verleitet ihn zum Entweichen" h.induces s,
        f "Fördert das Entweichen" h.aids s]]
def Act.duty120 (h : Act) (s : String) : Guard :=
  f "Als Amtsträger oder für den öffentlichen Dienst besonders Verpflichteter gehalten, das Entweichen zu verhindern" h.dutyToPrevent s
def Act.basic120 (h : Act) (s : String) : Guard := .all [h.abs1_120 s, .neg (h.duty120 s)]
def Act.qual120 (h : Act) (s : String) : Guard := .all [h.abs1_120 s, h.duty120 s]
def Act.equated120 (h : Act) (s : String) : Guard := .all [
  f "Auf behördliche Anordnung" h.byOrder s, f "In einer Anstalt verwahrt" h.inInstitution s]

-- § 121
def Act.prisoner121 (h : Act) (s : String) : Guard := .any [
  f "Gefangener" h.prisoner s, f "In der Sicherungsverwahrung untergebracht (Abs. 4)" h.preventiveDetention s]
def Act.band121 (h : Act) (s : String) : Guard := .all [h.vors s, h.prisoner121 s,
  f "Zusammenrottung" h.gathered s, f "Mit vereinten Kräften" h.unitedForces s]
def Act.n1_121 (h : Act) (s : String) : Guard := .all [
  f "Anstaltsbeamter, anderer Amtsträger oder mit Beaufsichtigung, Betreuung oder Untersuchung Beauftragter" h.victimOfficial s,
  .any [f "Nötigt (§ 240)" h.coerces s, f "Greift tätlich an" h.attacksVictim s]]
def Act.n2_121 (h : Act) (s : String) : Guard := f "Bricht gewaltsam aus" h.breaksOut s
def Act.n3_121 (h : Act) (s : String) : Guard := f "Verhilft gewaltsam einem Gefangenen zum Ausbruch" h.helpsBreakOut s
def Act.abs1_121 (h : Act) (s : String) : Guard := .all [h.band121 s, .any [h.n1_121 s, h.n2_121 s, h.n3_121 s]]
def Act.severe121 (h : Act) (s : String) : Guard :=
  .all [h.abs1_121 s, f "Besonders schwerer Fall nach der Gesamtwürdigung" h.severeCase s]
def Act.r1_121 (h : Act) (s : String) : Guard :=
  f "Der Täter oder ein anderer Beteiligter führt eine Schusswaffe bei sich" h.firearm s
def Act.r2_121 (h : Act) (s : String) : Guard := .all [
  f "Der Täter oder ein anderer Beteiligter führt eine andere Waffe oder ein anderes gefährliches Werkzeug bei sich" h.weapon s,
  f "Um diese oder dieses bei der Tat zu verwenden" h.weaponToUse s]
def Act.r3_121 (h : Act) (s : String) : Guard := .all [
  f "Durch eine Gewalttätigkeit" h.violence s,
  f "Bringt einen anderen in die Gefahr des Todes oder einer schweren Gesundheitsschädigung" h.deathDanger s]
def Act.regular121 (h : Act) (s : String) : Guard := .all [h.abs1_121 s,
  .any [h.r1_121 s, h.r2_121 s, h.r3_121 s],
  .neg (f "Die Regelwirkung ist durch die Gesamtwürdigung widerlegt" h.ruleRebutted s)]

-- § 152c
def Act.target152c (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Straftat nach § 242 oder § 246" h.theftOrEmbezzlement s,
  f "Gerichtet auf die Erlangung von Zahlungskarten, Schecks, Wechseln oder anderen körperlichen unbaren Zahlungsinstrumenten" h.aimedAtInstruments s,
  f "Bereitet die Tat vor" h.prepares s]
def Act.secured152c (h : Act) (s : String) : Guard :=
  f "Die Zahlungsinstrumente sind durch Ausgestaltung oder Codierung besonders gegen Nachahmung gesichert (§ 152a Abs. 4)" h.secured s
def Act.n1_152c (h : Act) (s : String) : Guard := .all [
  f "Computerprogramme oder Vorrichtungen, deren Zweck die Begehung einer solchen Tat ist" h.programs s,
  f "Stellt her, verschafft sich oder einem anderen oder überlässt einem anderen" h.handles s]
def Act.n2_152c (h : Act) (s : String) : Guard := .all [
  f "Passwörter oder sonstige Sicherungscodes, die zur Begehung einer solchen Tat geeignet sind" h.codes s,
  f "Stellt her, verschafft sich oder einem anderen oder überlässt einem anderen" h.handles s]
def Act.abs1_152c (h : Act) (s : String) : Guard :=
  .all [h.target152c s, .any [h.n1_152c s, h.n2_152c s], h.secured152c s]
/-- § 149 Abs. 2 und 3 entsprechend: freiwillige Aufgabe oder ernsthaftes Bemühen, dazu Beseitigung der Mittel. -/
def Act.repent152c (h : Act) (s : String) : Guard := .all [
  f "Freiwillig" h.voluntary s,
  .any [.all [f "Gibt die Ausführung der vorbereiteten Tat auf" h.givesUp s,
              f "Wendet die Gefahr weiterer Vorbereitung oder Ausführung ab oder verhindert die Vollendung" h.dangerAverted s],
        .all [f "Die Gefahr wird ohne Zutun des Täters abgewendet oder die Vollendung verhindert (§ 149 Abs. 3)" h.avertedByOthers s,
              f "Ernsthaftes Bemühen des Täters" h.seriousEffort s]],
  f "Vernichtet die noch brauchbaren Fälschungsmittel, macht sie unbrauchbar, zeigt sie an oder liefert sie ab" h.meansHandled s]
def Act.pun152c (h : Act) (s : String) : Guard := .all [h.abs1_152c s, .neg (h.repent152c s)]
def Act.exempt152c (h : Act) (s : String) : Guard := .all [h.abs1_152c s, h.repent152c s]

-- § 282
def Act.listed282 (h : Act) (s : String) : Guard := .all [
  f "Gegenstand, auf den sich die Straftat bezieht" h.relates s,
  .any [f "Straftat nach § 267" h.o267 s, f "Straftat nach § 268" h.o268 s,
        f "Straftat nach § 271 Abs. 2 oder 3" h.o271 s, f "Straftat nach § 273" h.o273 s,
        f "Straftat nach § 276, auch in Verbindung mit § 276a" h.o276 s, f "Straftat nach § 279" h.o279 s]]
def Act.means282 (h : Act) (s : String) : Guard := .all [
  f "Straftat nach § 275, auch in Verbindung mit § 276a" h.o275 s,
  f "Die dort bezeichneten Fälschungsmittel" h.forgeryMeans s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-111-1a" s111A1a "Öffentliche Aufforderung zu einer rechtswidrigen Tat" (h.call111 s111A1a),
   b "stgb-111-1r" s111A1r s!"Bestrafung wie ein Anstifter: {h.targetRange.text}" (h.succeeded111 s111A1r),
   b "stgb-111-2" s111A2 (t "Aufforderung ohne Erfolg" fiveYearsOrFine) (h.failed111 s111A2),
   b "stgb-111-2c" s111A2c (t "Obergrenze bei erfolgloser Aufforderung" (failedCall h.targetRange)) (h.failed111 s111A2c),
   b "stgb-111-2m" s111A2m (t "Milderung nach § 49 Abs. 1 Nr. 2" (failedCall h.targetRange)) (h.failed111 s111A2m),
   b "stgb-115-1r" s115A1 (t "Widerstand gegen Polizeibeamte ohne Amtsträgereigenschaft nach § 113" threeYearsOrFine) (h.res115 (h.police115 s115A1) s115A1),
   b "stgb-115-1a" s115A1 (t "Tätlicher Angriff auf Polizeibeamte ohne Amtsträgereigenschaft nach § 114" threeMonthsToFive) (h.att115 (h.police115 s115A1) s115A1),
   b "stgb-115-2r" s115A2 (t "Widerstand gegen hinzugezogene Unterstützer nach § 113" threeYearsOrFine) (h.res115 (h.assist115 s115A2) s115A2),
   b "stgb-115-2a" s115A2 (t "Tätlicher Angriff auf hinzugezogene Unterstützer nach § 114" threeMonthsToFive) (h.att115 (h.assist115 s115A2) s115A2),
   b "stgb-115-3a" s115A3a (t "Behindern von Hilfeleistenden nach § 113" threeYearsOrFine) (h.rescueRes115 s115A3a),
   b "stgb-115-3b" s115A3b (t "Tätlicher Angriff auf Hilfeleistende nach § 114" threeMonthsToFive) (h.rescueAtt115 s115A3b),
   b "stgb-120-1" s120A1 "Befreien, Verleiten zum Entweichen oder Fördern des Entweichens eines Gefangenen" (h.abs1_120 s120A1),
   b "stgb-120-r1" s120R1 (t "Gefangenenbefreiung" threeYearsOrFine) (h.basic120 s120R1),
   b "stgb-120-2" s120A2 "Der Täter ist gehalten, das Entweichen zu verhindern" (h.duty120 s120A2),
   b "stgb-120-r2" s120R2 (t "Gefangenenbefreiung durch einen zur Verhinderung Verpflichteten" fiveYearsOrFine) (h.qual120 s120R2),
   b "stgb-120-3" s120A3 "Der Versuch ist strafbar" (h.attempt s120A3),
   b "stgb-120-4" s120A4 "Wer auf behördliche Anordnung in einer Anstalt verwahrt wird, steht einem Gefangenen gleich" (h.equated120 s120A4),
   b "stgb-121-1" s121A1 "Zusammenrottung von Gefangenen mit vereinten Kräften" (h.band121 s121A1),
   b "stgb-121-n1" s121N1 "Nötigen oder tätliches Angreifen eines Anstaltsbeamten oder anderen Amtsträgers" (h.n1_121 s121N1),
   b "stgb-121-n2" s121N2 "Gewaltsames Ausbrechen" (h.n2_121 s121N2),
   b "stgb-121-n3" s121N3 "Gewaltsames Verhelfen zum Ausbruch" (h.n3_121 s121N3),
   b "stgb-121-r1" s121R1 (t "Gefangenenmeuterei" threeMonthsToFive) (h.abs1_121 s121R1),
   b "stgb-121-2" s121A2 "Der Versuch ist strafbar" (h.attempt s121A2),
   b "stgb-121-3s" s121A3s (t "Besonders schwerer Fall der Meuterei" sixMonthsToTen) (h.severe121 s121A3s),
   b "stgb-121-3r" s121A3r "Regelbeispiel für einen besonders schweren Fall der Meuterei" (h.regular121 s121A3r),
   b "stgb-121-3n1" s121R1n "Mitführen einer Schusswaffe" (h.r1_121 s121R1n),
   b "stgb-121-3n2" s121R2n "Mitführen einer anderen Waffe oder eines gefährlichen Werkzeugs, um es zu verwenden" (h.r2_121 s121R2n),
   b "stgb-121-3n3" s121R3n "Gefahr des Todes oder einer schweren Gesundheitsschädigung durch Gewalttätigkeit" (h.r3_121 s121R3n),
   b "stgb-121-4" s121A4 "Auch wer in der Sicherungsverwahrung untergebracht ist, ist Gefangener im Sinne des § 121" (f "In der Sicherungsverwahrung untergebracht" h.preventiveDetention s121A4),
   b "stgb-152c-1" s152cA1 "Vorbereitung eines Diebstahls oder einer Unterschlagung von Zahlungsinstrumenten" (h.target152c s152cA1),
   b "stgb-152c-n1" s152cN1 "Computerprogramme oder Vorrichtungen zur Tat" (h.n1_152c s152cN1),
   b "stgb-152c-n2" s152cN2 "Passwörter oder Sicherungscodes zur Tat" (h.n2_152c s152cN2),
   b "stgb-152c-r1" s152cR1 (t "Vorbereitung des Diebstahls von Zahlungsinstrumenten" twoYearsOrFine) (h.pun152c s152cR1),
   b "stgb-152c-2a" s152cA2a "Nicht strafbar bei freiwilliger Aufgabe und Beseitigung der Mittel (§ 149 Abs. 2 und 3)" (h.exempt152c s152cA2a),
   b "stgb-152c-2b" s152cA2b "Nur besonders gegen Nachahmung gesicherte Zahlungsinstrumente (§ 152a Abs. 4)" (h.secured152c s152cA2b),
   b "stgb-282-1" s282A1 "Gegenstand einer Tat nach § 267, § 268, § 271 Abs. 2 und 3, § 273, § 276 oder § 279" (h.listed282 s282A1),
   b "stgb-282-1k" s282A1k "Die Einziehung ist zulässig (Ermessen des Gerichts)" (h.listed282 s282A1k),
   b "stgb-282-2" s282A2 "Tat nach § 275, auch in Verbindung mit § 276a" (f "Straftat nach § 275, auch in Verbindung mit § 276a" h.o275 s282A2),
   b "stgb-282-2m" s282A2m "Die Fälschungsmittel werden eingezogen (zwingend)" (h.means282 s282A2m)]

def Act.resP (h : Act) : Guard := h.res115 (h.police115 s115A1) s115A1
def Act.attP (h : Act) : Guard := h.att115 (h.police115 s115A1) s115A1
def Act.resA (h : Act) : Guard := h.res115 (h.assist115 s115A2) s115A2
def Act.attA (h : Act) : Guard := h.att115 (h.assist115 s115A2) s115A2

namespace Examples

def base : Act := { actor := "Jonas Keller" }
def theftRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- Öffentliche Aufforderung zu einem Diebstahl, die Erfolg hat. -/
def call : Act := { base with targetRange := theftRange, intent := .yes, publicly := .yes, inAssembly := .no, spreadsContent := .no, callsToAct := .yes, unlawfulDeed := .yes, success := .yes }
/-- Widerstand gegen eine Person mit polizeilichen Befugnissen, die kein Amtsträger ist. -/
def guardResist : Act := { base with intent := .yes, notOfficial := .yes, policeRights := .yes, investigator := .no, assistant := .no, resists := .yes, attacks := .no, enforcement := .yes, inDuty := .yes, lawfulAct := .yes, rescueWorker := .no, emergency := .no, hindersRescue := .no, attacksRescue := .no }
def rescue : Act := { base with intent := .yes, rescueWorker := .yes, emergency := .yes, hindersRescue := .yes, attacksRescue := .no }
def escape : Act := { base with intent := .yes, prisoner := .yes, byOrder := .no, inInstitution := .no, frees := .yes, induces := .no, aids := .no, dutyToPrevent := .no, aims := .yes, begun := .yes, completed := .yes }
def mutiny : Act := { base with intent := .yes, prisoner := .yes, preventiveDetention := .no, gathered := .yes, unitedForces := .yes, victimOfficial := .yes, coerces := .yes, attacksVictim := .no, breaksOut := .no, helpsBreakOut := .no, severeCase := .no, firearm := .no, weapon := .no, weaponToUse := .no, violence := .no, deathDanger := .no, ruleRebutted := .no, aims := .yes, begun := .yes, completed := .yes }
def prepare : Act := { base with intent := .yes, theftOrEmbezzlement := .yes, aimedAtInstruments := .yes, prepares := .yes, secured := .yes, programs := .yes, codes := .no, handles := .yes, voluntary := .no, givesUp := .no, dangerAverted := .no, avertedByOthers := .no, seriousEffort := .no, meansHandled := .no }
def confiscation : Act := { base with relates := .yes, o267 := .yes, o268 := .no, o271 := .no, o273 := .no, o276 := .no, o279 := .no, o275 := .no, forgeryMeans := .no }

theorem calls_need_a_public_form_an_unlawful_deed_and_success_decides_between_the_ranges :
    (call.succeeded111 s111A1r).established ∧
    (call.failed111 s111A2).established == false ∧
    (({ call with success := .no } : Act).failed111 s111A2).established ∧
    (({ call with success := .no } : Act).succeeded111 s111A1r).established == false ∧
    (({ call with success := .unknown } : Act).failed111 s111A2).established == false ∧
    (({ call with publicly := .no } : Act).call111 s111A1a).established == false ∧
    (({ call with publicly := .no, inAssembly := .yes } : Act).call111 s111A1a).established ∧
    (({ call with publicly := .no, spreadsContent := .yes } : Act).call111 s111A1a).established ∧
    (({ call with unlawfulDeed := .no } : Act).call111 s111A1a).established == false ∧
    (({ call with callsToAct := .no } : Act).call111 s111A1a).established == false ∧
    (({ call with intent := .no } : Act).call111 s111A1a).established == false ∧
    failedCall theftRange == { maxMonths := 45, fineMaxRates := some 360 } ∧
    failedCall {} == { maxMonths := 60, fineMaxRates := some 360 } ∧
    (failedCall theftRange).valid ∧ fiveYearsOrFine.valid := by
  decide +kernel

theorem protection_extends_113_and_114_to_the_listed_persons_and_rescue_workers :
    (guardResist.resP).established ∧
    (guardResist.attP).established == false ∧
    (({ guardResist with resists := .no, attacks := .yes } : Act).attP).established ∧
    (({ guardResist with notOfficial := .no } : Act).resP).established == false ∧
    (({ guardResist with policeRights := .no } : Act).resP).established == false ∧
    (({ guardResist with policeRights := .no, investigator := .yes } : Act).resP).established ∧
    (({ guardResist with lawfulAct := .no } : Act).resP).established == false ∧
    (({ guardResist with lawfulAct := .unknown } : Act).resP).established == false ∧
    (({ guardResist with enforcement := .no } : Act).resP).established == false ∧
    (({ guardResist with policeRights := .no, assistant := .yes } : Act).resA).established ∧
    (({ guardResist with assistant := .no } : Act).resA).established == false ∧
    (({ guardResist with resists := .no, attacks := .yes, enforcement := .no, lawfulAct := .no, assistant := .yes } : Act).attA).established ∧
    (rescue.rescueRes115 s115A3a).established ∧
    (({ rescue with emergency := .no } : Act).rescueRes115 s115A3a).established == false ∧
    (({ rescue with rescueWorker := .no } : Act).rescueRes115 s115A3a).established == false ∧
    (({ rescue with hindersRescue := .no } : Act).rescueRes115 s115A3a).established == false ∧
    (({ rescue with hindersRescue := .no, attacksRescue := .yes } : Act).rescueAtt115 s115A3b).established ∧
    (rescue.rescueAtt115 s115A3b).established == false ∧
    threeYearsOrFine.valid ∧ threeMonthsToFive.valid := by
  decide +kernel

theorem freeing_a_prisoner_needs_a_prisoner_or_equated_detainee_and_a_duty_raises_the_range :
    (escape.basic120 s120R1).established ∧
    (escape.qual120 s120R2).established == false ∧
    (({ escape with dutyToPrevent := .yes } : Act).qual120 s120R2).established ∧
    (({ escape with dutyToPrevent := .yes } : Act).basic120 s120R1).established == false ∧
    (({ escape with dutyToPrevent := .unknown } : Act).basic120 s120R1).established == false ∧
    (({ escape with prisoner := .no } : Act).abs1_120 s120A1).established == false ∧
    (({ escape with prisoner := .no, byOrder := .yes, inInstitution := .yes } : Act).abs1_120 s120A1).established ∧
    (({ escape with prisoner := .no, byOrder := .yes, inInstitution := .no } : Act).abs1_120 s120A1).established == false ∧
    (({ escape with frees := .no, induces := .yes } : Act).abs1_120 s120A1).established ∧
    (({ escape with frees := .no, aids := .yes } : Act).abs1_120 s120A1).established ∧
    (({ escape with frees := .no } : Act).abs1_120 s120A1).established == false ∧
    (({ escape with intent := .no } : Act).abs1_120 s120A1).established == false ∧
    (({ escape with completed := .no } : Act).attempt s120A3).established ∧
    (escape.attempt s120A3).established == false ∧
    (({ escape with prisoner := .no, byOrder := .yes, inInstitution := .yes } : Act).equated120 s120A4).established ∧
    threeYearsOrFine.valid ∧ fiveYearsOrFine.valid := by
  decide +kernel

theorem mutiny_needs_a_prisoner_banding_together_and_one_of_the_acts_and_the_rule_example_can_be_rebutted :
    (mutiny.abs1_121 s121R1).established ∧
    (({ mutiny with prisoner := .no } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with prisoner := .no, preventiveDetention := .yes } : Act).abs1_121 s121R1).established ∧
    (({ mutiny with gathered := .no } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with unitedForces := .no } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with victimOfficial := .no } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with coerces := .no, attacksVictim := .yes } : Act).n1_121 s121N1).established ∧
    (({ mutiny with coerces := .no } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with victimOfficial := .no, coerces := .no, breaksOut := .yes } : Act).abs1_121 s121R1).established ∧
    (({ mutiny with victimOfficial := .no, coerces := .no, helpsBreakOut := .yes } : Act).n3_121 s121N3).established ∧
    (({ mutiny with intent := .unknown } : Act).abs1_121 s121R1).established == false ∧
    (({ mutiny with completed := .no } : Act).attempt s121A2).established ∧
    (mutiny.attempt s121A2).established == false ∧
    (({ mutiny with severeCase := .yes } : Act).severe121 s121A3s).established ∧
    (mutiny.severe121 s121A3s).established == false ∧
    (({ mutiny with firearm := .yes } : Act).regular121 s121A3r).established ∧
    (mutiny.regular121 s121A3r).established == false ∧
    (({ mutiny with firearm := .yes, ruleRebutted := .yes } : Act).regular121 s121A3r).established == false ∧
    (({ mutiny with weapon := .yes, weaponToUse := .no } : Act).r2_121 s121R2n).established == false ∧
    (({ mutiny with weapon := .yes, weaponToUse := .yes } : Act).regular121 s121A3r).established ∧
    (({ mutiny with violence := .yes, deathDanger := .yes } : Act).r3_121 s121R3n).established ∧
    (({ mutiny with violence := .yes, deathDanger := .no } : Act).r3_121 s121R3n).established == false ∧
    threeMonthsToFive.valid ∧ sixMonthsToTen.valid := by
  decide +kernel

theorem preparing_a_card_theft_needs_the_target_offence_the_means_and_secured_instruments_and_withdrawal_exempts_and_confiscation_depends_on_the_offence :
    (prepare.pun152c s152cR1).established ∧
    (({ prepare with theftOrEmbezzlement := .no } : Act).abs1_152c s152cA1).established == false ∧
    (({ prepare with aimedAtInstruments := .no } : Act).abs1_152c s152cA1).established == false ∧
    (({ prepare with programs := .no } : Act).abs1_152c s152cA1).established == false ∧
    (({ prepare with programs := .no, codes := .yes } : Act).abs1_152c s152cA1).established ∧
    (({ prepare with handles := .no } : Act).abs1_152c s152cA1).established == false ∧
    (({ prepare with secured := .no } : Act).abs1_152c s152cA1).established == false ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansHandled := .yes } : Act).exempt152c s152cA2a).established ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansHandled := .yes } : Act).pun152c s152cR1).established == false ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansHandled := .no } : Act).pun152c s152cR1).established ∧
    (({ prepare with voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, givesUp := .no, meansHandled := .yes } : Act).exempt152c s152cA2a).established ∧
    (({ prepare with voluntary := .no, givesUp := .yes, dangerAverted := .yes, meansHandled := .yes } : Act).exempt152c s152cA2a).established == false ∧
    (({ prepare with voluntary := .yes, givesUp := .yes, dangerAverted := .no, meansHandled := .yes } : Act).exempt152c s152cA2a).established == false ∧
    (confiscation.listed282 s282A1).established ∧
    (({ confiscation with relates := .no } : Act).listed282 s282A1).established == false ∧
    (({ confiscation with o267 := .no } : Act).listed282 s282A1).established == false ∧
    (({ confiscation with o267 := .no, o279 := .yes } : Act).listed282 s282A1).established ∧
    (({ confiscation with o267 := .unknown } : Act).listed282 s282A1).established == false ∧
    (({ confiscation with o275 := .yes, forgeryMeans := .yes } : Act).means282 s282A2m).established ∧
    (({ confiscation with o275 := .yes, forgeryMeans := .no } : Act).means282 s282A2m).established == false ∧
    (({ confiscation with o275 := .no, forgeryMeans := .yes } : Act).means282 s282A2m).established == false ∧
    twoYearsOrFine.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Öffentlichkeit, Tatfolgen, Eigenschaft der Personen und Gegenstände, Rechtmäßigkeit der Diensthandlung, Regelwirkung und Rücktrittsvoraussetzungen sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "111-success" "Der Täter fordert öffentlich zu einem Diebstahl auf; die Tat wird zumindest versucht." call,
  demo "111-assembly" "Der Täter fordert in einer Versammlung zu einer Straftat auf." { call with publicly := .no, inAssembly := .yes },
  demo "111-no-success" "Die Aufforderung bleibt ohne Erfolg." { call with success := .no },
  demo "111-private" "Die Aufforderung ergeht weder öffentlich noch in einer Versammlung noch durch Verbreiten eines Inhalts." { call with publicly := .no },
  demo "111-lawful" "Zu einer rechtmäßigen Handlung wird aufgefordert." { call with unlawfulDeed := .no },
  demo "115-police" "Ein Täter leistet Widerstand gegen eine Person mit polizeilichen Befugnissen, die kein Amtsträger ist." guardResist,
  demo "115-investigator" "Eine Ermittlungsperson der Staatsanwaltschaft wird bei der Vollstreckung gewaltsam behindert." { guardResist with policeRights := .no, investigator := .yes },
  demo "115-assault" "Ein Täter greift eine solche Person bei einer Diensthandlung tätlich an." { guardResist with resists := .no, attacks := .yes },
  demo "115-assistant" "Ein zur Unterstützung hinzugezogener Helfer wird tätlich angegriffen." { guardResist with policeRights := .no, assistant := .yes, resists := .no, attacks := .yes },
  demo "115-official" "Die Person ist Amtsträger; die Gleichstellung ist nicht nötig." { guardResist with notOfficial := .no },
  demo "115-unlawful" "Die Diensthandlung ist rechtswidrig." { guardResist with lawfulAct := .no },
  demo "115-rescue-hindrance" "Der Täter behindert bei einem Unglücksfall Rettungsdienst-Helfer durch Gewalt." rescue,
  demo "115-rescue-assault" "Der Täter greift bei einem Unglücksfall Feuerwehrleute tätlich an." { rescue with hindersRescue := .no, attacksRescue := .yes },
  demo "115-no-emergency" "Es liegt keine Not- oder Gefahrenlage vor." { rescue with emergency := .no },
  demo "120-freeing" "Der Täter befreit einen Gefangenen." escape,
  demo "120-inducing" "Der Täter verleitet einen Gefangenen zum Entweichen." { escape with frees := .no, induces := .yes },
  demo "120-aiding" "Der Täter fördert das Entweichen eines Gefangenen." { escape with frees := .no, aids := .yes },
  demo "120-bound-official" "Ein Vollzugsbeamter, der das Entweichen verhindern muss, befreit einen Gefangenen." { escape with dutyToPrevent := .yes },
  demo "120-attempt" "Der Täter setzt zur Befreiung an; sie gelingt nicht." { escape with completed := .no },
  demo "120-detainee" "Ein auf behördliche Anordnung in einer Anstalt Verwahrter wird befreit." { escape with prisoner := .no, byOrder := .yes, inInstitution := .yes },
  demo "120-no-prisoner" "Die befreite Person ist kein Gefangener." { escape with prisoner := .no },
  demo "121-coercion" "Gefangene rotten sich zusammen und nötigen mit vereinten Kräften einen Anstaltsbeamten." mutiny,
  demo "121-attack" "Gefangene greifen mit vereinten Kräften einen Anstaltsbeamten tätlich an." { mutiny with coerces := .no, attacksVictim := .yes },
  demo "121-breakout" "Gefangene brechen mit vereinten Kräften gewaltsam aus." { mutiny with victimOfficial := .no, coerces := .no, breaksOut := .yes },
  demo "121-helping" "Gefangene verhelfen mit vereinten Kräften einem Mitgefangenen gewaltsam zum Ausbruch." { mutiny with victimOfficial := .no, coerces := .no, helpsBreakOut := .yes },
  demo "121-preventive-detention" "Ein in der Sicherungsverwahrung Untergebrachter beteiligt sich an der Meuterei." { mutiny with prisoner := .no, preventiveDetention := .yes },
  demo "121-no-banding" "Die Gefangenen handeln nicht zusammengerottet." { mutiny with gathered := .no },
  demo "121-attempt" "Die Meuterei wird begonnen, aber nicht vollendet." { mutiny with completed := .no },
  demo "121-severe" "Besonders schwerer Fall nach der Gesamtwürdigung." { mutiny with severeCase := .yes },
  demo "121-firearm" "Ein Beteiligter führt eine Schusswaffe bei sich." { mutiny with firearm := .yes },
  demo "121-weapon" "Ein Beteiligter führt ein gefährliches Werkzeug bei sich, um es zu verwenden." { mutiny with weapon := .yes, weaponToUse := .yes },
  demo "121-weapon-no-use" "Das Werkzeug ist nicht zum Einsatz bestimmt." { mutiny with weapon := .yes, weaponToUse := .no },
  demo "121-danger" "Durch eine Gewalttätigkeit wird ein anderer in Lebensgefahr gebracht." { mutiny with violence := .yes, deathDanger := .yes },
  demo "121-rebutted" "Regelbeispiel erfüllt, Regelwirkung entfällt nach der Gesamtwürdigung." { mutiny with firearm := .yes, ruleRebutted := .yes },
  demo "152c-programs" "Der Täter beschafft sich Programme, um Zahlungskarten zu stehlen." prepare,
  demo "152c-codes" "Der Täter verschafft sich Sicherungscodes, um Zahlungskarten zu stehlen." { prepare with programs := .no, codes := .yes },
  demo "152c-withdrawal" "Der Täter gibt freiwillig auf, wendet die Gefahr ab und liefert die Mittel ab." { prepare with voluntary := .yes, givesUp := .yes, dangerAverted := .yes, meansHandled := .yes },
  demo "152c-effort" "Die Gefahr wird ohne sein Zutun abgewendet; er bemüht sich ernsthaft und liefert die Mittel ab." { prepare with voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, givesUp := .no, meansHandled := .yes },
  demo "152c-no-theft" "Die vorbereitete Tat ist kein Diebstahl oder Unterschlagung." { prepare with theftOrEmbezzlement := .no },
  demo "152c-unsecured" "Die Zahlungsinstrumente sind nicht besonders gegen Nachahmung gesichert." { prepare with secured := .no },
  demo "282-267" "Eine gefälschte Urkunde ist Gegenstand einer Tat nach § 267." confiscation,
  demo "282-279" "Ein Gesundheitszeugnis ist Gegenstand einer Tat nach § 279." { confiscation with o267 := .no, o279 := .yes },
  demo "282-not-listed" "Die Straftat ist keine der aufgezählten." { confiscation with o267 := .no },
  demo "282-means" "Fälschungsmittel zu einer Tat nach § 275 werden eingezogen." { confiscation with relates := .no, o267 := .no, o275 := .yes, forgeryMeans := .yes },
  demo "282-no-means" "Die Gegenstände sind keine Fälschungsmittel nach § 275." { confiscation with relates := .no, o267 := .no, o275 := .yes, forgeryMeans := .no }
]

end Examples

def package : Package := ⟨"state-authority",
  "Öffentliche Aufforderung zu Straftaten, Gleichstellung beim Widerstand, Gefangenenbefreiung, Gefangenenmeuterei, Vorbereitung des Diebstahls von Zahlungsinstrumenten und Einziehung bei Urkundendelikten nach §§ 111, 115, 120, 121, 152c und 282 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.StateAuthority
