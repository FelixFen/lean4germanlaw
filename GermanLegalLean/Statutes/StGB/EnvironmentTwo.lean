import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.EnvironmentTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range discretionary)

abbrev s325a_1c := "stgb.325a.1.1.noise-from-a-plant-in-breach-of-administrative-duties"
abbrev s325a_1p := "stgb.325a.1.1.punishment-for-causing-harmful-noise"
abbrev s325a_2c := "stgb.325a.2.1.endangerment-by-noise-vibrations-or-radiation"
abbrev s325a_2p := "stgb.325a.2.1.punishment-for-endangering-by-noise-vibrations-or-radiation"
abbrev s325a_3n1 := "stgb.325a.3.1.1.negligent-noise-in-paragraph-1-cases"
abbrev s325a_3n2 := "stgb.325a.3.1.2.negligent-endangerment-in-paragraph-2-cases"
abbrev s325a_4 := "stgb.325a.4.1.no-offence-for-motor-rail-air-and-water-vehicles"
abbrev s330b_1 := "stgb.330b.1.1.court-may-mitigate-or-forgo-punishment-after-voluntary-averting"
abbrev s330b_1s2 := "stgb.330b.1.2.no-punishment-for-negligent-offences-after-voluntary-averting"
abbrev s330b_2 := "stgb.330b.2.1.serious-voluntary-effort-suffices-if-others-avert-the-danger"
abbrev s330c_a := "stgb.330c.1.offence-permitting-confiscation"
abbrev s330c_n1 := "stgb.330c.1.1.objects-produced-used-or-meant-for-the-offence"
abbrev s330c_n2 := "stgb.330c.1.2.objects-to-which-the-offence-relates"
abbrev s330c_s2 := "stgb.330c.2.section-74a-applies"
abbrev s330d_1n1 := "stgb.330d.1.1.1.water-body"
abbrev s330d_1n2 := "stgb.330d.1.1.2.nuclear-installation"
abbrev s330d_1n3 := "stgb.330d.1.1.3.dangerous-good"
abbrev s330d_1n4 := "stgb.330d.1.1.4.administrative-duty"
abbrev s330d_1n4a := "stgb.330d.1.1.4.a.duty-from-a-legal-provision"
abbrev s330d_1n4b := "stgb.330d.1.1.4.b.duty-from-a-court-decision"
abbrev s330d_1n4c := "stgb.330d.1.1.4.c.duty-from-an-enforceable-administrative-act"
abbrev s330d_1n4d := "stgb.330d.1.1.4.d.duty-from-an-enforceable-condition"
abbrev s330d_1n4e := "stgb.330d.1.1.4.e.duty-from-a-public-law-contract"
abbrev s330d_1n5 := "stgb.330d.1.1.5.action-without-permit"
abbrev s330d_2a := "stgb.330d.2.1.offence-committed-in-another-member-state"
abbrev s330d_2n1 := "stgb.330d.2.1.1.foreign-administrative-duty"
abbrev s330d_2n2 := "stgb.330d.2.1.2.foreign-procedure"
abbrev s330d_2n3 := "stgb.330d.2.1.3.foreign-prohibition-order"
abbrev s330d_2n4 := "stgb.330d.2.1.4.foreign-ban"
abbrev s330d_2n5 := "stgb.330d.2.1.5.foreign-approved-installation"
abbrev s330d_2n6 := "stgb.330d.2.1.6.foreign-permit"
abbrev s330d_2n7 := "stgb.330d.2.1.7.foreign-planning-approval"
abbrev s330d_2b := "stgb.330d.2.1.counterparts-based-on-foreign-law-or-sovereign-act"
abbrev s330d_2c := "stgb.330d.2.2.only-where-an-environmental-eu-act-is-implemented"

/-- Strafrahmen in Monaten Freiheitsstrafe, gegebenenfalls mit Geldstrafe. -/
def twoYearsOrFine : Range := { maxMonths := 24, fineMaxRates := some 360 }
def threeYearsOrFine : Range := { maxMonths := 36, fineMaxRates := some 360 }
def fiveYearsOrFine : Range := { maxMonths := 60, fineMaxRates := some 360 }

structure Act where
  actor : String
  /-- Vorsatz und Fahrlässigkeit hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  negligent : Evidence := .unknown
  -- § 325a
  operates : Evidence := .unknown
  noiseCaused : Evidence := .unknown
  noiseSuited : Evidence := .unknown
  protectsNoise : Evidence := .unknown
  endHealth : Evidence := .unknown
  endAnimals : Evidence := .unknown
  endThings : Evidence := .unknown
  vehicle : Evidence := .unknown
  -- § 330b
  o325a2 : Evidence := .unknown
  o326 : Evidence := .unknown
  o328 : Evidence := .unknown
  o330a : Evidence := .unknown
  n325a3 : Evidence := .unknown
  n326 : Evidence := .unknown
  n328 : Evidence := .unknown
  n330a : Evidence := .unknown
  voluntary : Evidence := .unknown
  averts : Evidence := .unknown
  removes : Evidence := .unknown
  beforeDamage : Evidence := .unknown
  byOthers : Evidence := .unknown
  effortVol : Evidence := .unknown
  effortSerious : Evidence := .unknown
  -- § 330c
  t326 : Evidence := .unknown
  t327 : Evidence := .unknown
  t328 : Evidence := .unknown
  t329 : Evidence := .unknown
  produced : Evidence := .unknown
  used : Evidence := .unknown
  intended : Evidence := .unknown
  relates : Evidence := .unknown
  thirdParty : Evidence := .unknown
  -- § 330d Abs. 1
  surfaceWater : Evidence := .unknown
  groundwater : Evidence := .unknown
  sea : Evidence := .unknown
  nuclearPlant : Evidence := .unknown
  nucProduction : Evidence := .unknown
  nucProcessing : Evidence := .unknown
  nucFission : Evidence := .unknown
  nucReprocessing : Evidence := .unknown
  goodsAct : Evidence := .unknown
  goodsInternational : Evidence := .unknown
  dutyRule : Evidence := .unknown
  dutyCourt : Evidence := .unknown
  dutyAct : Evidence := .unknown
  dutyCondition : Evidence := .unknown
  dutyContract : Evidence := .unknown
  contractCould : Evidence := .unknown
  protectsEnv : Evidence := .unknown
  licence : Evidence := .unknown
  threat : Evidence := .unknown
  bribery : Evidence := .unknown
  collusion : Evidence := .unknown
  falseInfo : Evidence := .unknown
  -- § 330d Abs. 2
  scopeNorm : Evidence := .unknown
  euAbroad : Evidence := .unknown
  fDuty : Evidence := .unknown
  fProcedure : Evidence := .unknown
  fProhibition : Evidence := .unknown
  fBan : Evidence := .unknown
  fPlant : Evidence := .unknown
  fPermit : Evidence := .unknown
  fPlanApproval : Evidence := .unknown
  fLaw : Evidence := .unknown
  fAct : Evidence := .unknown
  implEU : Evidence := .unknown
  implEAEC : Evidence := .unknown
  euProtects : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.fahrl (h : Act) (s : String) : Guard := f "Fahrlässigkeit" h.negligent s

-- § 330d Abs. 1
def Act.nr1_330d (h : Act) (s : String) : Guard := .any [
  f "Oberirdisches Gewässer" h.surfaceWater s, f "Grundwasser" h.groundwater s, f "Meer" h.sea s]
def Act.nr2_330d (h : Act) (s : String) : Guard := .all [
  f "Anlage" h.nuclearPlant s, .any [
    f "Zur Erzeugung von Kernbrennstoffen" h.nucProduction s,
    f "Zur Bearbeitung oder Verarbeitung von Kernbrennstoffen" h.nucProcessing s,
    f "Zur Spaltung von Kernbrennstoffen" h.nucFission s,
    f "Zur Aufarbeitung bestrahlter Kernbrennstoffe" h.nucReprocessing s]]
def Act.nr3_330d (h : Act) (s : String) : Guard := .any [
  f "Gut im Sinne des Gesetzes über die Beförderung gefährlicher Güter" h.goodsAct s,
  f "Gut im Sinne der Rechtsvorschriften über die internationale Beförderung gefährlicher Güter" h.goodsInternational s]
def Act.a_330d (h : Act) (s : String) : Guard := f "Pflicht aus einer Rechtsvorschrift" h.dutyRule s
def Act.b_330d (h : Act) (s : String) : Guard := f "Pflicht aus einer gerichtlichen Entscheidung" h.dutyCourt s
def Act.c_330d (h : Act) (s : String) : Guard := f "Pflicht aus einem vollziehbaren Verwaltungsakt" h.dutyAct s
def Act.d_330d (h : Act) (s : String) : Guard := f "Pflicht aus einer vollziehbaren Auflage" h.dutyCondition s
def Act.e_330d (h : Act) (s : String) : Guard := .all [
  f "Pflicht aus einem öffentlich-rechtlichen Vertrag" h.dutyContract s,
  f "Die Pflicht hätte auch durch Verwaltungsakt auferlegt werden können" h.contractCould s]
def Act.nr4_330d (h : Act) (s : String) : Guard := .all [
  .any [h.a_330d s, h.b_330d s, h.c_330d s, h.d_330d s, h.e_330d s],
  f "Dient dem Schutz vor Gefahren oder schädlichen Einwirkungen auf die Umwelt" h.protectsEnv s]
def Act.nr5_330d (h : Act) (s : String) : Guard := .all [
  f "Handeln auf Grund einer Genehmigung, Planfeststellung oder sonstigen Zulassung" h.licence s,
  .any [f "Durch Drohung erwirkt" h.threat s, f "Durch Bestechung erwirkt" h.bribery s,
    f "Durch Kollusion erwirkt" h.collusion s,
    f "Durch unrichtige oder unvollständige Angaben erschlichen" h.falseInfo s]]
-- § 330d Abs. 2
def Act.cond2_330d (h : Act) (s : String) : Guard := .all [
  f "Anwendung der §§ 311, 324a, 325, 326, 327 oder 328" h.scopeNorm s,
  f "Die Tat ist in einem anderen Mitgliedstaat der Europäischen Union begangen worden" h.euAbroad s]
def Act.basis2_330d (h : Act) (s : String) : Guard := .any [
  f "Auf Grund einer Rechtsvorschrift des anderen Mitgliedstaats" h.fLaw s,
  f "Auf Grund eines Hoheitsakts des anderen Mitgliedstaats" h.fAct s]
def Act.limit2_330d (h : Act) (s : String) : Guard := .all [.any [
  f "Setzt einen Rechtsakt der Europäischen Union um oder wendet ihn an" h.implEU s,
  f "Setzt einen Rechtsakt der Europäischen Atomgemeinschaft um oder wendet ihn an" h.implEAEC s],
  f "Der Rechtsakt dient dem Schutz vor Gefahren oder schädlichen Einwirkungen auf die Umwelt" h.euProtects s]
def Act.equal2_330d (h : Act) (counterpart : Guard) (s : String) : Guard :=
  .all [h.cond2_330d s, counterpart, h.basis2_330d s, h.limit2_330d s]
def Act.n1_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechende verwaltungsrechtliche Pflicht" h.fDuty s) s
def Act.n2_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechendes vorgeschriebenes oder zugelassenes Verfahren" h.fProcedure s) s
def Act.n3_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechende Untersagung" h.fProhibition s) s
def Act.n4_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechendes Verbot" h.fBan s) s
def Act.n5_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechende zugelassene Anlage" h.fPlant s) s
def Act.n6_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechende Genehmigung" h.fPermit s) s
def Act.n7_330d2 (h : Act) (s : String) : Guard := h.equal2_330d (f "Entsprechende Planfeststellung" h.fPlanApproval s) s

-- § 325a
def Act.noVehicle (h : Act) (s : String) : Guard :=
  .neg (f "Kraftfahrzeug, Schienen-, Luft- oder Wasserfahrzeug (Absatz 4)" h.vehicle s)
def Act.base1_325a (h : Act) (s : String) : Guard := .all [
  f "Beim Betrieb einer Anlage" h.operates s, h.nr4_330d s,
  f "Verursacht Lärm" h.noiseCaused s,
  f "Der Lärm ist geeignet, außerhalb des Anlagenbereichs die Gesundheit eines anderen zu schädigen" h.noiseSuited s]
def Act.endanger_325a (h : Act) (s : String) : Guard := .any [
  f "Gefährdung der Gesundheit eines anderen" h.endHealth s,
  f "Gefährdung ihm nicht gehörender Tiere" h.endAnimals s,
  f "Gefährdung fremder Sachen von bedeutendem Wert" h.endThings s]
def Act.base2_325a (h : Act) (s : String) : Guard := .all [
  f "Beim Betrieb einer Anlage" h.operates s, h.nr4_330d s,
  f "Die Pflichten dienen dem Schutz vor Lärm, Erschütterungen oder nichtionisierenden Strahlen" h.protectsNoise s,
  h.endanger_325a s]
def Act.abs1_325a (h : Act) (s : String) : Guard := .all [h.vors s, h.noVehicle s, h.base1_325a s]
def Act.abs2_325a (h : Act) (s : String) : Guard := .all [h.vors s, h.noVehicle s, h.base2_325a s]
def Act.abs3n1_325a (h : Act) (s : String) : Guard := .all [.neg (h.vors s), h.fahrl s, h.noVehicle s, h.base1_325a s]
def Act.abs3n2_325a (h : Act) (s : String) : Guard := .all [.neg (h.vors s), h.fahrl s, h.noVehicle s, h.base2_325a s]
def Act.abs4_325a (h : Act) (s : String) : Guard :=
  f "Kraftfahrzeug, Schienen-, Luft- oder Wasserfahrzeug" h.vehicle s

-- § 330b
def Act.listed1_330b (h : Act) (s : String) : Guard := .any [
  f "Fall des § 325a Abs. 2" h.o325a2 s, f "Fall des § 326 Abs. 1 bis 3" h.o326 s,
  f "Fall des § 328 Abs. 1 bis 3" h.o328 s, f "Fall des § 330a Abs. 1, 3 oder 4" h.o330a s]
def Act.listed2_330b (h : Act) (s : String) : Guard := .any [
  f "Fall des § 325a Abs. 3 Nr. 2" h.n325a3 s, f "Fall des § 326 Abs. 5" h.n326 s,
  f "Fall des § 328 Abs. 5" h.n328 s, f "Fall des § 330a Abs. 5" h.n330a s]
def Act.repent330b (h : Act) (s : String) : Guard := .all [
  f "Freiwillig" h.voluntary s,
  .any [f "Wendet die Gefahr ab" h.averts s, f "Beseitigt den verursachten Zustand" h.removes s],
  f "Bevor ein erheblicher Schaden entsteht" h.beforeDamage s]
def Act.abs1s1_330b (h : Act) (s : String) : Guard := .all [h.listed1_330b s, h.repent330b s]
def Act.abs1s2_330b (h : Act) (s : String) : Guard := .all [h.listed2_330b s, h.repent330b s]
def Act.abs2_330b (h : Act) (s : String) : Guard := .all [
  f "Die Gefahr wird ohne Zutun des Täters abgewendet oder der Zustand beseitigt" h.byOthers s,
  f "Freiwilliges Bemühen des Täters" h.effortVol s,
  f "Ernsthaftes Bemühen des Täters" h.effortSerious s,
  f "Bevor ein erheblicher Schaden entsteht" h.beforeDamage s]

-- § 330c
def Act.offence330c (h : Act) (s : String) : Guard := .any [
  f "Straftat nach § 326" h.t326 s, f "Straftat nach § 327 Abs. 1 oder 2" h.t327 s,
  f "Straftat nach § 328" h.t328 s, f "Straftat nach § 329 Abs. 1 bis 4" h.t329 s]
def Act.nr1_330c (h : Act) (s : String) : Guard := .all [h.offence330c s, .any [
  f "Durch die Tat hervorgebracht" h.produced s,
  f "Zur Begehung oder Vorbereitung gebraucht" h.used s,
  f "Zur Begehung oder Vorbereitung bestimmt gewesen" h.intended s]]
def Act.nr2_330c (h : Act) (s : String) : Guard := .all [h.offence330c s,
  f "Der Gegenstand ist Gegenstand der Tat" h.relates s]
def Act.third330c (h : Act) (s : String) : Guard := .all [.any [h.nr1_330c s, h.nr2_330c s],
  f "Der Gegenstand gehört einem Dritten (§ 74a)" h.thirdParty s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-325a-1c" s325a_1c ("Lärm einer Anlage, der außerhalb des Anlagenbereichs die Gesundheit schädigen kann") (h.base1_325a s325a_1c),
   b "stgb-325a-1p" s325a_1p (t "Verursachen schädlichen Lärms" threeYearsOrFine) (h.abs1_325a s325a_1p),
   b "stgb-325a-2c" s325a_2c ("Gefährdung eines anderen, fremder Tiere oder fremder Sachen von bedeutendem Wert durch Lärm, Erschütterungen oder nichtionisierende Strahlen") (h.base2_325a s325a_2c),
   b "stgb-325a-2p" s325a_2p (t "Gefährdung durch Lärm, Erschütterungen oder Strahlen" fiveYearsOrFine) (h.abs2_325a s325a_2p),
   b "stgb-325a-3n1" s325a_3n1 (t "Fahrlässig verursachter schädlicher Lärm" twoYearsOrFine) (h.abs3n1_325a s325a_3n1),
   b "stgb-325a-3n2" s325a_3n2 (t "Fahrlässige Gefährdung durch Lärm, Erschütterungen oder Strahlen" threeYearsOrFine) (h.abs3n2_325a s325a_3n2),
   b "stgb-325a-4" s325a_4 ("Für Fahrzeuge gelten die Absätze 1 bis 3 nicht") (h.abs4_325a s325a_4),
   b "stgb-330b-1" s330b_1 (s!"Kann-Vorschrift: Ermessensmilderung nach § 49 Abs. 2 ({(discretionary fiveYearsOrFine).text}) oder Absehen von Strafe") (h.abs1s1_330b s330b_1),
   b "stgb-330b-1s2" s330b_1s2 ("Straflosigkeit bei fahrlässigen Taten wegen tätiger Reue") (h.abs1s2_330b s330b_1s2),
   b "stgb-330b-2" s330b_2 ("Freiwilliges und ernsthaftes Bemühen genügt, wenn die Gefahr ohne Zutun des Täters abgewendet wird") (h.abs2_330b s330b_2),
   b "stgb-330c-a" s330c_a ("Anlasstat der Einziehung") (h.offence330c s330c_a),
   b "stgb-330c-n1" s330c_n1 ("Kann-Vorschrift: Einziehung der hervorgebrachten, gebrauchten oder bestimmten Gegenstände") (h.nr1_330c s330c_n1),
   b "stgb-330c-n2" s330c_n2 ("Kann-Vorschrift: Einziehung der Gegenstände, auf die sich die Tat bezieht") (h.nr2_330c s330c_n2),
   b "stgb-330c-s2" s330c_s2 ("Einziehung auch bei Dritteigentum nach § 74a (Ermessen)") (h.third330c s330c_s2),
   b "stgb-330d-1n1" s330d_1n1 ("Gewässer") (h.nr1_330d s330d_1n1),
   b "stgb-330d-1n2" s330d_1n2 ("Kerntechnische Anlage") (h.nr2_330d s330d_1n2),
   b "stgb-330d-1n3" s330d_1n3 ("Gefährliches Gut") (h.nr3_330d s330d_1n3),
   b "stgb-330d-1n4" s330d_1n4 ("Verwaltungsrechtliche Pflicht") (h.nr4_330d s330d_1n4),
   b "stgb-330d-1n4a" s330d_1n4a ("Pflicht aus einer Rechtsvorschrift") (h.a_330d s330d_1n4a),
   b "stgb-330d-1n4b" s330d_1n4b ("Pflicht aus einer gerichtlichen Entscheidung") (h.b_330d s330d_1n4b),
   b "stgb-330d-1n4c" s330d_1n4c ("Pflicht aus einem vollziehbaren Verwaltungsakt") (h.c_330d s330d_1n4c),
   b "stgb-330d-1n4d" s330d_1n4d ("Pflicht aus einer vollziehbaren Auflage") (h.d_330d s330d_1n4d),
   b "stgb-330d-1n4e" s330d_1n4e ("Pflicht aus einem öffentlich-rechtlichen Vertrag") (h.e_330d s330d_1n4e),
   b "stgb-330d-1n5" s330d_1n5 ("Handeln ohne Genehmigung, Planfeststellung oder sonstige Zulassung") (h.nr5_330d s330d_1n5),
   b "stgb-330d-2a" s330d_2a ("Tat in einem anderen Mitgliedstaat der Europäischen Union") (h.cond2_330d s330d_2a),
   b "stgb-330d-2n1" s330d_2n1 ("Entsprechende verwaltungsrechtliche Pflicht des anderen Mitgliedstaats gleichgestellt") (h.n1_330d2 s330d_2n1),
   b "stgb-330d-2n2" s330d_2n2 ("Entsprechendes Verfahren des anderen Mitgliedstaats gleichgestellt") (h.n2_330d2 s330d_2n2),
   b "stgb-330d-2n3" s330d_2n3 ("Entsprechende Untersagung des anderen Mitgliedstaats gleichgestellt") (h.n3_330d2 s330d_2n3),
   b "stgb-330d-2n4" s330d_2n4 ("Entsprechendes Verbot des anderen Mitgliedstaats gleichgestellt") (h.n4_330d2 s330d_2n4),
   b "stgb-330d-2n5" s330d_2n5 ("Entsprechende zugelassene Anlage des anderen Mitgliedstaats gleichgestellt") (h.n5_330d2 s330d_2n5),
   b "stgb-330d-2n6" s330d_2n6 ("Entsprechende Genehmigung des anderen Mitgliedstaats gleichgestellt") (h.n6_330d2 s330d_2n6),
   b "stgb-330d-2n7" s330d_2n7 ("Entsprechende Planfeststellung des anderen Mitgliedstaats gleichgestellt") (h.n7_330d2 s330d_2n7),
   b "stgb-330d-2b" s330d_2b ("Gleichstellung bei Grundlage in Rechtsvorschrift oder Hoheitsakt des anderen Mitgliedstaats") (h.basis2_330d s330d_2b),
   b "stgb-330d-2c" s330d_2c ("Gleichstellung nur bei Umsetzung oder Anwendung eines umweltschützenden Rechtsakts der Union") (h.limit2_330d s330d_2c)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Lärm einer Anlage unter Verletzung einer Rechtspflicht, vorsätzlich. -/
def noise : Act := { base with intent := .yes, negligent := .no, operates := .yes, noiseCaused := .yes, noiseSuited := .yes, protectsNoise := .no, endHealth := .no, endAnimals := .no, endThings := .no, vehicle := .no, dutyRule := .yes, dutyCourt := .no, dutyAct := .no, dutyCondition := .no, dutyContract := .no, contractCould := .no, protectsEnv := .yes }
/-- Erschütterungen gefährden die Gesundheit eines anderen. -/
def shake : Act := { noise with noiseCaused := .no, noiseSuited := .no, protectsNoise := .yes, endHealth := .yes }
/-- Tätige Reue: freiwilliges Abwenden vor erheblichem Schaden bei § 326. -/
def repent : Act := { base with o325a2 := .no, o326 := .yes, o328 := .no, o330a := .no, n325a3 := .no, n326 := .no, n328 := .no, n330a := .no, voluntary := .yes, averts := .yes, removes := .no, beforeDamage := .yes, byOthers := .no, effortVol := .no, effortSerious := .no }
/-- Einziehbarer Gegenstand einer Straftat nach § 326. -/
def seize : Act := { base with t326 := .yes, t327 := .no, t328 := .no, t329 := .no, produced := .yes, used := .no, intended := .no, relates := .no, thirdParty := .no }
/-- Begriffe des Abs. 1: Gewässer, Anlage, Gut, Pflicht, Zulassung. -/
def terms : Act := { base with surfaceWater := .yes, groundwater := .no, sea := .no, nuclearPlant := .yes, nucProduction := .yes, nucProcessing := .no, nucFission := .no, nucReprocessing := .no, goodsAct := .yes, goodsInternational := .no, dutyRule := .yes, dutyCourt := .no, dutyAct := .no, dutyCondition := .no, dutyContract := .no, contractCould := .no, protectsEnv := .yes, licence := .yes, threat := .yes, bribery := .no, collusion := .no, falseInfo := .no }
/-- Begriffe des Abs. 2: Tat in einem anderen Mitgliedstaat. -/
def abroad : Act := { base with scopeNorm := .yes, euAbroad := .yes, fDuty := .yes, fProcedure := .no, fProhibition := .no, fBan := .no, fPlant := .no, fPermit := .no, fPlanApproval := .no, fLaw := .yes, fAct := .no, implEU := .yes, implEAEC := .no, euProtects := .yes }

theorem gefaehrdung_durch_laerm_needs_the_plant_the_duty_breach_the_noise_or_the_endangerment_and_the_fault_form :
    (noise.abs1_325a s325a_1p).established ∧
    (noise.base1_325a s325a_1c).established ∧
    (({ noise with intent := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with intent := .unknown } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with operates := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with noiseCaused := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with noiseSuited := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with dutyRule := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with protectsEnv := .no } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with vehicle := .yes } : Act).abs1_325a s325a_1p).established == false ∧
    (({ noise with vehicle := .yes } : Act).abs4_325a s325a_4).established ∧
    (noise.abs4_325a s325a_4).established == false ∧
    (shake.abs2_325a s325a_2p).established ∧
    (shake.base2_325a s325a_2c).established ∧
    (({ shake with endHealth := .no, endAnimals := .yes } : Act).abs2_325a s325a_2p).established ∧
    (({ shake with endHealth := .no, endThings := .yes } : Act).abs2_325a s325a_2p).established ∧
    (({ shake with endHealth := .no } : Act).abs2_325a s325a_2p).established == false ∧
    (({ shake with protectsNoise := .no } : Act).abs2_325a s325a_2p).established == false ∧
    (({ shake with operates := .no } : Act).abs2_325a s325a_2p).established == false ∧
    (({ shake with vehicle := .yes } : Act).abs2_325a s325a_2p).established == false ∧
    (({ shake with intent := .no } : Act).abs2_325a s325a_2p).established == false ∧
    (({ noise with intent := .no, negligent := .yes } : Act).abs3n1_325a s325a_3n1).established ∧
    (({ noise with intent := .no, negligent := .no } : Act).abs3n1_325a s325a_3n1).established == false ∧
    (noise.abs3n1_325a s325a_3n1).established == false ∧
    (({ noise with intent := .no, negligent := .yes, noiseSuited := .no } : Act).abs3n1_325a s325a_3n1).established == false ∧
    (({ shake with intent := .no, negligent := .yes } : Act).abs3n2_325a s325a_3n2).established ∧
    (({ shake with intent := .no, negligent := .yes, endHealth := .no } : Act).abs3n2_325a s325a_3n2).established == false ∧
    (shake.abs3n2_325a s325a_3n2).established == false ∧
    twoYearsOrFine.valid ∧ threeYearsOrFine.valid ∧ fiveYearsOrFine.valid := by
  decide +kernel

theorem taetige_reue_bei_umweltstraftaten_needs_the_listed_offence_the_voluntary_averting_and_the_time_before_damage :
    (repent.abs1s1_330b s330b_1).established ∧
    (({ repent with o326 := .no } : Act).abs1s1_330b s330b_1).established == false ∧
    (({ repent with o326 := .no, o330a := .yes } : Act).abs1s1_330b s330b_1).established ∧
    (({ repent with voluntary := .no } : Act).abs1s1_330b s330b_1).established == false ∧
    (({ repent with voluntary := .unknown } : Act).abs1s1_330b s330b_1).established == false ∧
    (({ repent with beforeDamage := .no } : Act).abs1s1_330b s330b_1).established == false ∧
    (({ repent with averts := .no, removes := .yes } : Act).abs1s1_330b s330b_1).established ∧
    (({ repent with averts := .no } : Act).abs1s1_330b s330b_1).established == false ∧
    (({ repent with o326 := .no, n326 := .yes } : Act).abs1s2_330b s330b_1s2).established ∧
    (repent.abs1s2_330b s330b_1s2).established == false ∧
    (({ repent with o326 := .no, n326 := .yes, beforeDamage := .no } : Act).abs1s2_330b s330b_1s2).established == false ∧
    (({ repent with averts := .no, byOthers := .yes, effortVol := .yes, effortSerious := .yes } : Act).abs2_330b s330b_2).established ∧
    (({ repent with averts := .no, byOthers := .yes, effortVol := .yes, effortSerious := .no } : Act).abs2_330b s330b_2).established == false ∧
    (repent.abs2_330b s330b_2).established == false ∧
    (({ repent with byOthers := .yes, effortVol := .yes, effortSerious := .yes, beforeDamage := .no } : Act).abs2_330b s330b_2).established == false ∧
    fiveYearsOrFine.valid := by
  decide +kernel

theorem einziehung_needs_the_listed_offence_the_object_relation_and_for_section_74a_third_party_ownership :
    (seize.offence330c s330c_a).established ∧
    (seize.nr1_330c s330c_n1).established ∧
    (seize.nr2_330c s330c_n2).established == false ∧
    (({ seize with produced := .no, used := .yes } : Act).nr1_330c s330c_n1).established ∧
    (({ seize with produced := .no, intended := .yes } : Act).nr1_330c s330c_n1).established ∧
    (({ seize with produced := .no } : Act).nr1_330c s330c_n1).established == false ∧
    (({ seize with relates := .yes } : Act).nr2_330c s330c_n2).established ∧
    (({ seize with t326 := .no } : Act).nr1_330c s330c_n1).established == false ∧
    (({ seize with t326 := .unknown } : Act).nr1_330c s330c_n1).established == false ∧
    (({ seize with t326 := .no, t329 := .yes } : Act).nr1_330c s330c_n1).established ∧
    (({ seize with t326 := .no, relates := .yes } : Act).nr2_330c s330c_n2).established == false ∧
    (({ seize with thirdParty := .yes } : Act).third330c s330c_s2).established ∧
    (seize.third330c s330c_s2).established == false ∧
    (({ seize with thirdParty := .yes, produced := .no } : Act).third330c s330c_s2).established == false ∧
    (({ seize with produced := .no, relates := .yes, thirdParty := .yes } : Act).third330c s330c_s2).established := by
  decide +kernel

theorem begriffsbestimmungen_define_the_water_body_the_installation_the_good_the_duty_and_the_permit :
    (terms.nr1_330d s330d_1n1).established ∧
    (({ terms with surfaceWater := .no, groundwater := .yes } : Act).nr1_330d s330d_1n1).established ∧
    (({ terms with surfaceWater := .no, sea := .yes } : Act).nr1_330d s330d_1n1).established ∧
    (({ terms with surfaceWater := .no } : Act).nr1_330d s330d_1n1).established == false ∧
    (terms.nr2_330d s330d_1n2).established ∧
    (({ terms with nucProduction := .no, nucReprocessing := .yes } : Act).nr2_330d s330d_1n2).established ∧
    (({ terms with nucProduction := .no, nucProcessing := .yes } : Act).nr2_330d s330d_1n2).established ∧
    (({ terms with nucProduction := .no, nucFission := .yes } : Act).nr2_330d s330d_1n2).established ∧
    (({ terms with nuclearPlant := .no } : Act).nr2_330d s330d_1n2).established == false ∧
    (({ terms with nucProduction := .no } : Act).nr2_330d s330d_1n2).established == false ∧
    (terms.nr3_330d s330d_1n3).established ∧
    (({ terms with goodsAct := .no, goodsInternational := .yes } : Act).nr3_330d s330d_1n3).established ∧
    (({ terms with goodsAct := .no } : Act).nr3_330d s330d_1n3).established == false ∧
    (terms.nr4_330d s330d_1n4).established ∧
    (terms.a_330d s330d_1n4a).established ∧
    (({ terms with dutyRule := .no, dutyCourt := .yes } : Act).b_330d s330d_1n4b).established ∧
    (({ terms with dutyRule := .no, dutyAct := .yes } : Act).nr4_330d s330d_1n4).established ∧
    (({ terms with dutyRule := .no, dutyCondition := .yes } : Act).d_330d s330d_1n4d).established ∧
    (({ terms with dutyRule := .no, dutyContract := .yes, contractCould := .yes } : Act).e_330d s330d_1n4e).established ∧
    (({ terms with dutyRule := .no, dutyContract := .yes, contractCould := .no } : Act).nr4_330d s330d_1n4).established == false ∧
    (({ terms with dutyRule := .no } : Act).nr4_330d s330d_1n4).established == false ∧
    (({ terms with protectsEnv := .no } : Act).nr4_330d s330d_1n4).established == false ∧
    (({ terms with protectsEnv := .unknown } : Act).nr4_330d s330d_1n4).established == false ∧
    (terms.nr5_330d s330d_1n5).established ∧
    (({ terms with threat := .no, falseInfo := .yes } : Act).nr5_330d s330d_1n5).established ∧
    (({ terms with threat := .no } : Act).nr5_330d s330d_1n5).established == false ∧
    (({ terms with licence := .no } : Act).nr5_330d s330d_1n5).established == false := by
  decide +kernel

theorem gleichstellung_im_eu_ausland_needs_the_foreign_counterpart_the_member_state_basis_and_the_environmental_act :
    (abroad.cond2_330d s330d_2a).established ∧
    (abroad.n1_330d2 s330d_2n1).established ∧
    (abroad.n2_330d2 s330d_2n2).established == false ∧
    (({ abroad with fDuty := .no, fProcedure := .yes } : Act).n2_330d2 s330d_2n2).established ∧
    (({ abroad with fDuty := .no, fProhibition := .yes } : Act).n3_330d2 s330d_2n3).established ∧
    (({ abroad with fDuty := .no, fBan := .yes } : Act).n4_330d2 s330d_2n4).established ∧
    (({ abroad with fDuty := .no, fPlant := .yes } : Act).n5_330d2 s330d_2n5).established ∧
    (({ abroad with fDuty := .no, fPermit := .yes } : Act).n6_330d2 s330d_2n6).established ∧
    (({ abroad with fDuty := .no, fPlanApproval := .yes } : Act).n7_330d2 s330d_2n7).established ∧
    (({ abroad with euAbroad := .no } : Act).n1_330d2 s330d_2n1).established == false ∧
    (({ abroad with scopeNorm := .no } : Act).n1_330d2 s330d_2n1).established == false ∧
    (({ abroad with fDuty := .no } : Act).n1_330d2 s330d_2n1).established == false ∧
    (abroad.basis2_330d s330d_2b).established ∧
    (({ abroad with fLaw := .no, fAct := .yes } : Act).n1_330d2 s330d_2n1).established ∧
    (({ abroad with fLaw := .no } : Act).basis2_330d s330d_2b).established == false ∧
    (abroad.limit2_330d s330d_2c).established ∧
    (({ abroad with implEU := .no, implEAEC := .yes } : Act).limit2_330d s330d_2c).established ∧
    (({ abroad with implEU := .no } : Act).limit2_330d s330d_2c).established == false ∧
    (({ abroad with euProtects := .no } : Act).n1_330d2 s330d_2n1).established == false ∧
    (({ abroad with euProtects := .unknown } : Act).limit2_330d s330d_2c).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und Fahrlässigkeit, Verletzung verwaltungsrechtlicher Pflichten, Gefährdungen, Freiwilligkeit und Schadenseintritt, Anlasstat und Gegenstandsbezug sowie die Anknüpfung an Rechtsakte der Europäischen Union sind festgestellt."]⟩
def cases : List PackageCase := [
  demo "325a-noise" "Lärm einer Anlage gefährdet die Gesundheit anderer außerhalb des Anlagenbereichs." (noise),
  demo "325a-vibrations" "Erschütterungen gefährden die Gesundheit eines anderen." (shake),
  demo "325a-animals" "Erschütterungen gefährden fremde Tiere." (({ shake with endHealth := .no, endAnimals := .yes } : Act)),
  demo "325a-things" "Erschütterungen gefährden fremde Sachen von bedeutendem Wert." (({ shake with endHealth := .no, endThings := .yes } : Act)),
  demo "325a-negligent-noise" "Der Täter verursacht den Lärm fahrlässig." (({ noise with intent := .no, negligent := .yes } : Act)),
  demo "325a-negligent-vibrations" "Der Täter gefährdet fahrlässig durch Erschütterungen." (({ shake with intent := .no, negligent := .yes } : Act)),
  demo "325a-vehicle" "Es handelt sich um ein Kraftfahrzeug." (({ noise with vehicle := .yes } : Act)),
  demo "325a-no-plant" "Es wird keine Anlage betrieben." (({ noise with operates := .no } : Act)),
  demo "325a-no-duty" "Es besteht keine verwaltungsrechtliche Pflicht." (({ noise with dutyRule := .no } : Act)),
  demo "325a-not-harmful" "Der Lärm ist nicht zur Gesundheitsschädigung geeignet." (({ noise with noiseSuited := .no } : Act)),
  demo "325a-no-danger" "Niemand und nichts wird gefährdet." (({ shake with endHealth := .no, endAnimals := .no, endThings := .no } : Act)),
  demo "325a-no-intent" "Der Täter handelt nicht vorsätzlich und nicht fahrlässig." (({ noise with intent := .no, negligent := .no } : Act)),
  demo "330b-averted" "Der Täter wendet die Gefahr freiwillig vor erheblichem Schaden ab." (repent),
  demo "330b-removed" "Der Täter beseitigt den Zustand freiwillig." (({ repent with averts := .no, removes := .yes } : Act)),
  demo "330b-negligent-offence" "Tätige Reue bei einer fahrlässigen Tat nach § 326 Abs. 5." (({ repent with o326 := .no, n326 := .yes } : Act)),
  demo "330b-others-avert" "Andere wenden die Gefahr ab; der Täter bemüht sich freiwillig und ernsthaft." (({ repent with averts := .no, byOthers := .yes, effortVol := .yes, effortSerious := .yes } : Act)),
  demo "330b-effort-not-serious" "Das Bemühen des Täters ist nicht ernsthaft." (({ repent with averts := .no, byOthers := .yes, effortVol := .yes, effortSerious := .no } : Act)),
  demo "330b-too-late" "Der erhebliche Schaden ist bereits entstanden." (({ repent with beforeDamage := .no } : Act)),
  demo "330b-not-voluntary" "Der Täter handelt nicht freiwillig." (({ repent with voluntary := .no } : Act)),
  demo "330b-other-offence" "Es liegt keine der genannten Taten vor." (({ repent with o326 := .no } : Act)),
  demo "330c-produced" "Der Gegenstand ist durch eine Tat nach § 326 hervorgebracht." (seize),
  demo "330c-used" "Der Gegenstand wurde zur Begehung gebraucht." (({ seize with produced := .no, used := .yes } : Act)),
  demo "330c-intended" "Der Gegenstand war zur Begehung bestimmt." (({ seize with produced := .no, intended := .yes } : Act)),
  demo "330c-related" "Die Tat bezieht sich auf den Gegenstand." (({ seize with produced := .no, relates := .yes } : Act)),
  demo "330c-third-party" "Der Gegenstand gehört einem Dritten." (({ seize with thirdParty := .yes } : Act)),
  demo "330c-unrelated" "Der Gegenstand hat keinen Bezug zur Tat." (({ seize with produced := .no } : Act)),
  demo "330c-other-offence" "Es liegt keine der genannten Straftaten vor." (({ seize with t326 := .no } : Act)),
  demo "330c-water-offence" "Anlasstat nach § 329." (({ seize with t326 := .no, t329 := .yes } : Act)),
  demo "330d-terms" "Oberirdisches Gewässer, kerntechnische Anlage, gefährliches Gut, Rechtspflicht und erwirkte Genehmigung." (terms),
  demo "330d-groundwater" "Das Grundwasser ist ein Gewässer." (({ terms with surfaceWater := .no, groundwater := .yes } : Act)),
  demo "330d-sea" "Das Meer ist ein Gewässer." (({ terms with surfaceWater := .no, sea := .yes } : Act)),
  demo "330d-no-water" "Weder Gewässer noch Grundwasser noch Meer." (({ terms with surfaceWater := .no } : Act)),
  demo "330d-reprocessing" "Aufarbeitung bestrahlter Kernbrennstoffe." (({ terms with nucProduction := .no, nucReprocessing := .yes } : Act)),
  demo "330d-fission" "Spaltung von Kernbrennstoffen." (({ terms with nucProduction := .no, nucFission := .yes } : Act)),
  demo "330d-processing" "Bearbeitung von Kernbrennstoffen." (({ terms with nucProduction := .no, nucProcessing := .yes } : Act)),
  demo "330d-no-nuclear" "Es ist keine Anlage für Kernbrennstoffe." (({ terms with nuclearPlant := .no } : Act)),
  demo "330d-international-goods" "Ein Gut nach den Vorschriften über die internationale Beförderung." (({ terms with goodsAct := .no, goodsInternational := .yes } : Act)),
  demo "330d-no-goods" "Kein gefährliches Gut." (({ terms with goodsAct := .no } : Act)),
  demo "330d-court-duty" "Die Pflicht ergibt sich aus einer gerichtlichen Entscheidung." (({ terms with dutyRule := .no, dutyCourt := .yes } : Act)),
  demo "330d-act-duty" "Die Pflicht ergibt sich aus einem vollziehbaren Verwaltungsakt." (({ terms with dutyRule := .no, dutyAct := .yes } : Act)),
  demo "330d-condition-duty" "Die Pflicht ergibt sich aus einer vollziehbaren Auflage." (({ terms with dutyRule := .no, dutyCondition := .yes } : Act)),
  demo "330d-contract-duty" "Die Pflicht ergibt sich aus einem Vertrag und hätte auch durch Verwaltungsakt auferlegt werden können." (({ terms with dutyRule := .no, dutyContract := .yes, contractCould := .yes } : Act)),
  demo "330d-contract-only" "Die Vertragspflicht hätte nicht durch Verwaltungsakt auferlegt werden können." (({ terms with dutyRule := .no, dutyContract := .yes, contractCould := .no } : Act)),
  demo "330d-no-environmental-aim" "Die Pflicht dient nicht dem Umweltschutz." (({ terms with protectsEnv := .no } : Act)),
  demo "330d-bribed-permit" "Die Genehmigung wurde durch Bestechung erwirkt." (({ terms with threat := .no, bribery := .yes } : Act)),
  demo "330d-collusion-permit" "Die Genehmigung wurde durch Kollusion erwirkt." (({ terms with threat := .no, collusion := .yes } : Act)),
  demo "330d-false-information" "Die Genehmigung wurde durch falsche Angaben erschlichen." (({ terms with threat := .no, falseInfo := .yes } : Act)),
  demo "330d-proper-permit" "Die Genehmigung ist ordnungsgemäß erteilt." (({ terms with threat := .no } : Act)),
  demo "330d-no-permit-at-all" "Es wurde auf Grund keiner Zulassung gehandelt." (({ terms with licence := .no } : Act)),
  demo "330d-abroad-duty" "Eine entsprechende Pflicht im anderen Mitgliedstaat." (abroad),
  demo "330d-abroad-procedure" "Ein entsprechendes Verfahren im anderen Mitgliedstaat." (({ abroad with fDuty := .no, fProcedure := .yes } : Act)),
  demo "330d-abroad-prohibition" "Eine entsprechende Untersagung." (({ abroad with fDuty := .no, fProhibition := .yes } : Act)),
  demo "330d-abroad-ban" "Ein entsprechendes Verbot." (({ abroad with fDuty := .no, fBan := .yes } : Act)),
  demo "330d-abroad-plant" "Eine entsprechende zugelassene Anlage." (({ abroad with fDuty := .no, fPlant := .yes } : Act)),
  demo "330d-abroad-permit" "Eine entsprechende Genehmigung." (({ abroad with fDuty := .no, fPermit := .yes } : Act)),
  demo "330d-abroad-planning" "Eine entsprechende Planfeststellung." (({ abroad with fDuty := .no, fPlanApproval := .yes } : Act)),
  demo "330d-abroad-sovereign-act" "Die Grundlage ist ein Hoheitsakt des anderen Mitgliedstaats." (({ abroad with fLaw := .no, fAct := .yes } : Act)),
  demo "330d-abroad-no-basis" "Weder Rechtsvorschrift noch Hoheitsakt des anderen Mitgliedstaats." (({ abroad with fLaw := .no } : Act)),
  demo "330d-abroad-atomic" "Der Rechtsakt ist ein Rechtsakt der Europäischen Atomgemeinschaft." (({ abroad with implEU := .no, implEAEC := .yes } : Act)),
  demo "330d-abroad-no-eu-act" "Es wird kein Rechtsakt der Union umgesetzt." (({ abroad with implEU := .no } : Act)),
  demo "330d-abroad-not-protective" "Der Rechtsakt dient nicht dem Umweltschutz." (({ abroad with euProtects := .no } : Act)),
  demo "330d-domestic" "Die Tat ist im Inland begangen." (({ abroad with euAbroad := .no } : Act)),
  demo "330d-abroad-other-norm" "Es geht nicht um die genannten Vorschriften." (({ abroad with scopeNorm := .no } : Act))
]

end Examples

def package : Package := ⟨"environment-two",
  "Lärm, Erschütterungen und nichtionisierende Strahlen, tätige Reue, Einziehung und Begriffsbestimmungen bei Straftaten gegen die Umwelt nach §§ 325a bis 330d StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.EnvironmentTwo
