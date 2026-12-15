import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.BodilyHarmTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 221
abbrev s221N1 := "stgb.221.1.1.1.putting-a-person-into-a-helpless-situation"
abbrev s221N2 := "stgb.221.1.1.2.abandoning-a-helpless-person-despite-a-duty-of-care"
abbrev s221A1 := "stgb.221.1.1.endangering-life-or-health-through-it"
abbrev s221R1 := "stgb.221.1.1.punishment-for-exposure"
abbrev s221A2 := "stgb.221.2.1.heavier-punishment-in-qualified-cases"
abbrev s221A2N1 := "stgb.221.2.1.1.against-own-child-or-person-entrusted"
abbrev s221A2N2 := "stgb.221.2.1.2.causing-a-serious-health-harm"
abbrev s221A3 := "stgb.221.3.1.death-of-the-victim"
abbrev s221A4a := "stgb.221.4.1.less-serious-case-of-paragraph-2"
abbrev s221A4b := "stgb.221.4.1.less-serious-case-of-paragraph-3"
-- § 225
abbrev s225V := "stgb.225.1.1.person-under-eighteen-or-defenceless"
abbrev s225N1 := "stgb.225.1.1.1.in-the-care-or-custody-of-the-offender"
abbrev s225N2 := "stgb.225.1.1.2.member-of-the-household"
abbrev s225N3 := "stgb.225.1.1.3.left-to-the-offender-by-the-person-responsible"
abbrev s225N4 := "stgb.225.1.1.4.subordinate-in-service-or-employment"
abbrev s225A1a := "stgb.225.1.1.torturing-or-roughly-mistreating"
abbrev s225A1b := "stgb.225.1.1.damaging-health-by-malicious-neglect"
abbrev s225R1 := "stgb.225.1.1.punishment-for-mistreating-wards"
abbrev s225A2 := "stgb.225.2.1.attempt-punishable"
abbrev s225A3 := "stgb.225.3.1.heavier-punishment-for-endangering-the-ward"
abbrev s225A3N1 := "stgb.225.3.1.1.danger-of-death-or-serious-harm"
abbrev s225A3N2 := "stgb.225.3.1.2.danger-to-development"
abbrev s225A4a := "stgb.225.4.1.less-serious-case-of-paragraph-1"
abbrev s225A4b := "stgb.225.4.1.less-serious-case-of-paragraph-3"
-- § 226a
abbrev s226aA1 := "stgb.226a.1.1.mutilating-female-genitals"
abbrev s226aR1 := "stgb.226a.1.1.punishment-for-mutilation"
abbrev s226aA2 := "stgb.226a.2.1.less-serious-case"
-- § 227
abbrev s227A1 := "stgb.227.1.1.causing-death-through-the-bodily-harm"
abbrev s227R1 := "stgb.227.1.1.punishment-for-bodily-harm-resulting-in-death"
abbrev s227A2 := "stgb.227.2.1.less-serious-case"
-- § 228
abbrev s228A := "stgb.228.1.bodily-harm-with-the-consent-of-the-injured-person"
abbrev s228R := "stgb.228.1.unlawful-only-if-contrary-to-good-morals"
-- § 231
abbrev s231A1a := "stgb.231.1.1.taking-part-in-a-brawl-or-an-attack-by-several"
abbrev s231A1b := "stgb.231.1.1.death-or-serious-bodily-harm-caused-by-it"
abbrev s231R1 := "stgb.231.1.1.punishment-for-taking-part"
abbrev s231A2 := "stgb.231.2.1.no-punishment-where-the-taking-part-is-not-reproachable"

/-- Strafrahmen in Monaten Freiheitsstrafe (ohne Geldstrafe). -/
def term (minMonths maxMonths : Nat) : Range := { minMonths, maxMonths }

/-- § 221 Abs. 1: drei Monate bis fünf Jahre; § 225 Abs. 4 Alt. 1 gleich. -/
def threeMonthsToFive : Range := term 3 60
/-- §§ 221 Abs. 2 und 4 Alt. 2, 227 Abs. 2: ein Jahr bis zehn Jahre. -/
def oneToTen : Range := term 12 120
/-- §§ 221 Abs. 3, 227 Abs. 1: nicht unter drei Jahren. -/
def threeYearsUp : Range := term 36 180
/-- §§ 221 Abs. 4 Alt. 1, 225 Abs. 4 Alt. 2, 226a Abs. 2: sechs Monate bis fünf Jahre. -/
def sixMonthsToFive : Range := term 6 60
/-- § 225 Abs. 1: sechs Monate bis zehn Jahre. -/
def sixMonthsToTen : Range := term 6 120
/-- §§ 225 Abs. 3, 226a Abs. 1: nicht unter einem Jahr. -/
def oneYearUp : Range := term 12 180
/-- § 231 Abs. 1: bis zu drei Jahren oder Geldstrafe. -/
def brawlRange : Range := { maxMonths := 36, fineMaxRates := some 360 }

structure Act where
  actor : String
  /-- Vorsatz hinsichtlich der Tat. -/
  intent : Evidence := .unknown
  /-- Wenigstens Fahrlässigkeit hinsichtlich der schweren Folge (§ 18). -/
  resultFault : Evidence := .unknown
  /-- Minder schwerer Fall nach der Gesamtwürdigung. -/
  lesser : Evidence := .unknown
  -- § 221
  putHelpless : Evidence := .unknown
  inHelpless : Evidence := .unknown
  abandoned : Evidence := .unknown
  custody : Evidence := .unknown
  dutyToHelp : Evidence := .unknown
  danger : Evidence := .unknown
  ownChild : Evidence := .unknown
  entrusted : Evidence := .unknown
  severeHarm : Evidence := .unknown
  death : Evidence := .unknown
  -- § 225
  under18 : Evidence := .unknown
  defenceless : Evidence := .unknown
  care : Evidence := .unknown
  household : Evidence := .unknown
  handedOver : Evidence := .unknown
  subordinate : Evidence := .unknown
  torments : Evidence := .unknown
  brutal : Evidence := .unknown
  neglect : Evidence := .unknown
  healthDamaged : Evidence := .unknown
  dangerLife : Evidence := .unknown
  dangerDevelopment : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 226a
  genitals : Evidence := .unknown
  mutilates : Evidence := .unknown
  -- §§ 227, 228
  harm : Evidence := .unknown
  deathLink : Evidence := .unknown
  consent : Evidence := .unknown
  immoral : Evidence := .unknown
  -- § 231
  participates : Evidence := .unknown
  brawl : Evidence := .unknown
  groupAttack : Evidence := .unknown
  seriousHarm226 : Evidence := .unknown
  blameless : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.fault (h : Act) (s : String) : Guard :=
  f "Der Täter handelt hinsichtlich der schweren Folge wenigstens fahrlässig (§ 18)" h.resultFault s
def Act.minor (h : Act) (s : String) : Guard := f "Minder schwerer Fall" h.lesser s

-- § 221
def Act.n1_221 (h : Act) (s : String) : Guard := f "Versetzt einen Menschen in eine hilflose Lage" h.putHelpless s
def Act.n2_221 (h : Act) (s : String) : Guard := .all [
  f "Der Mensch befindet sich in einer hilflosen Lage" h.inHelpless s,
  f "Lässt ihn in dieser Lage im Stich" h.abandoned s,
  .any [f "Der Täter hat ihn in seiner Obhut" h.custody s,
        f "Der Täter ist sonst zum Beistand verpflichtet" h.dutyToHelp s]]
def Act.danger221 (h : Act) (s : String) : Guard :=
  f "Setzt ihn dadurch der Gefahr des Todes oder einer schweren Gesundheitsschädigung aus" h.danger s
def Act.abs1_221 (h : Act) (s : String) : Guard := .all [h.vors s, .any [h.n1_221 s, h.n2_221 s], h.danger221 s]
def Act.q1_221 (h : Act) (s : String) : Guard := .all [h.abs1_221 s,
  .any [f "Die Tat richtet sich gegen sein Kind" h.ownChild s,
        f "Die Tat richtet sich gegen eine Person, die ihm zur Erziehung oder Betreuung in der Lebensführung anvertraut ist" h.entrusted s]]
def Act.q2_221 (h : Act) (s : String) : Guard := .all [h.abs1_221 s,
  f "Verursacht durch die Tat eine schwere Gesundheitsschädigung des Opfers" h.severeHarm s, h.fault s]
def Act.abs2_221 (h : Act) (s : String) : Guard := .any [h.q1_221 s, h.q2_221 s]
def Act.abs3_221 (h : Act) (s : String) : Guard := .all [h.abs1_221 s,
  f "Verursacht durch die Tat den Tod des Opfers" h.death s, h.fault s]
def Act.mild2_221 (h : Act) (s : String) : Guard := .all [h.abs2_221 s, h.minor s]
def Act.mild3_221 (h : Act) (s : String) : Guard := .all [h.abs3_221 s, h.minor s]

-- § 225
def Act.victim225 (h : Act) (s : String) : Guard := .any [
  f "Person unter achtzehn Jahren" h.under18 s,
  f "Wegen Gebrechlichkeit oder Krankheit wehrlose Person" h.defenceless s]
def Act.n1_225 (h : Act) (s : String) : Guard := f "Die Person untersteht der Fürsorge oder Obhut des Täters" h.care s
def Act.n2_225 (h : Act) (s : String) : Guard := f "Die Person gehört dem Hausstand des Täters an" h.household s
def Act.n3_225 (h : Act) (s : String) : Guard :=
  f "Die Person ist von dem Fürsorgepflichtigen der Gewalt des Täters überlassen worden" h.handedOver s
def Act.n4_225 (h : Act) (s : String) : Guard :=
  f "Die Person ist dem Täter im Rahmen eines Dienst- oder Arbeitsverhältnisses untergeordnet" h.subordinate s
def Act.relation225 (h : Act) (s : String) : Guard := .any [h.n1_225 s, h.n2_225 s, h.n3_225 s, h.n4_225 s]
def Act.mistreat225 (h : Act) (s : String) : Guard := .any [
  f "Quält die Person" h.torments s, f "Misshandelt die Person roh" h.brutal s]
def Act.neglect225 (h : Act) (s : String) : Guard := .all [
  f "Vernachlässigt böswillig die Pflicht, für die Person zu sorgen" h.neglect s,
  f "Schädigt sie dadurch an der Gesundheit" h.healthDamaged s]
def Act.abs1_225 (h : Act) (s : String) : Guard := .all [h.vors s, h.victim225 s, h.relation225 s,
  .any [h.mistreat225 s, h.neglect225 s]]
def Act.attempt225 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will eine Tat nach Absatz 1 begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]
def Act.n1_225_3 (h : Act) (s : String) : Guard := .all [h.abs1_225 s,
  f "Bringt die Person in die Gefahr des Todes oder einer schweren Gesundheitsschädigung" h.dangerLife s, h.fault s]
def Act.n2_225_3 (h : Act) (s : String) : Guard := .all [h.abs1_225 s,
  f "Bringt die Person in die Gefahr einer erheblichen Schädigung der körperlichen oder seelischen Entwicklung" h.dangerDevelopment s,
  h.fault s]
def Act.abs3_225 (h : Act) (s : String) : Guard := .any [h.n1_225_3 s, h.n2_225_3 s]
def Act.mild1_225 (h : Act) (s : String) : Guard := .all [h.abs1_225 s, h.minor s]
def Act.mild3_225 (h : Act) (s : String) : Guard := .all [h.abs3_225 s, h.minor s]

-- § 226a
def Act.abs1_226a (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Äußere Genitalien einer weiblichen Person" h.genitals s, f "Verstümmelt sie" h.mutilates s]
def Act.mild_226a (h : Act) (s : String) : Guard := .all [h.abs1_226a s, h.minor s]

-- § 228
def Act.given228 (h : Act) (s : String) : Guard := .all [
  f "Der Täter nimmt eine Körperverletzung vor" h.harm s,
  f "Die verletzte Person hat in die Körperverletzung eingewilligt" h.consent s]
def Act.unlawful228 (h : Act) (s : String) : Guard := .all [h.given228 s,
  f "Die Tat verstößt trotz der Einwilligung gegen die guten Sitten" h.immoral s]
def Act.justified228 (h : Act) (s : String) : Guard := .all [h.given228 s,
  .neg (f "Die Tat verstößt trotz der Einwilligung gegen die guten Sitten" h.immoral s)]

-- § 227
def Act.abs1_227 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter verwirklicht eine Körperverletzung (§§ 223 bis 226a)" h.harm s,
  .neg (h.justified228 s),
  f "Verursacht den Tod der verletzten Person" h.death s,
  f "Der Tod beruht gerade auf der Körperverletzung (Gefahrzusammenhang)" h.deathLink s, h.fault s]
def Act.mild_227 (h : Act) (s : String) : Guard := .all [h.abs1_227 s, h.minor s]

-- § 231
def Act.part231 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Beteiligt sich" h.participates s,
  .any [f "An einer Schlägerei" h.brawl s, f "An einem von mehreren verübten Angriff" h.groupAttack s]]
def Act.result231 (h : Act) (s : String) : Guard := .any [
  f "Durch die Schlägerei oder den Angriff ist der Tod eines Menschen verursacht worden" h.death s,
  f "Durch die Schlägerei oder den Angriff ist eine schwere Körperverletzung (§ 226) verursacht worden" h.seriousHarm226 s]
def Act.blameless231 (h : Act) (s : String) : Guard :=
  f "Der Beteiligte war beteiligt, ohne dass ihm dies vorzuwerfen ist" h.blameless s
def Act.abs1_231 (h : Act) (s : String) : Guard := .all [h.part231 s, h.result231 s, .neg (h.blameless231 s)]
def Act.exempt231 (h : Act) (s : String) : Guard := .all [h.part231 s, h.result231 s, h.blameless231 s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-221-n1" s221N1 "Versetzen in eine hilflose Lage" (h.n1_221 s221N1),
   b "stgb-221-n2" s221N2 "Im Stich lassen trotz Obhut oder Beistandspflicht" (h.n2_221 s221N2),
   b "stgb-221-1" s221A1 "Aussetzung: Gefahr des Todes oder einer schweren Gesundheitsschädigung" (h.abs1_221 s221A1),
   b "stgb-221-r1" s221R1 (t "Aussetzung" threeMonthsToFive) (h.abs1_221 s221R1),
   b "stgb-221-2" s221A2 (t "Aussetzung in einem qualifizierten Fall" oneToTen) (h.abs2_221 s221A2),
   b "stgb-221-2n1" s221A2N1 "Tat gegen das eigene Kind oder einen Anvertrauten" (h.q1_221 s221A2N1),
   b "stgb-221-2n2" s221A2N2 "Verursachung einer schweren Gesundheitsschädigung" (h.q2_221 s221A2N2),
   b "stgb-221-3" s221A3 (t "Aussetzung mit Todesfolge" threeYearsUp) (h.abs3_221 s221A3),
   b "stgb-221-4a" s221A4a (t "Minder schwerer Fall der Aussetzung nach Absatz 2" sixMonthsToFive) (h.mild2_221 s221A4a),
   b "stgb-221-4b" s221A4b (t "Minder schwerer Fall der Aussetzung nach Absatz 3" oneToTen) (h.mild3_221 s221A4b),
   b "stgb-225-v" s225V "Opfer ist unter achtzehn oder wehrlos" (.all [h.victim225 s225V, h.relation225 s225V]),
   b "stgb-225-n1" s225N1 "Schutzverhältnis: Fürsorge oder Obhut" (.all [h.victim225 s225N1, h.n1_225 s225N1]),
   b "stgb-225-n2" s225N2 "Schutzverhältnis: Hausstand" (.all [h.victim225 s225N2, h.n2_225 s225N2]),
   b "stgb-225-n3" s225N3 "Schutzverhältnis: der Gewalt überlassen" (.all [h.victim225 s225N3, h.n3_225 s225N3]),
   b "stgb-225-n4" s225N4 "Schutzverhältnis: Dienst- oder Arbeitsverhältnis" (.all [h.victim225 s225N4, h.n4_225 s225N4]),
   b "stgb-225-1a" s225A1a "Quälen oder rohes Misshandeln eines Schutzbefohlenen" (.all [h.vors s225A1a, h.victim225 s225A1a, h.relation225 s225A1a, h.mistreat225 s225A1a]),
   b "stgb-225-1b" s225A1b "Gesundheitsschädigung durch böswillige Vernachlässigung" (.all [h.vors s225A1b, h.victim225 s225A1b, h.relation225 s225A1b, h.neglect225 s225A1b]),
   b "stgb-225-r1" s225R1 (t "Misshandlung von Schutzbefohlenen" sixMonthsToTen) (h.abs1_225 s225R1),
   b "stgb-225-2" s225A2 "Der Versuch ist strafbar" (h.attempt225 s225A2),
   b "stgb-225-3" s225A3 (t "Gefährdung des Schutzbefohlenen" oneYearUp) (h.abs3_225 s225A3),
   b "stgb-225-3n1" s225A3N1 "Gefahr des Todes oder einer schweren Gesundheitsschädigung" (h.n1_225_3 s225A3N1),
   b "stgb-225-3n2" s225A3N2 "Gefahr einer erheblichen Entwicklungsschädigung" (h.n2_225_3 s225A3N2),
   b "stgb-225-4a" s225A4a (t "Minder schwerer Fall der Misshandlung nach Absatz 1" threeMonthsToFive) (h.mild1_225 s225A4a),
   b "stgb-225-4b" s225A4b (t "Minder schwerer Fall der Misshandlung nach Absatz 3" sixMonthsToFive) (h.mild3_225 s225A4b),
   b "stgb-226a-1" s226aA1 "Verstümmelung weiblicher Genitalien" (h.abs1_226a s226aA1),
   b "stgb-226a-r1" s226aR1 (t "Verstümmelung weiblicher Genitalien" oneYearUp) (h.abs1_226a s226aR1),
   b "stgb-226a-2" s226aA2 (t "Minder schwerer Fall der Genitalverstümmelung" sixMonthsToFive) (h.mild_226a s226aA2),
   b "stgb-227-1" s227A1 "Körperverletzung mit Todesfolge" (h.abs1_227 s227A1),
   b "stgb-227-r1" s227R1 (t "Körperverletzung mit Todesfolge" threeYearsUp) (h.abs1_227 s227R1),
   b "stgb-227-2" s227A2 (t "Minder schwerer Fall der Körperverletzung mit Todesfolge" oneToTen) (h.mild_227 s227A2),
   b "stgb-228-a" s228A "Körperverletzung mit Einwilligung der verletzten Person" (h.given228 s228A),
   b "stgb-228-unlawful" s228R "Rechtswidrig: die Tat verstößt trotz der Einwilligung gegen die guten Sitten" (h.unlawful228 s228R),
   b "stgb-228-justified" s228R "Gerechtfertigt: die Einwilligung trägt, kein Verstoß gegen die guten Sitten" (h.justified228 s228R),
   b "stgb-231-1a" s231A1a "Beteiligung an einer Schlägerei oder einem von mehreren verübten Angriff" (h.part231 s231A1a),
   b "stgb-231-1b" s231A1b "Tod oder schwere Körperverletzung durch die Schlägerei oder den Angriff" (h.result231 s231A1b),
   b "stgb-231-r1" s231R1 (t "Beteiligung an einer Schlägerei" brawlRange) (h.abs1_231 s231R1),
   b "stgb-231-2" s231A2 "Nicht strafbar: die Beteiligung ist nicht vorzuwerfen" (h.exempt231 s231A2)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
/-- Der Täter versetzt einen Menschen in eine hilflose Lage und gefährdet ihn dadurch. -/
def exposure : Act := { base with intent := .yes, putHelpless := .yes, inHelpless := .no, abandoned := .no, danger := .yes, ownChild := .no, entrusted := .no, severeHarm := .no, death := .no, resultFault := .no, lesser := .no }
/-- Der Täter lässt eine hilflose Person trotz Obhut im Stich. -/
def abandon : Act := { exposure with putHelpless := .no, inHelpless := .yes, abandoned := .yes, custody := .yes, dutyToHelp := .no }
def ward : Act := { base with intent := .yes, under18 := .yes, defenceless := .no, care := .yes, household := .no, handedOver := .no, subordinate := .no, torments := .yes, brutal := .no, neglect := .no, healthDamaged := .no, dangerLife := .no, dangerDevelopment := .no, resultFault := .no, lesser := .no, aims := .yes, begun := .yes, completed := .yes }
def mutilation : Act := { base with intent := .yes, genitals := .yes, mutilates := .yes, lesser := .no }
def fatal : Act := { base with intent := .yes, harm := .yes, consent := .no, immoral := .no, death := .yes, deathLink := .yes, resultFault := .yes, lesser := .no }
def consented : Act := { base with harm := .yes, consent := .yes, immoral := .no }
def brawlAct : Act := { base with intent := .yes, participates := .yes, brawl := .yes, groupAttack := .no, death := .yes, seriousHarm226 := .no, blameless := .no }

theorem exposure_needs_a_helpless_person_a_duty_for_abandoning_danger_and_fault_for_the_graver_results :
    (exposure.abs1_221 s221A1).established ∧
    (exposure.abs1_221 s221R1).established ∧
    (({ exposure with danger := .no } : Act).abs1_221 s221A1).established == false ∧
    (({ exposure with danger := .unknown } : Act).abs1_221 s221A1).established == false ∧
    (({ exposure with intent := .no } : Act).abs1_221 s221A1).established == false ∧
    (({ exposure with putHelpless := .no } : Act).abs1_221 s221A1).established == false ∧
    (abandon.n2_221 s221N2).established ∧
    (({ abandon with custody := .no } : Act).n2_221 s221N2).established == false ∧
    (({ abandon with custody := .no, dutyToHelp := .yes } : Act).n2_221 s221N2).established ∧
    (({ abandon with inHelpless := .no } : Act).abs1_221 s221A1).established == false ∧
    (({ exposure with ownChild := .yes } : Act).abs2_221 s221A2).established ∧
    (({ exposure with entrusted := .yes } : Act).q1_221 s221A2N1).established ∧
    (exposure.abs2_221 s221A2).established == false ∧
    (({ exposure with severeHarm := .yes, resultFault := .yes } : Act).q2_221 s221A2N2).established ∧
    (({ exposure with severeHarm := .yes, resultFault := .no } : Act).q2_221 s221A2N2).established == false ∧
    (({ exposure with death := .yes, resultFault := .yes } : Act).abs3_221 s221A3).established ∧
    (({ exposure with death := .yes, resultFault := .no } : Act).abs3_221 s221A3).established == false ∧
    (({ exposure with death := .yes, resultFault := .yes, lesser := .yes } : Act).mild3_221 s221A4b).established ∧
    (({ exposure with death := .yes, resultFault := .yes, lesser := .no } : Act).mild3_221 s221A4b).established == false ∧
    (({ exposure with ownChild := .yes, lesser := .yes } : Act).mild2_221 s221A4a).established ∧
    (({ exposure with ownChild := .yes, lesser := .unknown } : Act).mild2_221 s221A4a).established == false ∧
    threeMonthsToFive.valid ∧ oneToTen.valid ∧ threeYearsUp.valid ∧ sixMonthsToFive.valid := by
  decide +kernel

theorem mistreating_wards_needs_a_protected_person_a_protective_relation_and_the_conduct :
    (ward.abs1_225 s225R1).established ∧
    (ward.n1_225 s225N1).established ∧
    (({ ward with under18 := .no, defenceless := .yes } : Act).abs1_225 s225R1).established ∧
    (({ ward with under18 := .no } : Act).abs1_225 s225R1).established == false ∧
    (({ ward with care := .no } : Act).abs1_225 s225R1).established == false ∧
    (({ ward with care := .no, subordinate := .yes } : Act).abs1_225 s225R1).established ∧
    (({ ward with care := .no, household := .yes } : Act).n2_225 s225N2).established ∧
    (({ ward with care := .no, handedOver := .yes } : Act).n3_225 s225N3).established ∧
    (({ ward with torments := .no } : Act).abs1_225 s225R1).established == false ∧
    (({ ward with torments := .no, brutal := .yes } : Act).abs1_225 s225R1).established ∧
    (({ ward with torments := .no, neglect := .yes, healthDamaged := .yes } : Act).abs1_225 s225R1).established ∧
    (({ ward with torments := .no, neglect := .yes, healthDamaged := .no } : Act).abs1_225 s225R1).established == false ∧
    (({ ward with intent := .no } : Act).abs1_225 s225R1).established == false ∧
    (({ ward with completed := .no } : Act).attempt225 s225A2).established ∧
    (ward.attempt225 s225A2).established == false ∧
    (({ ward with completed := .unknown } : Act).attempt225 s225A2).established == false ∧
    (({ ward with dangerLife := .yes, resultFault := .yes } : Act).n1_225_3 s225A3N1).established ∧
    (({ ward with dangerLife := .yes, resultFault := .no } : Act).abs3_225 s225A3).established == false ∧
    (({ ward with dangerDevelopment := .yes, resultFault := .yes } : Act).n2_225_3 s225A3N2).established ∧
    (({ ward with lesser := .yes } : Act).mild1_225 s225A4a).established ∧
    (({ ward with dangerLife := .yes, resultFault := .yes, lesser := .yes } : Act).mild3_225 s225A4b).established ∧
    sixMonthsToTen.valid ∧ oneYearUp.valid := by
  decide +kernel

theorem mutilation_and_death_resulting_need_their_elements_and_the_consent_may_not_justify :
    (mutilation.abs1_226a s226aA1).established ∧
    (({ mutilation with genitals := .no } : Act).abs1_226a s226aA1).established == false ∧
    (({ mutilation with mutilates := .unknown } : Act).abs1_226a s226aA1).established == false ∧
    (({ mutilation with intent := .no } : Act).abs1_226a s226aA1).established == false ∧
    (({ mutilation with lesser := .yes } : Act).mild_226a s226aA2).established ∧
    (mutilation.mild_226a s226aA2).established == false ∧
    (fatal.abs1_227 s227A1).established ∧
    (({ fatal with deathLink := .no } : Act).abs1_227 s227A1).established == false ∧
    (({ fatal with death := .no } : Act).abs1_227 s227A1).established == false ∧
    (({ fatal with resultFault := .no } : Act).abs1_227 s227A1).established == false ∧
    (({ fatal with consent := .yes, immoral := .no } : Act).abs1_227 s227A1).established == false ∧
    (({ fatal with consent := .yes, immoral := .yes } : Act).abs1_227 s227A1).established ∧
    (({ fatal with consent := .unknown, immoral := .unknown } : Act).abs1_227 s227A1).established == false ∧
    (({ fatal with lesser := .yes } : Act).mild_227 s227A2).established ∧
    (fatal.mild_227 s227A2).established == false ∧
    threeYearsUp.valid ∧ oneYearUp.valid := by
  decide +kernel

theorem consent_justifies_the_bodily_harm_unless_it_is_contrary_to_good_morals :
    (consented.given228 s228A).established ∧
    (consented.justified228 s228R).established ∧
    (consented.unlawful228 s228R).established == false ∧
    (({ consented with immoral := .yes } : Act).unlawful228 s228R).established ∧
    (({ consented with immoral := .yes } : Act).justified228 s228R).established == false ∧
    (({ consented with consent := .no } : Act).justified228 s228R).established == false ∧
    (({ consented with consent := .no, immoral := .yes } : Act).unlawful228 s228R).established == false ∧
    (({ consented with immoral := .unknown } : Act).justified228 s228R).established == false ∧
    (({ consented with immoral := .unknown } : Act).unlawful228 s228R).established == false ∧
    (({ consented with harm := .no } : Act).given228 s228A).established == false := by
  decide +kernel

theorem taking_part_in_a_brawl_needs_the_result_and_is_not_punished_without_reproach :
    (brawlAct.abs1_231 s231R1).established ∧
    (brawlAct.part231 s231A1a).established ∧
    (brawlAct.result231 s231A1b).established ∧
    (({ brawlAct with death := .no, seriousHarm226 := .yes } : Act).abs1_231 s231R1).established ∧
    (({ brawlAct with death := .no } : Act).abs1_231 s231R1).established == false ∧
    (({ brawlAct with death := .unknown } : Act).abs1_231 s231R1).established == false ∧
    (({ brawlAct with brawl := .no } : Act).abs1_231 s231R1).established == false ∧
    (({ brawlAct with brawl := .no, groupAttack := .yes } : Act).abs1_231 s231R1).established ∧
    (({ brawlAct with participates := .no } : Act).abs1_231 s231R1).established == false ∧
    (({ brawlAct with blameless := .yes } : Act).abs1_231 s231R1).established == false ∧
    (({ brawlAct with blameless := .yes } : Act).exempt231 s231A2).established ∧
    (({ brawlAct with blameless := .unknown } : Act).abs1_231 s231R1).established == false ∧
    (brawlAct.exempt231 s231A2).established == false ∧
    brawlRange.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, wenigstens Fahrlässigkeit hinsichtlich der schweren Folge, Schutzverhältnis, Einwilligung, Sittenwidrigkeit, Vorwerfbarkeit und minder schwerer Fall sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "221-expose" "Der Täter versetzt einen Menschen in eine hilflose Lage und setzt ihn der Lebensgefahr aus." exposure,
  demo "221-no-danger" "Es entsteht keine Gefahr des Todes oder einer schweren Gesundheitsschädigung." { exposure with danger := .no },
  demo "221-abandon" "Der Täter lässt den Hilflosen trotz seiner Obhut im Stich." abandon,
  demo "221-no-duty" "Der Täter hat den Hilflosen weder in Obhut noch eine Beistandspflicht." { abandon with custody := .no },
  demo "221-own-child" "Die Tat richtet sich gegen das eigene Kind." { exposure with ownChild := .yes },
  demo "221-serious-harm" "Das Opfer erleidet eine schwere Gesundheitsschädigung, die der Täter fahrlässig verursacht." { exposure with severeHarm := .yes, resultFault := .yes },
  demo "221-death" "Das Opfer stirbt, der Täter handelt hinsichtlich des Todes fahrlässig." { exposure with death := .yes, resultFault := .yes },
  demo "221-death-no-fault" "Das Opfer stirbt, ohne dass der Täter hinsichtlich des Todes fahrlässig handelt." { exposure with death := .yes, resultFault := .no },
  demo "221-death-mild" "Das Opfer stirbt, es liegt ein minder schwerer Fall vor." { exposure with death := .yes, resultFault := .yes, lesser := .yes },
  demo "221-child-mild" "Die Tat gegen das eigene Kind ist ein minder schwerer Fall." { exposure with ownChild := .yes, lesser := .yes },
  demo "225-torment" "Der Täter quält ein Kind, das seiner Fürsorge untersteht." ward,
  demo "225-adult" "Das Opfer ist volljährig und nicht wehrlos." { ward with under18 := .no },
  demo "225-defenceless" "Das Opfer ist wegen Krankheit wehrlos." { ward with under18 := .no, defenceless := .yes },
  demo "225-no-relation" "Es besteht kein Schutzverhältnis." { ward with care := .no },
  demo "225-subordinate" "Das Opfer ist dem Täter im Arbeitsverhältnis untergeordnet." { ward with care := .no, subordinate := .yes },
  demo "225-neglect" "Der Täter schädigt das Kind durch böswillige Vernachlässigung an der Gesundheit." { ward with torments := .no, neglect := .yes, healthDamaged := .yes },
  demo "225-no-conduct" "Der Täter quält und misshandelt nicht." { ward with torments := .no },
  demo "225-attempt" "Der Täter setzt zur Misshandlung an, sie gelingt nicht." { ward with completed := .no },
  demo "225-danger" "Der Täter bringt das Kind in Lebensgefahr, ihm ist wenigstens Fahrlässigkeit vorzuwerfen." { ward with dangerLife := .yes, resultFault := .yes },
  demo "225-danger-no-fault" "Die Lebensgefahr ist dem Täter nicht einmal als Fahrlässigkeit vorzuwerfen." { ward with dangerLife := .yes, resultFault := .no },
  demo "225-development" "Der Täter bringt das Kind in die Gefahr einer erheblichen Entwicklungsschädigung." { ward with dangerDevelopment := .yes, resultFault := .yes },
  demo "225-mild" "Die Misshandlung ist ein minder schwerer Fall." { ward with lesser := .yes },
  demo "225-household" "Das Opfer gehört dem Hausstand des Täters an." { ward with care := .no, household := .yes },
  demo "225-handed-over" "Das Opfer ist dem Täter vom Fürsorgepflichtigen überlassen worden." { ward with care := .no, handedOver := .yes },
  demo "225-danger-mild" "Gefährdung des Kindes in einem minder schweren Fall." { ward with dangerLife := .yes, resultFault := .yes, lesser := .yes },
  demo "226a-mutilation" "Der Täter verstümmelt die äußeren Genitalien einer Frau." mutilation,
  demo "226a-no-genitals" "Die Tat betrifft nicht die äußeren Genitalien." { mutilation with genitals := .no },
  demo "226a-mild" "Es liegt ein minder schwerer Fall vor." { mutilation with lesser := .yes },
  demo "227-death" "Das Opfer stirbt an den Folgen der vorsätzlichen Körperverletzung." fatal,
  demo "227-no-link" "Der Tod beruht nicht auf der Körperverletzung." { fatal with deathLink := .no },
  demo "227-no-fault" "Hinsichtlich des Todes fehlt es an Fahrlässigkeit." { fatal with resultFault := .no },
  demo "227-justified" "Das Opfer hatte wirksam eingewilligt, die Tat ist nicht sittenwidrig." { fatal with consent := .yes, immoral := .no },
  demo "227-immoral" "Das Opfer hatte eingewilligt, die Tat ist aber sittenwidrig." { fatal with consent := .yes, immoral := .yes },
  demo "227-mild" "Es liegt ein minder schwerer Fall vor." { fatal with lesser := .yes },
  demo "228-justified" "Das Opfer willigt in die Körperverletzung ein, kein Verstoß gegen die guten Sitten." consented,
  demo "228-immoral" "Das Opfer willigt ein, die Tat verstößt aber gegen die guten Sitten." { consented with immoral := .yes },
  demo "228-no-consent" "Das Opfer hat nicht eingewilligt." { consented with consent := .no },
  demo "228-open" "Ob die Tat gegen die guten Sitten verstößt, ist offen." { consented with immoral := .unknown },
  demo "231-brawl" "Der Täter beteiligt sich an einer Schlägerei, in der ein Mensch stirbt." brawlAct,
  demo "231-group-attack" "Der Täter beteiligt sich an einem von mehreren verübten Angriff." { brawlAct with brawl := .no, groupAttack := .yes },
  demo "231-serious-harm" "Durch die Schlägerei entsteht eine schwere Körperverletzung." { brawlAct with death := .no, seriousHarm226 := .yes },
  demo "231-no-result" "Durch die Schlägerei entsteht weder Tod noch schwere Körperverletzung." { brawlAct with death := .no },
  demo "231-no-brawl" "Es liegt weder Schlägerei noch Angriff mehrerer vor." { brawlAct with brawl := .no },
  demo "231-blameless" "Die Beteiligung ist dem Täter nicht vorzuwerfen." { brawlAct with blameless := .yes }
]

end Examples

def package : Package := ⟨"bodily-harm-two",
  "Aussetzung, Misshandlung von Schutzbefohlenen, Verstümmelung weiblicher Genitalien, Körperverletzung mit Todesfolge, Einwilligung und Beteiligung an einer Schlägerei nach §§ 221, 225, 226a, 227, 228, 231 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.BodilyHarmTwo
