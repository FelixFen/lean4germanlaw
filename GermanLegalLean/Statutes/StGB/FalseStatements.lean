import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.FalseStatements

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 155
abbrev s155H := "stgb.155.1.equal-to-the-oath"
abbrev s155n1 := "stgb.155.1.1.affirmation-replacing-the-oath"
abbrev s155n2 := "stgb.155.1.2.reference-to-an-earlier-oath-or-affirmation"
-- § 157
abbrev s157Z := "stgb.157.1.1.witness-or-expert-guilty-of-perjury-or-false-unsworn-testimony"
abbrev s157M := "stgb.157.1.1.mitigation-at-the-courts-discretion"
abbrev s157W := "stgb.157.1.1.waiver-of-punishment-for-unsworn-testimony"
abbrev s157P := "stgb.157.1.1.purpose-of-averting-danger-from-a-relative-or-oneself"
abbrev s157A2 := "stgb.157.2.1.mitigation-or-waiver-for-a-person-not-yet-of-oath-age"
-- § 158
abbrev s158H := "stgb.158.1.1.mitigation-or-waiver-for-timely-correction"
abbrev s158R := "stgb.158.1.1.false-statement-corrected-in-time"
abbrev s158L := "stgb.158.2.1.correction-is-late"
abbrev s158a := "stgb.158.2.1.correction-can-no-longer-be-used-in-the-decision"
abbrev s158b := "stgb.158.2.1.disadvantage-to-another-from-the-act"
abbrev s158c := "stgb.158.2.1.report-or-investigation-already-against-the-offender"
abbrev s158p1 := "stgb.158.3.1.correction-at-the-body-addressed-or-reviewing"
abbrev s158p2 := "stgb.158.3.1.correction-at-a-court-prosecutor-or-police"
-- § 159
abbrev s159A := "stgb.159.1.attempted-instigation-to-false-unsworn-testimony"
abbrev s159B := "stgb.159.1.attempted-instigation-to-false-affirmation-in-lieu-of-oath"
abbrev s159C := "stgb.159.1.punishment-as-attempt-under-section-30"
abbrev s159D := "stgb.159.1.withdrawal-under-section-31"
-- § 160
abbrev s160A := "stgb.160.1.1.inducing-a-false-oath"
abbrev s160TA := "stgb.160.1.1.punishment-for-inducing-a-false-oath"
abbrev s160B := "stgb.160.1.1.inducing-a-false-affirmation-or-false-unsworn-testimony"
abbrev s160TB := "stgb.160.1.1.punishment-for-inducing-a-false-affirmation-or-testimony"
abbrev s160A2 := "stgb.160.2.1.attempt-is-punishable"
-- § 162
abbrev s162A1 := "stgb.162.1.1.sections-153-to-161-apply-before-international-courts"
abbrev s162A2 := "stgb.162.2.1.sections-153-and-157-to-160-apply-before-investigation-committees"
abbrev s162A2L := "stgb.162.2.1.committee-extension-limited-to-unsworn-testimony"
-- § 164
abbrev s164V := "stgb.164.1.1.statement-to-an-authority-official-superior-or-publicly"
abbrev s164W := "stgb.164.1.1.knowing-the-accusation-is-false"
abbrev s164C := "stgb.164.1.1.suspecting-another-of-an-unlawful-act-or-breach-of-duty"
abbrev s164D := "stgb.164.1.1.intent-to-bring-about-official-proceedings"
abbrev s164T := "stgb.164.1.1.punishment-for-false-suspicion"
abbrev s164A2a := "stgb.164.2.1.other-factual-assertion-with-the-same-intent"
abbrev s164A2b := "stgb.164.2.1.assertion-suitable-to-bring-about-proceedings"
abbrev s164A2T := "stgb.164.2.1.same-punishment-for-the-assertion"
abbrev s164A3T := "stgb.164.3.1.punishment-for-false-suspicion-to-obtain-leniency"
abbrev s164A3Z := "stgb.164.3.1.purpose-of-obtaining-mitigation-or-waiver"
abbrev s164A3M := "stgb.164.3.2.less-serious-case-of-false-suspicion-to-obtain-leniency"
-- § 165
abbrev s165A := "stgb.165.1.1.offence-under-section-164-committed-publicly-and-punished"
abbrev s165B := "stgb.165.1.1.publication-of-the-conviction-on-application-of-the-injured"
abbrev s165C := "stgb.165.1.2.right-to-apply-passes-to-relatives"

def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

/-- Strafrahmen der Grundtaten, auf die §§ 157 bis 159 verweisen (§§ 153, 154, 156). -/
def unsworn153 : Range := span 3 60
def perjury154 : Range := span 12 180
def affirmation156 : Range := upTo 36
def oathRange160 : Range := upTo 24
def otherRange160 : Range := { maxMonths := 6, fineMaxRates := some 180 }

structure Act where
  actor : String
  /-- Strafrahmen der Grundtat für §§ 157 und 158 (Eingabe). -/
  range : Range := unsworn153
  intent : Evidence := .unknown
  beginsDirectly : Evidence := .unknown
  -- § 155
  affirmsInstead : Evidence := .unknown
  citesEarlier : Evidence := .unknown
  -- § 157
  witnessOrExpert : Evidence := .unknown
  guiltyPerjury : Evidence := .unknown
  guiltyUnsworn : Evidence := .unknown
  aversion : Evidence := .unknown
  notYetOfAge : Evidence := .unknown
  falseUnsworn : Evidence := .unknown
  -- § 158
  offenceOfOath : Evidence := .unknown
  corrects : Evidence := .unknown
  unusable : Evidence := .unknown
  harm : Evidence := .unknown
  reported : Evidence := .unknown
  atAuthority : Evidence := .unknown
  atCourt : Evidence := .unknown
  -- § 159
  tries : Evidence := .unknown
  instFails : Evidence := .unknown
  target153 : Evidence := .unknown
  target156 : Evidence := .unknown
  givesUp : Evidence := .unknown
  failsWithout : Evidence := .unknown
  earnest : Evidence := .unknown
  -- § 160
  induces : Evidence := .unknown
  otherFalse : Evidence := .unknown
  otherNoIntent : Evidence := .unknown
  targetOath : Evidence := .unknown
  targetOther : Evidence := .unknown
  -- § 162
  intlCourt : Evidence := .unknown
  committee : Evidence := .unknown
  unsworn : Evidence := .unknown
  falseStatement : Evidence := .unknown
  -- § 164
  suspects : Evidence := .unknown
  authority : Evidence := .unknown
  official : Evidence := .unknown
  military : Evidence := .unknown
  inPublic : Evidence := .unknown
  knowing : Evidence := .unknown
  accusesAct : Evidence := .unknown
  accusesDuty : Evidence := .unknown
  aimsProceeding : Evidence := .unknown
  asserts : Evidence := .unknown
  suitable : Evidence := .unknown
  forLeniency : Evidence := .unknown
  lessSevere : Evidence := .unknown
  -- § 165
  spreads : Evidence := .unknown
  convicted : Evidence := .unknown
  injuredApplies : Evidence := .unknown
  injuredDied : Evidence := .unknown
  relativeApplies : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

-- § 155
def Act.n1155 (h : Act) (s : String) : Guard := f "Bekräftigung, die den Eid ersetzt" h.affirmsInstead s
def Act.n2155 (h : Act) (s : String) : Guard :=
  f "Berufung auf einen früheren Eid oder auf eine frühere Bekräftigung" h.citesEarlier s
def Act.equal155 (h : Act) (s : String) : Guard := .any [h.n1155 s, h.n2155 s]

-- § 157
def Act.guilty157 (h : Act) (s : String) : Guard := .all [
  f "Zeuge oder Sachverständiger" h.witnessOrExpert s,
  .any [f "Meineid begangen" h.guiltyPerjury s, f "Falsche uneidliche Aussage begangen" h.guiltyUnsworn s]]
def Act.purpose157 (h : Act) (s : String) : Guard :=
  f "Die Unwahrheit gesagt, um von einem Angehörigen oder von sich selbst die Gefahr abzuwenden, bestraft oder einer freiheitsentziehenden Maßregel unterworfen zu werden" h.aversion s
def Act.relief157 (h : Act) (s : String) : Guard := .all [h.guilty157 s, h.purpose157 s]
def Act.waiver157 (h : Act) (s : String) : Guard := .all [
  f "Zeuge oder Sachverständiger" h.witnessOrExpert s,
  f "Falsche uneidliche Aussage begangen" h.guiltyUnsworn s, h.purpose157 s]
def Act.child157 (h : Act) (s : String) : Guard := .all [
  f "Noch nicht Eidesmündiger" h.notYetOfAge s, f "Hat uneidlich falsch ausgesagt" h.falseUnsworn s]

-- § 158
def Act.late158 (h : Act) (s : String) : Guard := .any [
  f "Die Berichtigung kann bei der Entscheidung nicht mehr verwertet werden" h.unusable s,
  f "Aus der Tat ist einem anderen ein Nachteil entstanden" h.harm s,
  f "Gegen den Täter ist schon Anzeige erstattet oder eine Untersuchung eingeleitet worden" h.reported s]
def Act.place158 (h : Act) (s : String) : Guard := .any [
  f "Berichtigung bei der Stelle, der die falsche Angabe gemacht worden ist oder die sie im Verfahren zu prüfen hat" h.atAuthority s,
  f "Berichtigung bei einem Gericht, einem Staatsanwalt oder einer Polizeibehörde" h.atCourt s]
def Act.timely158 (h : Act) (s : String) : Guard :=
  .all [f "Der Täter berichtigt die falsche Angabe" h.corrects s, .neg (h.late158 s)]
def Act.relief158 (h : Act) (s : String) : Guard := .all [
  f "Meineid, falsche Versicherung an Eides Statt oder falsche uneidliche Aussage begangen" h.offenceOfOath s,
  h.timely158 s, h.place158 s]

-- § 159
def Act.attempt159 (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s,
  f "Versucht, einen anderen zu der falschen Aussage zu bestimmen (unmittelbares Ansetzen)" h.tries s,
  f "Die Anstiftung gelingt nicht" h.instFails s]
def Act.inst153 (h : Act) (s : String) : Guard :=
  .all [h.attempt159 s, f "Ziel ist eine falsche uneidliche Aussage (§ 153)" h.target153 s]
def Act.inst156 (h : Act) (s : String) : Guard :=
  .all [h.attempt159 s, f "Ziel ist eine falsche Versicherung an Eides Statt (§ 156)" h.target156 s]
def Act.inst159 (h : Act) (s : String) : Guard := .any [h.inst153 s, h.inst156 s]
def Act.range159 (h : Act) : Range :=
  Mitigation.mandatory (if h.target156 == .yes then affirmation156 else unsworn153)
def Act.exempt159 (h : Act) (s : String) : Guard := .all [h.inst159 s, .any [
  f "Gibt den Versuch, den anderen zu bestimmen, freiwillig auf" h.givesUp s,
  .all [f "Die Tat unterbleibt ohne sein Zutun oder wird unabhängig von seinem früheren Tatbeitrag begangen" h.failsWithout s,
    f "Freiwilliges und ernsthaftes Bemühen, die Tat zu verhindern" h.earnest s]]]

-- § 160
def Act.verleiten (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s,
  f "Verleitet einen anderen" h.induces s,
  f "Der andere leistet die falsche Angabe tatsächlich ab" h.otherFalse s,
  f "Der andere handelt ohne Vorsatz (sonst Anstiftung)" h.otherNoIntent s]
def Act.oath160 (h : Act) (s : String) : Guard :=
  .all [h.verleiten s, f "Ableistung eines falschen Eides" h.targetOath s]
def Act.other160 (h : Act) (s : String) : Guard :=
  .all [h.verleiten s,
    f "Ableistung einer falschen Versicherung an Eides Statt oder einer falschen uneidlichen Aussage" h.targetOther s]
def Act.attempt160 (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s, f "Setzt unmittelbar zum Verleiten an" h.beginsDirectly s,
  .any [f "Ziel ist ein falscher Eid" h.targetOath s,
    f "Ziel ist eine falsche Versicherung an Eides Statt oder eine falsche uneidliche Aussage" h.targetOther s]]

-- § 162
def Act.court162 (h : Act) (s : String) : Guard := .all [
  f "Falsche Angabe" h.falseStatement s,
  f "Verfahren vor einem internationalen Gericht, durch einen für die Bundesrepublik verbindlichen Rechtsakt errichtet" h.intlCourt s]
def Act.committee162 (h : Act) (s : String) : Guard := .all [
  f "Falsche Angabe" h.falseStatement s,
  f "Untersuchungsausschuss eines Gesetzgebungsorgans des Bundes oder eines Landes" h.committee s,
  f "Die Angabe ist eine uneidliche Aussage" h.unsworn s]
def Act.unswornOnly162 (h : Act) (s : String) : Guard :=
  f "Die Angabe ist eine uneidliche Aussage" h.unsworn s

-- § 164
def Act.venue164 (h : Act) (s : String) : Guard := .any [
  f "Behörde" h.authority s,
  f "Zur Entgegennahme von Anzeigen zuständiger Amtsträger" h.official s,
  f "Zur Entgegennahme von Anzeigen zuständiger militärischer Vorgesetzter" h.military s,
  f "Öffentlich" h.inPublic s]
def Act.knowing164 (h : Act) (s : String) : Guard := f "Handelt wider besseres Wissen" h.knowing s
def Act.content164 (h : Act) (s : String) : Guard := .all [
  f "Verdächtigt einen anderen" h.suspects s,
  .any [f "Einer rechtswidrigen Tat" h.accusesAct s, f "Der Verletzung einer Dienstpflicht" h.accusesDuty s]]
def Act.aim164 (h : Act) (s : String) : Guard :=
  f "In der Absicht, ein behördliches Verfahren oder andere behördliche Maßnahmen gegen ihn herbeizuführen oder fortdauern zu lassen" h.aimsProceeding s
def Act.abs1_164 (h : Act) (s : String) : Guard :=
  .all [h.venue164 s, h.knowing164 s, h.content164 s, h.aim164 s]
def Act.assert164 (h : Act) (s : String) : Guard := .all [
  h.venue164 s, h.knowing164 s, h.aim164 s,
  f "Stellt über einen anderen eine sonstige Behauptung tatsächlicher Art auf" h.asserts s]
def Act.suitable164 (h : Act) (s : String) : Guard :=
  f "Die Behauptung ist geeignet, ein behördliches Verfahren oder andere behördliche Maßnahmen herbeizuführen oder fortdauern zu lassen" h.suitable s
def Act.abs2_164 (h : Act) (s : String) : Guard := .all [h.assert164 s, h.suitable164 s]
def Act.off164 (h : Act) (s : String) : Guard := .any [h.abs1_164 s, h.abs2_164 s]
def Act.purpose164 (h : Act) (s : String) : Guard :=
  f "Um eine Strafmilderung oder ein Absehen von Strafe nach § 46b, § 31 BtMG, § 4a AntiDopG, § 35 KCanG oder § 26 MedCanG zu erlangen" h.forLeniency s
def Act.abs3_164 (h : Act) (s : String) : Guard := .all [h.off164 s, h.purpose164 s]
def Act.minor164 (h : Act) (s : String) : Guard :=
  .all [h.abs3_164 s, f "Minder schwerer Fall" h.lessSevere s]

-- § 165
def Act.off165 (h : Act) (s : String) : Guard := .all [h.off164 s,
  .any [f "Öffentlich begangen" h.inPublic s, f "Durch Verbreiten eines Inhalts begangen" h.spreads s],
  f "Wegen der Tat wird auf Strafe erkannt" h.convicted s]
def Act.right165 (h : Act) (s : String) : Guard := .all [
  f "Der Verletzte ist gestorben" h.injuredDied s,
  f "Antrag eines in § 77 Abs. 2 bezeichneten Angehörigen" h.relativeApplies s]
def Act.order165 (h : Act) (s : String) : Guard := .all [h.off165 s,
  .any [f "Antrag des Verletzten" h.injuredApplies s, h.right165 s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let kann := fun (name : String) (r : Range) (waiver : Bool) =>
    s!"{name}: {(Mitigation.discretionary r).text}" ++ (if waiver then " oder Absehen von Strafe" else "")
  [b "stgb-155-h" s155H "Dem Eid gleichgestellt" (h.equal155 s155H),
   b "stgb-155-1" s155n1 "Die den Eid ersetzende Bekräftigung steht dem Eid gleich" (h.n1155 s155n1),
   b "stgb-155-2" s155n2 "Die Berufung auf einen früheren Eid oder eine frühere Bekräftigung steht dem Eid gleich" (h.n2155 s155n2),
   b "stgb-157-z" s157Z "Zeuge oder Sachverständiger hat sich eines Meineids oder einer falschen uneidlichen Aussage schuldig gemacht" (h.guilty157 s157Z),
   b "stgb-157-m" s157M (kann "Milderung nach Ermessen möglich" h.range false) (h.relief157 s157M),
   b "stgb-157-w" s157W (kann "Milderung oder Absehen von Strafe möglich" h.range true) (h.waiver157 s157W),
   b "stgb-157-p" s157P "Zweck, von einem Angehörigen oder von sich selbst Strafe oder Maßregel abzuwenden" (h.purpose157 s157P),
   b "stgb-157-2" s157A2 (kann "Milderung oder Absehen von Strafe möglich (noch nicht Eidesmündiger)" unsworn153 true) (h.child157 s157A2),
   b "stgb-158-h" s158H (kann "Milderung oder Absehen von Strafe möglich" h.range true) (h.relief158 s158H),
   b "stgb-158-r" s158R "Falsche Angabe rechtzeitig berichtigt" (h.timely158 s158R),
   b "stgb-158-2" s158L "Die Berichtigung ist verspätet" (.all [f "Der Täter berichtigt die falsche Angabe" h.corrects s158L, h.late158 s158L]),
   b "stgb-158-2a" s158a "Berichtigung bei der Entscheidung nicht mehr verwertbar" (f "Die Berichtigung kann bei der Entscheidung nicht mehr verwertet werden" h.unusable s158a),
   b "stgb-158-2b" s158b "Aus der Tat ist einem anderen ein Nachteil entstanden" (f "Aus der Tat ist einem anderen ein Nachteil entstanden" h.harm s158b),
   b "stgb-158-2c" s158c "Gegen den Täter ist schon Anzeige erstattet oder eine Untersuchung eingeleitet worden" (f "Gegen den Täter ist schon Anzeige erstattet oder eine Untersuchung eingeleitet worden" h.reported s158c),
   b "stgb-158-3a" s158p1 "Berichtigung bei der empfangenden oder prüfenden Stelle" (f "Berichtigung bei der Stelle, der die falsche Angabe gemacht worden ist oder die sie im Verfahren zu prüfen hat" h.atAuthority s158p1),
   b "stgb-158-3b" s158p2 "Berichtigung bei Gericht, Staatsanwalt oder Polizeibehörde" (f "Berichtigung bei einem Gericht, einem Staatsanwalt oder einer Polizeibehörde" h.atCourt s158p2),
   b "stgb-159-a" s159A "Versuch der Anstiftung zu einer falschen uneidlichen Aussage" (h.inst153 s159A),
   b "stgb-159-b" s159B "Versuch der Anstiftung zu einer falschen Versicherung an Eides Statt" (h.inst156 s159B),
   b "stgb-159-c" s159C s!"Strafbar nach § 30 Abs. 1, Strafe nach § 49 Abs. 1 gemildert: {h.range159.text}" (h.inst159 s159C),
   b "stgb-159-d" s159D "Straflos nach § 31 Abs. 1 Nr. 1 und Abs. 2 (Rücktritt)" (h.exempt159 s159D),
   b "stgb-160-a" s160A "Verleiten zur Ableistung eines falschen Eides" (h.oath160 s160A),
   b "stgb-160-ta" s160TA (t "Verleiten zum falschen Eid" oathRange160) (h.oath160 s160TA),
   b "stgb-160-b" s160B "Verleiten zu einer falschen Versicherung an Eides Statt oder falschen uneidlichen Aussage" (h.other160 s160B),
   b "stgb-160-tb" s160TB (t "Verleiten zur falschen Versicherung an Eides Statt oder Aussage" otherRange160) (h.other160 s160TB),
   b "stgb-160-2" s160A2 "Versuch des Verleitens ist strafbar" (h.attempt160 s160A2),
   b "stgb-162-1" s162A1 "§§ 153 bis 161 anwendbar auf falsche Angaben vor einem internationalen Gericht" (h.court162 s162A1),
   b "stgb-162-2" s162A2 "§§ 153 und 157 bis 160 anwendbar auf falsche uneidliche Aussagen vor einem Untersuchungsausschuss" (h.committee162 s162A2),
   b "stgb-162-2l" s162A2L "Die Erstreckung auf Untersuchungsausschüsse gilt nur für uneidliche Aussagen" (h.unswornOnly162 s162A2L),
   b "stgb-164-v" s164V "Verdächtigung bei Behörde, zuständigem Amtsträger, militärischem Vorgesetzten oder öffentlich" (h.venue164 s164V),
   b "stgb-164-w" s164W "Wider besseres Wissen" (h.knowing164 s164W),
   b "stgb-164-c" s164C "Verdächtigung einer rechtswidrigen Tat oder Dienstpflichtverletzung" (h.content164 s164C),
   b "stgb-164-d" s164D "Absicht, ein behördliches Verfahren herbeizuführen oder fortdauern zu lassen" (h.aim164 s164D),
   b "stgb-164-t" s164T (t "Falsche Verdächtigung" (upTo 60)) (h.abs1_164 s164T),
   b "stgb-164-2a" s164A2a "Sonstige Behauptung tatsächlicher Art in gleicher Absicht" (h.assert164 s164A2a),
   b "stgb-164-2b" s164A2b "Behauptung zur Einleitung eines Verfahrens geeignet" (h.suitable164 s164A2b),
   b "stgb-164-2t" s164A2T (t "Falsche Verdächtigung durch Behauptung" (upTo 60)) (h.abs2_164 s164A2T),
   b "stgb-164-3t" s164A3T (t "Falsche Verdächtigung, um Strafmilderung zu erlangen" (span 6 120)) (h.abs3_164 s164A3T),
   b "stgb-164-3z" s164A3Z "Zweck der Strafmilderung oder des Absehens von Strafe" (h.purpose164 s164A3Z),
   b "stgb-164-3m" s164A3M (t "Minder schwerer Fall" (span 3 60)) (h.minor164 s164A3M),
   b "stgb-165-a" s165A "Tat nach § 164 öffentlich oder durch Verbreiten begangen und auf Strafe erkannt" (h.off165 s165A),
   b "stgb-165-b" s165B "Öffentliche Bekanntmachung der Verurteilung auf Verlangen ist anzuordnen" (h.order165 s165B),
   b "stgb-165-c" s165C "Das Antragsrecht geht auf die Angehörigen über" (h.right165 s165C)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def affirmation : Act := { base with affirmsInstead := .yes }
def earlierOath : Act := { base with citesEarlier := .yes }
def notstand : Act := { base with witnessOrExpert := .yes, guiltyUnsworn := .yes, aversion := .yes }
def notstandPerjury : Act :=
  { notstand with guiltyUnsworn := .no, guiltyPerjury := .yes, range := perjury154 }
def child : Act := { base with notYetOfAge := .yes, falseUnsworn := .yes }
def correction : Act := { base with offenceOfOath := .yes, corrects := .yes, unusable := .no, harm := .no,
                                    reported := .no, atAuthority := .yes }
def inst : Act := { base with intent := .yes, tries := .yes, instFails := .yes, target153 := .yes }
def instAffirm : Act := { inst with target153 := .no, target156 := .yes }
def lure : Act := { base with intent := .yes, induces := .yes, otherFalse := .yes, otherNoIntent := .yes, targetOath := .yes }
def internationalCourt : Act := { base with falseStatement := .yes, intlCourt := .yes }
def inquiry : Act := { base with falseStatement := .yes, committee := .yes, unsworn := .yes }
def accusation : Act := { base with suspects := .yes, official := .yes, knowing := .yes, accusesAct := .yes, aimsProceeding := .yes }
def assertion : Act := { base with official := .yes, knowing := .yes, aimsProceeding := .yes, asserts := .yes, suitable := .yes }
def leniency : Act := { accusation with forLeniency := .yes }
def published : Act := { accusation with inPublic := .yes, convicted := .yes, injuredApplies := .yes }

theorem oath_equivalents_and_international_bodies_extend_the_offences :
    (affirmation.equal155 s155H).established ∧
    (earlierOath.equal155 s155H).established ∧
    (affirmation.n1155 s155n1).established ∧
    (({ base with affirmsInstead := .no, citesEarlier := .no } : Act).equal155 s155H).established == false ∧
    (base.equal155 s155H).established == false ∧
    (internationalCourt.court162 s162A1).established ∧
    (({ internationalCourt with intlCourt := .no } : Act).court162 s162A1).established == false ∧
    (({ internationalCourt with falseStatement := .no } : Act).court162 s162A1).established == false ∧
    (inquiry.committee162 s162A2).established ∧
    (({ inquiry with unsworn := .no } : Act).committee162 s162A2).established == false ∧
    (({ inquiry with committee := .no } : Act).committee162 s162A2).established == false ∧
    (({ inquiry with unsworn := .no } : Act).unswornOnly162 s162A2L).established == false := by
  decide +kernel

theorem necessity_defence_needs_witness_guilt_and_purpose_and_waiver_only_for_unsworn_testimony :
    (notstand.relief157 s157M).established ∧
    (notstand.waiver157 s157W).established ∧
    (notstandPerjury.relief157 s157M).established ∧
    (notstandPerjury.waiver157 s157W).established == false ∧
    (({ notstand with aversion := .no } : Act).relief157 s157M).established == false ∧
    (({ notstand with aversion := .unknown } : Act).relief157 s157M).established == false ∧
    (({ notstand with witnessOrExpert := .no } : Act).relief157 s157M).established == false ∧
    (({ notstand with guiltyUnsworn := .no } : Act).relief157 s157M).established == false ∧
    (child.child157 s157A2).established ∧
    (({ child with notYetOfAge := .no } : Act).child157 s157A2).established == false ∧
    (({ child with falseUnsworn := .no } : Act).child157 s157A2).established == false := by
  decide +kernel

theorem correction_is_timely_only_when_none_of_the_three_lateness_grounds_applies_and_made_at_a_proper_place :
    (correction.timely158 s158R).established ∧
    (correction.relief158 s158H).established ∧
    (({ correction with unusable := .yes } : Act).timely158 s158R).established == false ∧
    (({ correction with harm := .yes } : Act).timely158 s158R).established == false ∧
    (({ correction with reported := .yes } : Act).timely158 s158R).established == false ∧
    (({ correction with reported := .unknown } : Act).timely158 s158R).established == false ∧
    (({ correction with corrects := .no } : Act).timely158 s158R).established == false ∧
    (({ correction with atAuthority := .no, atCourt := .yes } : Act).relief158 s158H).established ∧
    (({ correction with atAuthority := .no, atCourt := .no } : Act).relief158 s158H).established == false ∧
    (({ correction with offenceOfOath := .no } : Act).relief158 s158H).established == false ∧
    (({ correction with harm := .yes } : Act).relief158 s158H).established == false ∧
    (({ correction with harm := .yes } : Act).late158 s158L).established ∧
    (correction.late158 s158L).established == false := by
  decide +kernel

theorem attempted_instigation_and_inducement_need_intent_start_and_a_failed_or_innocent_other :
    (inst.inst159 s159C).established ∧
    (instAffirm.inst156 s159B).established ∧
    (instAffirm.range159 == Mitigation.mandatory affirmation156) ∧
    (({ inst with intent := .no } : Act).inst159 s159C).established == false ∧
    (({ inst with tries := .no } : Act).inst159 s159C).established == false ∧
    (({ inst with instFails := .no } : Act).inst159 s159C).established == false ∧
    (({ inst with target153 := .no } : Act).inst159 s159C).established == false ∧
    (({ inst with givesUp := .yes } : Act).exempt159 s159D).established ∧
    (({ inst with failsWithout := .yes, earnest := .yes } : Act).exempt159 s159D).established ∧
    (({ inst with failsWithout := .yes, earnest := .no } : Act).exempt159 s159D).established == false ∧
    (inst.exempt159 s159D).established == false ∧
    (lure.oath160 s160A).established ∧
    (({ lure with targetOath := .no, targetOther := .yes } : Act).other160 s160B).established ∧
    (({ lure with otherNoIntent := .no } : Act).oath160 s160A).established == false ∧
    (({ lure with otherFalse := .no } : Act).oath160 s160A).established == false ∧
    (({ lure with intent := .no } : Act).oath160 s160A).established == false ∧
    (({ lure with otherFalse := .no, beginsDirectly := .yes } : Act).attempt160 s160A2).established ∧
    (({ lure with otherFalse := .no, beginsDirectly := .no } : Act).attempt160 s160A2).established == false := by
  decide +kernel

theorem false_suspicion_needs_venue_knowledge_accusation_and_intent_and_publication_needs_conviction :
    (accusation.abs1_164 s164T).established ∧
    (({ accusation with official := .no, inPublic := .yes } : Act).abs1_164 s164T).established ∧
    (({ accusation with accusesAct := .no, accusesDuty := .yes } : Act).abs1_164 s164T).established ∧
    (({ accusation with official := .no } : Act).abs1_164 s164T).established == false ∧
    (({ accusation with knowing := .no } : Act).abs1_164 s164T).established == false ∧
    (({ accusation with knowing := .unknown } : Act).abs1_164 s164T).established == false ∧
    (({ accusation with suspects := .no } : Act).abs1_164 s164T).established == false ∧
    (({ accusation with accusesAct := .no } : Act).abs1_164 s164T).established == false ∧
    (({ accusation with aimsProceeding := .no } : Act).abs1_164 s164T).established == false ∧
    (assertion.abs2_164 s164A2T).established ∧
    (({ assertion with suitable := .no } : Act).abs2_164 s164A2T).established == false ∧
    (({ assertion with asserts := .no } : Act).abs2_164 s164A2T).established == false ∧
    (leniency.abs3_164 s164A3T).established ∧
    (({ accusation with forLeniency := .no } : Act).abs3_164 s164A3T).established == false ∧
    (({ leniency with lessSevere := .yes } : Act).minor164 s164A3M).established ∧
    (leniency.minor164 s164A3M).established == false ∧
    (published.order165 s165B).established ∧
    (({ published with inPublic := .no, spreads := .yes } : Act).order165 s165B).established ∧
    (({ published with injuredApplies := .no, injuredDied := .yes, relativeApplies := .yes } : Act).order165 s165B).established ∧
    (({ published with injuredApplies := .no, injuredDied := .yes, relativeApplies := .no } : Act).order165 s165B).established == false ∧
    (({ published with injuredApplies := .no } : Act).order165 s165B).established == false ∧
    (({ published with convicted := .no } : Act).off165 s165A).established == false ∧
    (({ published with inPublic := .no, spreads := .no } : Act).off165 s165A).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Zuständige Stelle, Vorsatz, Falschheit der Angabe, Schuld an der Grundtat, Zweck der Aussage, Zeitpunkt, Ort und Wirkung der Berichtigung, Gelingen oder Scheitern der Anstiftung, Rücktritt, Art des Verfahrens, Wissentlichkeit, Absicht, Eignung der Behauptung, Verurteilung und Antrag des Verletzten sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "155-affirmation" "Der Zeuge bekräftigt, statt zu schwören." affirmation,
  demo "155-earlier-oath" "Der Zeuge beruft sich auf seinen früheren Eid." earlierOath,
  demo "155-neither" "Der Zeuge schwört weder, bekräftigt noch beruft er sich auf einen früheren Eid." { base with affirmsInstead := .no, citesEarlier := .no },
  demo "157-relative" "Der Zeuge sagt uneidlich falsch aus, um einen Angehörigen vor Strafe zu bewahren." notstand,
  demo "157-perjury" "Der Zeuge begeht einen Meineid, um sich selbst zu schützen." notstandPerjury,
  demo "157-no-purpose" "Der Zeuge lügt aus anderem Grund." { notstand with aversion := .no },
  demo "157-not-witness" "Der Täter ist weder Zeuge noch Sachverständiger." { notstand with witnessOrExpert := .no },
  demo "157-child" "Ein noch nicht Eidesmündiger sagt uneidlich falsch aus." child,
  demo "157-adult" "Der Täter ist bereits eidesmündig." { child with notYetOfAge := .no },
  demo "158-timely" "Der Täter berichtigt die falsche Angabe bei der Stelle, der er sie gemacht hat." correction,
  demo "158-unusable" "Die Berichtigung kann in der Entscheidung nicht mehr verwertet werden." { correction with unusable := .yes },
  demo "158-harm" "Aus der Tat ist einem anderen ein Nachteil entstanden." { correction with harm := .yes },
  demo "158-reported" "Gegen den Täter ist schon Anzeige erstattet worden." { correction with reported := .yes },
  demo "158-police" "Der Täter berichtigt bei der Polizei." { correction with atAuthority := .no, atCourt := .yes },
  demo "158-wrong-place" "Der Täter berichtigt gegenüber einem Privaten." { correction with atAuthority := .no, atCourt := .no },
  demo "158-no-correction" "Der Täter berichtigt nicht." { correction with corrects := .no },
  demo "158-no-offence" "Es liegt kein Meineid, keine falsche Versicherung und keine falsche uneidliche Aussage vor." { correction with offenceOfOath := .no },
  demo "158-open" "Ob schon eine Anzeige erstattet wurde, ist ungeklärt." { correction with reported := .unknown },
  demo "159-153" "Der Täter versucht erfolglos, einen Zeugen zur falschen uneidlichen Aussage zu bestimmen." inst,
  demo "159-156" "Der Täter versucht erfolglos, zur falschen Versicherung an Eides Statt zu bestimmen." instAffirm,
  demo "159-no-intent" "Der Täter handelt nicht vorsätzlich." { inst with intent := .no },
  demo "159-no-start" "Der Täter setzt nicht unmittelbar an." { inst with tries := .no },
  demo "159-succeeded" "Die Anstiftung gelingt." { inst with instFails := .no },
  demo "159-other-offence" "Das Ziel ist weder § 153 noch § 156." { inst with target153 := .no },
  demo "159-withdrawn" "Der Täter gibt den Versuch freiwillig auf." { inst with givesUp := .yes },
  demo "159-prevented" "Die Tat unterbleibt ohne sein Zutun; er bemüht sich ernsthaft." { inst with failsWithout := .yes, earnest := .yes },
  demo "159-no-effort" "Die Tat unterbleibt ohne sein Zutun; er bemüht sich nicht." { inst with failsWithout := .yes, earnest := .no },
  demo "160-oath" "Der Täter verleitet einen gutgläubigen Zeugen zu einem falschen Eid." lure,
  demo "160-affirmation" "Der Täter verleitet zur falschen Versicherung an Eides Statt." { lure with targetOath := .no, targetOther := .yes },
  demo "160-instigation" "Der andere handelt vorsätzlich; das ist Anstiftung." { lure with otherNoIntent := .no },
  demo "160-no-intent" "Der Täter handelt nicht vorsätzlich." { lure with intent := .no },
  demo "160-not-done" "Der andere leistet den Eid nicht." { lure with otherFalse := .no },
  demo "160-attempt" "Der Täter setzt zum Verleiten an; der Eid wird nicht geleistet." { lure with otherFalse := .no, beginsDirectly := .yes },
  demo "160-no-attempt" "Der Täter setzt nicht unmittelbar an." { lure with otherFalse := .no, beginsDirectly := .no },
  demo "162-court" "Falsche Angabe vor einem internationalen Gericht." internationalCourt,
  demo "162-committee" "Falsche uneidliche Aussage vor einem Untersuchungsausschuss." inquiry,
  demo "162-committee-sworn" "Vor dem Untersuchungsausschuss wird beeidet." { inquiry with unsworn := .no },
  demo "162-national" "Das Gericht ist kein internationales Gericht." { internationalCourt with intlCourt := .no },
  demo "162-no-lie" "Die Angabe ist nicht falsch." { internationalCourt with falseStatement := .no },
  demo "164-report" "Der Täter zeigt einen anderen bei der Polizei wider besseres Wissen einer Straftat an." accusation,
  demo "164-public" "Der Täter erhebt die falsche Beschuldigung öffentlich." { accusation with official := .no, inPublic := .yes },
  demo "164-duty" "Der Täter beschuldigt einen Beamten einer Dienstpflichtverletzung." { accusation with accusesAct := .no, accusesDuty := .yes },
  demo "164-honest" "Der Täter hält die Beschuldigung für wahr." { accusation with knowing := .no },
  demo "164-no-venue" "Der Täter äußert sich nur privat." { accusation with official := .no, authority := .no, military := .no, inPublic := .no },
  demo "164-no-aim" "Der Täter will kein Verfahren herbeiführen." { accusation with aimsProceeding := .no },
  demo "164-no-accusation" "Der Täter beschuldigt weder einer Tat noch einer Dienstpflichtverletzung." { accusation with accusesAct := .no, accusesDuty := .no },
  demo "164-no-suspect" "Es wird kein anderer verdächtigt." { accusation with suspects := .no },
  demo "164-2-assertion" "Der Täter stellt wider besseres Wissen eine geeignete Behauptung auf." assertion,
  demo "164-2-unsuitable" "Die Behauptung ist nicht geeignet, ein Verfahren herbeizuführen." { assertion with suitable := .no },
  demo "164-2-open" "Die Eignung der Behauptung ist offen." { assertion with suitable := .unknown },
  demo "164-3-leniency" "Der Täter beschuldigt einen anderen, um eine Strafmilderung nach § 46b zu erlangen." leniency,
  demo "164-3-less-severe" "Minder schwerer Fall der falschen Verdächtigung zur Strafmilderung." { leniency with lessSevere := .yes },
  demo "164-3-no-purpose" "Der Täter will keine Strafmilderung erlangen." { accusation with forLeniency := .no },
  demo "165-public" "Der Täter wird wegen öffentlicher falscher Verdächtigung verurteilt; der Verletzte beantragt die Bekanntmachung." published,
  demo "165-spread" "Die Tat wird durch Verbreiten eines Inhalts begangen." { published with inPublic := .no, spreads := .yes },
  demo "165-no-application" "Der Verletzte stellt keinen Antrag." { published with injuredApplies := .no },
  demo "165-heirs" "Der Verletzte ist gestorben; sein Angehöriger beantragt die Bekanntmachung." { published with injuredApplies := .no, injuredDied := .yes, relativeApplies := .yes },
  demo "165-not-relative" "Der Verletzte ist gestorben; der Antragsteller ist kein Angehöriger nach § 77 Abs. 2." { published with injuredApplies := .no, injuredDied := .yes, relativeApplies := .no },
  demo "165-not-public" "Die Tat wird weder öffentlich noch durch Verbreiten begangen." { published with inPublic := .no, spreads := .no },
  demo "165-acquitted" "Es wird nicht auf Strafe erkannt." { published with convicted := .no }
]

end Examples

def package : Package := ⟨"false-statements",
  "Eidesgleiche Bekräftigungen, Aussagenotstand, Berichtigung, Versuch der Anstiftung, Verleitung zur Falschaussage, internationale Gerichte und Untersuchungsausschüsse, falsche Verdächtigung und Bekanntgabe der Verurteilung nach §§ 155 bis 165 StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.FalseStatements
