import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.LifeAndReligion

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 166
abbrev s166A1 := "stgb.166.1.1.reviling-the-creed-of-others-in-a-peace-disturbing-way"
abbrev s166R1 := "stgb.166.1.1.punishment-for-reviling-creeds"
abbrev s166A2 := "stgb.166.2.1.reviling-a-church-or-community-in-a-peace-disturbing-way"
-- § 167
abbrev s167N1 := "stgb.167.1.1.1.grossly-disturbing-a-religious-service"
abbrev s167N2 := "stgb.167.1.1.2.insulting-mischief-at-a-place-of-worship"
abbrev s167R := "stgb.167.1.1.punishment-for-disturbing-religious-practice"
abbrev s167A2 := "stgb.167.2.1.worldview-celebrations-equal-to-worship"
-- § 167a
abbrev s167aT := "stgb.167a.1.disturbing-a-funeral-ceremony"
abbrev s167aR := "stgb.167a.1.punishment-for-disturbing-a-funeral-ceremony"
-- § 168
abbrev s168A1a := "stgb.168.1.1.removing-remains-from-the-custody-of-the-person-entitled"
abbrev s168A1b := "stgb.168.1.1.insulting-mischief-with-remains"
abbrev s168R1 := "stgb.168.1.1.punishment-for-disturbing-the-peace-of-the-dead"
abbrev s168A2a := "stgb.168.2.1.destroying-or-damaging-a-burial-or-memorial-site"
abbrev s168A2b := "stgb.168.2.1.insulting-mischief-at-such-a-site"
abbrev s168A3 := "stgb.168.3.1.attempt-punishable"
-- § 218
abbrev s218A1a := "stgb.218.1.1.terminating-a-pregnancy"
abbrev s218A1R := "stgb.218.1.1.punishment-for-terminating-a-pregnancy"
abbrev s218A1b := "stgb.218.1.2.effect-before-nidation-is-no-termination"
abbrev s218A2a := "stgb.218.2.1.punishment-in-especially-serious-cases"
abbrev s218A2b := "stgb.218.2.2.regular-examples-of-an-especially-serious-case"
abbrev s218N1 := "stgb.218.2.2.1.against-the-will-of-the-pregnant-woman"
abbrev s218N2 := "stgb.218.2.2.2.recklessly-endangering-the-pregnant-woman"
abbrev s218A3 := "stgb.218.3.1.lighter-punishment-where-the-pregnant-woman-acts"
abbrev s218A4a := "stgb.218.4.1.attempt-punishable"
abbrev s218A4b := "stgb.218.4.2.pregnant-woman-not-punished-for-attempt"
-- § 218a
abbrev s218aA1 := "stgb.218a.1.1.termination-within-twelve-weeks-after-counselling"
abbrev s218aN1 := "stgb.218a.1.1.1.requested-and-counselling-certificate-three-days-before"
abbrev s218aN2 := "stgb.218a.1.1.2.performed-by-a-doctor"
abbrev s218aN3 := "stgb.218a.1.1.3.not-more-than-twelve-weeks-since-conception"
abbrev s218aA2 := "stgb.218a.2.1.medical-indication-is-not-unlawful"
abbrev s218aA3 := "stgb.218a.3.1.indication-after-a-sexual-offence"
abbrev s218aA4a := "stgb.218a.4.1.pregnant-woman-not-punishable-after-counselling-within-22-weeks"
abbrev s218aA4b := "stgb.218a.4.2.court-may-waive-punishment-in-special-distress"
-- § 218b
abbrev s218bA1a := "stgb.218b.1.1.terminating-without-a-written-finding-of-another-doctor"
abbrev s218bA1R := "stgb.218b.1.1.punishment-for-terminating-without-a-finding"
abbrev s218bA1b := "stgb.218b.1.2.doctor-knowingly-making-an-incorrect-finding"
abbrev s218bA1bR := "stgb.218b.1.2.punishment-for-an-incorrect-finding"
abbrev s218bA1c := "stgb.218b.1.3.pregnant-woman-not-punishable"
abbrev s218bA2a := "stgb.218b.2.1.doctor-barred-from-making-findings"
abbrev s218bA2b := "stgb.218b.2.2.provisional-bar-after-opening-of-the-trial"
-- § 218c
abbrev s218cA1 := "stgb.218c.1.1.terminating-a-pregnancy-in-breach-of-a-medical-duty"
abbrev s218cN1 := "stgb.218c.1.1.1.no-opportunity-to-state-the-reasons"
abbrev s218cN2 := "stgb.218c.1.1.2.no-medical-counselling-on-the-intervention"
abbrev s218cN3 := "stgb.218c.1.1.3.no-examination-of-the-duration-of-the-pregnancy"
abbrev s218cN4 := "stgb.218c.1.1.4.doctor-counselled-the-woman-himself"
abbrev s218cR := "stgb.218c.1.1.punishment-for-breach-of-a-medical-duty"
abbrev s218cA2 := "stgb.218c.2.1.pregnant-woman-not-punishable"
-- § 219
abbrev s219A2a := "stgb.219.2.1.counselling-by-a-recognised-counselling-centre"
abbrev s219A2b := "stgb.219.2.2.certificate-with-date-and-name"
abbrev s219A2c := "stgb.219.2.3.the-operating-doctor-is-excluded-as-counsellor"
-- § 219b
abbrev s219bA1 := "stgb.219b.1.1.putting-abortifacient-items-into-circulation-to-promote-an-offence"
abbrev s219bR := "stgb.219b.1.1.punishment-for-circulating-abortifacient-items"
abbrev s219bA2 := "stgb.219b.2.1.participation-of-the-woman-preparing-a-termination-is-not-punishable"
abbrev s219bA3 := "stgb.219b.3.1.confiscation-of-items-in-the-courts-discretion"

def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

/-- Strafrahmen nach §§ 218c, 218b Abs. 1 Satz 1: bis zu einem Jahr oder Geldstrafe. -/
def oneYear : Range := upTo 12
def twoYears : Range := upTo 24
/-- Strafrahmen nach §§ 166, 167, 167a, 168 und 218 Abs. 1: bis zu drei Jahren oder Geldstrafe. -/
def threeYears : Range := upTo 36
/-- § 218 Abs. 2 Satz 1: besonders schwerer Fall. -/
def heavyRange : Range := { minMonths := 6, maxMonths := 60 }

structure Act where
  actor : String
  intent : Evidence := .unknown
  purposeful : Evidence := .unknown
  knowing : Evidence := .unknown
  authorised : Evidence := .unknown
  -- § 166
  publicly : Evidence := .unknown
  spreads : Evidence := .unknown
  revilesCreed : Evidence := .unknown
  revilesBody : Evidence := .unknown
  fitsPeace : Evidence := .unknown
  -- §§ 167, 167a
  worship : Evidence := .unknown
  worldviewFeier : Evidence := .unknown
  disturbs : Evidence := .unknown
  gross : Evidence := .unknown
  mischief : Evidence := .unknown
  placeWorship : Evidence := .unknown
  placeWorldview : Evidence := .unknown
  funeral : Evidence := .unknown
  -- § 168 und Versuch
  remains : Evidence := .unknown
  taken : Evidence := .unknown
  memorial : Evidence := .unknown
  damaged : Evidence := .unknown
  aims : Evidence := .unknown
  begun : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 218
  abortion : Evidence := .unknown
  beforeNidation : Evidence := .unknown
  actorPregnant : Evidence := .unknown
  againstWill : Evidence := .unknown
  reckless : Evidence := .unknown
  atypical : Evidence := .unknown
  heavyOther : Evidence := .unknown
  /-- Wochen seit der Empfängnis, falls bekannt. -/
  weeks : Option Nat := none
  -- §§ 218a, 219
  requested : Evidence := .unknown
  counselled3 : Evidence := .unknown
  byDoctor : Evidence := .unknown
  consent : Evidence := .unknown
  indicated : Evidence := .unknown
  notOtherwise : Evidence := .unknown
  sexCrime : Evidence := .unknown
  urgent : Evidence := .unknown
  distress : Evidence := .unknown
  recognised : Evidence := .unknown
  certIssued : Evidence := .unknown
  counsellorDoctor : Evidence := .unknown
  -- § 218b
  written : Evidence := .unknown
  writtenByOther : Evidence := .unknown
  findingDoctor : Evidence := .unknown
  knowinglyWrong : Evidence := .unknown
  inPenal218 : Evidence := .unknown
  barred : Evidence := .unknown
  convicted : Evidence := .unknown
  trialOpened : Evidence := .unknown
  -- § 218c
  chanceGiven : Evidence := .unknown
  medCounselled : Evidence := .unknown
  durationChecked : Evidence := .unknown
  doctorCounselled : Evidence := .unknown
  -- § 219b
  aimsPromote : Evidence := .unknown
  suitable : Evidence := .unknown
  marketed : Evidence := .unknown
  womanPreparing : Evidence := .unknown
  participates : Evidence := .unknown
  relatesToTat : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]
private def ev (b : Bool) : Evidence := if b then .yes else .no

def Act.within (h : Act) (n : Nat) : Evidence := match h.weeks with | some w => ev (w ≤ n) | none => .unknown
def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.unb (h : Act) (s : String) : Guard := .neg (f "Der Täter ist zur Handlung befugt" h.authorised s)

-- § 166
def Act.public166 (h : Act) (s : String) : Guard :=
  .any [f "Öffentlich" h.publicly s, f "Durch Verbreiten eines Inhalts (§ 11 Abs. 3)" h.spreads s]
def Act.fit166 (h : Act) (s : String) : Guard :=
  f "Die Beschimpfung ist geeignet, den öffentlichen Frieden zu stören" h.fitsPeace s
def Act.abs1_166 (h : Act) (s : String) : Guard := .all [h.vors s, h.public166 s,
  f "Beschimpft den Inhalt des religiösen oder weltanschaulichen Bekenntnisses anderer" h.revilesCreed s, h.fit166 s]
def Act.abs2_166 (h : Act) (s : String) : Guard := .all [h.vors s, h.public166 s,
  f "Beschimpft eine im Inland bestehende Kirche, Religionsgesellschaft oder Weltanschauungsvereinigung, ihre Einrichtungen oder Gebräuche" h.revilesBody s,
  h.fit166 s]

-- § 167
def Act.service167 (h : Act) (obj : Guard) (s : String) : Guard := .all [obj,
  f "Stört den Gottesdienst oder die gottesdienstliche Handlung" h.disturbs s,
  f "Absichtlich" h.purposeful s, f "In grober Weise" h.gross s]
def Act.place167 (h : Act) (place : Guard) (s : String) : Guard := .all [h.vors s, place,
  f "Verübt beschimpfenden Unfug" h.mischief s]
def Act.n1_167 (h : Act) (s : String) : Guard := h.service167
  (f "Gottesdienst oder gottesdienstliche Handlung einer im Inland bestehenden Kirche oder anderen Religionsgesellschaft" h.worship s) s
def Act.n1w_167 (h : Act) (s : String) : Guard := h.service167
  (f "Entsprechende Feier einer im Inland bestehenden Weltanschauungsvereinigung (Abs. 2)" h.worldviewFeier s) s
def Act.n2_167 (h : Act) (s : String) : Guard := h.place167
  (f "Ort, der dem Gottesdienst einer im Inland bestehenden Religionsgesellschaft gewidmet ist" h.placeWorship s) s
def Act.n2w_167 (h : Act) (s : String) : Guard := h.place167
  (f "Ort, der entsprechenden Feiern einer im Inland bestehenden Weltanschauungsvereinigung gewidmet ist (Abs. 2)" h.placeWorldview s) s
def Act.abs1_167 (h : Act) (s : String) : Guard := .any [h.n1_167 s, h.n2_167 s]
def Act.abs2_167 (h : Act) (s : String) : Guard := .any [h.n1w_167 s, h.n2w_167 s]
def Act.any167 (h : Act) (s : String) : Guard := .any [h.abs1_167 s, h.abs2_167 s]

-- § 167a
def Act.act167a (h : Act) (s : String) : Guard := .all [f "Bestattungsfeier" h.funeral s,
  f "Stört die Feier" h.disturbs s,
  .any [f "Absichtlich" h.purposeful s, f "Wissentlich" h.knowing s]]

-- § 168
def Act.object168 (h : Act) (s : String) : Guard :=
  f "Körper oder Teile des Körpers eines verstorbenen Menschen, tote Leibesfrucht, Teile einer solchen oder Asche eines verstorbenen Menschen" h.remains s
def Act.take168 (h : Act) (s : String) : Guard := .all [h.vors s, h.unb s, h.object168 s,
  f "Nimmt den Gegenstand aus dem Gewahrsam des Berechtigten weg" h.taken s]
def Act.mischiefObj168 (h : Act) (s : String) : Guard := .all [h.vors s, h.object168 s,
  f "Verübt daran beschimpfenden Unfug" h.mischief s]
def Act.site168 (h : Act) (s : String) : Guard :=
  f "Aufbahrungsstätte, Beisetzungsstätte oder öffentliche Totengedenkstätte" h.memorial s
def Act.damage168 (h : Act) (s : String) : Guard := .all [h.vors s, h.site168 s,
  f "Zerstört oder beschädigt die Stätte" h.damaged s]
def Act.mischiefSite168 (h : Act) (s : String) : Guard := .all [h.vors s, h.site168 s,
  f "Verübt dort beschimpfenden Unfug" h.mischief s]
def Act.abs1_168 (h : Act) (s : String) : Guard := .any [h.take168 s, h.mischiefObj168 s]
def Act.abs2_168 (h : Act) (s : String) : Guard := .any [h.damage168 s, h.mischiefSite168 s]
def Act.attempt168 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will eine Tat nach Absatz 1 oder 2 begehen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

-- § 219
def Act.recog219 (h : Act) (s : String) : Guard :=
  f "Die Beratung erfolgt durch eine anerkannte Schwangerschaftskonfliktberatungsstelle" h.recognised s
def Act.certIssued219 (h : Act) (s : String) : Guard :=
  f "Die Beratungsstelle hat eine Bescheinigung mit dem Datum des letzten Beratungsgesprächs und dem Namen der Schwangeren ausgestellt" h.certIssued s
def Act.notDoctor219 (h : Act) (s : String) : Guard :=
  .neg (f "Berater ist der Arzt, der den Abbruch vornimmt" h.counsellorDoctor s)
def Act.cert219 (h : Act) (s : String) : Guard := .all [h.recog219 s, h.certIssued219 s, h.notDoctor219 s]

-- § 218a
def Act.n1_218a (h : Act) (s : String) : Guard := .all [
  f "Die Schwangere verlangt den Schwangerschaftsabbruch" h.requested s,
  f "Sie hat sich mindestens drei Tage vor dem Eingriff beraten lassen" h.counselled3 s, h.cert219 s]
def Act.n2_218a (h : Act) (s : String) : Guard :=
  f "Der Schwangerschaftsabbruch wird von einem Arzt vorgenommen" h.byDoctor s
def Act.n3_218a (h : Act) (s : String) : Guard :=
  f "Seit der Empfängnis sind nicht mehr als zwölf Wochen vergangen" (h.within 12) s
def Act.excl1_218a (h : Act) (s : String) : Guard := .all [h.n1_218a s, h.n2_218a s, h.n3_218a s]
def Act.abs2_218a (h : Act) (s : String) : Guard := .all [
  f "Der Abbruch erfolgt mit Einwilligung der Schwangeren" h.consent s, h.n2_218a s,
  f "Der Abbruch ist nach ärztlicher Erkenntnis angezeigt, um eine Gefahr für das Leben oder für den körperlichen oder seelischen Gesundheitszustand der Schwangeren abzuwenden" h.indicated s,
  f "Die Gefahr kann nicht auf eine andere zumutbare Weise abgewendet werden" h.notOtherwise s]
def Act.abs3_218a (h : Act) (s : String) : Guard := .all [
  f "Der Abbruch erfolgt mit Einwilligung der Schwangeren" h.consent s, h.n2_218a s,
  f "Nach ärztlicher Erkenntnis ist an der Schwangeren eine rechtswidrige Tat nach den §§ 176 bis 178 begangen worden" h.sexCrime s,
  f "Dringende Gründe sprechen dafür, dass die Schwangerschaft auf der Tat beruht" h.urgent s, h.n3_218a s]
def Act.justified218a (h : Act) (s : String) : Guard := .any [h.abs2_218a s, h.abs3_218a s]
def Act.exempt218a4 (h : Act) (s : String) : Guard := .all [
  f "Die Schwangere begeht die Tat" h.actorPregnant s, h.cert219 s, h.n2_218a s,
  f "Seit der Empfängnis sind nicht mehr als zweiundzwanzig Wochen verstrichen" (h.within 22) s]

-- § 218
def Act.tat218 (h : Act) (s : String) : Guard := .all [h.vors s, f "Bricht eine Schwangerschaft ab" h.abortion s,
  .neg (f "Die Wirkung tritt vor Abschluß der Einnistung des befruchteten Eies in der Gebärmutter ein" h.beforeNidation s)]
def Act.nidation218 (h : Act) (s : String) : Guard :=
  f "Die Wirkung der Handlung tritt vor Abschluß der Einnistung des befruchteten Eies in der Gebärmutter ein" h.beforeNidation s
def Act.punish218 (h : Act) (s : String) : Guard := .all [h.tat218 s,
  .neg (h.excl1_218a s), .neg (h.justified218a s), .neg (h.exempt218a4 s)]
def Act.preg218 (h : Act) (s : String) : Guard := f "Die Schwangere begeht die Tat" h.actorPregnant s
def Act.third218 (h : Act) (s : String) : Guard := .all [h.punish218 s, .neg (h.preg218 s)]
def Act.pregnantPunished218 (h : Act) (s : String) : Guard := .all [h.punish218 s, h.preg218 s]
def Act.nr1_218 (h : Act) (s : String) : Guard :=
  .all [h.punish218 s, f "Handelt gegen den Willen der Schwangeren" h.againstWill s]
def Act.nr2_218 (h : Act) (s : String) : Guard :=
  .all [h.punish218 s, f "Verursacht leichtfertig die Gefahr des Todes oder einer schweren Gesundheitsschädigung der Schwangeren" h.reckless s]
def Act.heavy218 (h : Act) (s : String) : Guard := .all [h.third218 s,
  .any [.all [.neg (f "Der Fall ist ausnahmsweise nicht besonders schwer (Regelwirkung entfällt)" h.atypical s),
        .any [f "Handelt gegen den Willen der Schwangeren" h.againstWill s,
          f "Verursacht leichtfertig die Gefahr des Todes oder einer schweren Gesundheitsschädigung der Schwangeren" h.reckless s]],
    f "Sonstiger besonders schwerer Fall" h.heavyOther s]]
def Act.attempt218 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Der Täter will eine Schwangerschaft abbrechen" h.aims s,
  f "Setzt nach seiner Vorstellung unmittelbar dazu an" h.begun s,
  .neg (f "Die Tat ist vollendet" h.completed s), .neg (h.excl1_218a s), .neg (h.justified218a s)]
def Act.attemptThird218 (h : Act) (s : String) : Guard := .all [h.attempt218 s, .neg (h.preg218 s)]
def Act.attemptPregnant218 (h : Act) (s : String) : Guard := .all [h.attempt218 s, h.preg218 s]
def Act.waive218a (h : Act) (s : String) : Guard := .all [h.pregnantPunished218 s,
  f "Die Schwangere hat sich zur Zeit des Eingriffs in besonderer Bedrängnis befunden" h.distress s]

-- § 218b
def Act.noFinding218b (h : Act) (s : String) : Guard := .all [
  f "Bricht die Schwangerschaft ab" h.abortion s, h.justified218a s,
  .neg (.all [f "Die schriftliche Feststellung eines Arztes lag vor" h.written s,
    f "Der feststellende Arzt nimmt den Abbruch nicht selbst vor" h.writtenByOther s]),
  .neg (h.punish218 s)]
def Act.abs1a_218b (h : Act) (s : String) : Guard := .all [h.vors s, h.noFinding218b s]
def Act.abs1b_218b (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist Arzt und trifft eine Feststellung nach § 218a Abs. 2 oder 3 zur Vorlage nach Satz 1" h.findingDoctor s,
  f "Die Feststellung ist unrichtig und wider besseres Wissen getroffen" h.knowinglyWrong s,
  .neg (f "Die Tat ist in § 218 mit Strafe bedroht" h.inPenal218 s)]
def Act.punish1a_218b (h : Act) (s : String) : Guard := .all [h.abs1a_218b s, .neg (h.preg218 s)]
def Act.woman218b (h : Act) (s : String) : Guard := .all [h.preg218 s, h.abs1a_218b s]
def Act.bar218b (h : Act) (s : String) : Guard := .all [
  f "Ein Arzt trifft Feststellungen nach § 218a Abs. 2 oder 3" h.findingDoctor s,
  f "Die zuständige Stelle hat ihm dies untersagt" h.barred s,
  f "Er ist wegen einer rechtswidrigen Tat nach § 218b Abs. 1, § 218, § 219b oder im Zusammenhang mit einem Schwangerschaftsabbruch rechtskräftig verurteilt worden" h.convicted s]
def Act.provisional218b (h : Act) (s : String) : Guard := .all [
  f "Ein Arzt trifft Feststellungen nach § 218a Abs. 2 oder 3" h.findingDoctor s,
  f "Gegen ihn ist wegen des Verdachts einer der genannten rechtswidrigen Taten das Hauptverfahren eröffnet worden" h.trialOpened s]

-- § 218c
def Act.case1_218c (h : Act) (s : String) : Guard := .all [
  f "Die Schwangere verlangt den Schwangerschaftsabbruch" h.requested s, h.n2_218a s, h.n3_218a s]
def Act.abort218c (h : Act) (s : String) : Guard := .all [h.vors s, f "Bricht eine Schwangerschaft ab" h.abortion s]
def Act.n1_218c (h : Act) (s : String) : Guard := .all [h.abort218c s,
  .neg (f "Der Frau ist Gelegenheit gegeben worden, die Gründe für ihr Verlangen darzulegen" h.chanceGiven s)]
def Act.n2_218c (h : Act) (s : String) : Guard := .all [h.abort218c s,
  .neg (f "Die Schwangere ist über die Bedeutung des Eingriffs ärztlich beraten worden" h.medCounselled s)]
def Act.n3_218c (h : Act) (s : String) : Guard := .all [h.abort218c s, .any [h.case1_218c s, h.abs3_218a s],
  .neg (f "Der Arzt hat sich zuvor auf Grund ärztlicher Untersuchung von der Dauer der Schwangerschaft überzeugt" h.durationChecked s)]
def Act.n4_218c (h : Act) (s : String) : Guard := .all [h.abort218c s, h.case1_218c s,
  f "Der Arzt hat die Frau selbst nach § 219 beraten" h.doctorCounselled s]
def Act.act218c (h : Act) (s : String) : Guard :=
  .all [.any [h.n1_218c s, h.n2_218c s, h.n3_218c s, h.n4_218c s], .neg (h.punish218 s)]
def Act.punish218c (h : Act) (s : String) : Guard := .all [h.act218c s, .neg (h.preg218 s)]
def Act.woman218c (h : Act) (s : String) : Guard := .all [h.preg218 s, h.act218c s]

-- § 219b
def Act.act219b (h : Act) (s : String) : Guard := .all [h.vors s,
  f "In der Absicht, rechtswidrige Taten nach § 218 zu fördern" h.aimsPromote s,
  f "Mittel oder Gegenstände, die zum Schwangerschaftsabbruch geeignet sind" h.suitable s,
  f "Bringt sie in den Verkehr" h.marketed s]
def Act.womanExempt219b (h : Act) (s : String) : Guard := .all [
  f "Die Frau bereitet den Abbruch ihrer Schwangerschaft vor" h.womanPreparing s,
  f "Sie nimmt als Teilnehmerin teil" h.participates s]
def Act.punish219b (h : Act) (s : String) : Guard := .all [h.act219b s, .neg (h.womanExempt219b s)]
def Act.exemptWoman219b (h : Act) (s : String) : Guard := .all [h.act219b s, h.womanExempt219b s]
def Act.confiscate219b (h : Act) (s : String) : Guard := .all [h.act219b s,
  f "Die Mittel oder Gegenstände beziehen sich auf die Tat" h.relatesToTat s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-166-1" s166A1 "Beschimpfung des Bekenntnisses anderer in einer den öffentlichen Frieden störenden Weise" (h.abs1_166 s166A1),
   b "stgb-166-r1" s166R1 (t "Beschimpfung von Bekenntnissen" threeYears) (h.abs1_166 s166R1),
   b "stgb-166-2" s166A2 (t "Beschimpfung einer Kirche, Religionsgesellschaft oder Weltanschauungsvereinigung" threeYears) (h.abs2_166 s166A2),
   b "stgb-167-n1" s167N1 "Absichtliche und grobe Störung eines Gottesdienstes" (h.n1_167 s167N1),
   b "stgb-167-n2" s167N2 "Beschimpfender Unfug an einem dem Gottesdienst gewidmeten Ort" (h.n2_167 s167N2),
   b "stgb-167-r" s167R (t "Störung der Religionsausübung" threeYears) (h.abs1_167 s167R),
   b "stgb-167-2" s167A2 "Entsprechende Feiern einer Weltanschauungsvereinigung stehen dem Gottesdienst gleich" (h.abs2_167 s167A2),
   b "stgb-167a-t" s167aT "Absichtliche oder wissentliche Störung einer Bestattungsfeier" (h.act167a s167aT),
   b "stgb-167a-r" s167aR (t "Störung einer Bestattungsfeier" threeYears) (h.act167a s167aR),
   b "stgb-168-1a" s168A1a "Wegnahme aus dem Gewahrsam des Berechtigten" (h.take168 s168A1a),
   b "stgb-168-1b" s168A1b "Beschimpfender Unfug an Leichen, Leibesfrüchten oder Asche" (h.mischiefObj168 s168A1b),
   b "stgb-168-r1" s168R1 (t "Störung der Totenruhe" threeYears) (h.abs1_168 s168R1),
   b "stgb-168-2a" s168A2a (t "Zerstörung oder Beschädigung einer Totenstätte" threeYears) (h.damage168 s168A2a),
   b "stgb-168-2b" s168A2b (t "Beschimpfender Unfug an einer Totenstätte" threeYears) (h.mischiefSite168 s168A2b),
   b "stgb-168-3" s168A3 "Der Versuch ist strafbar" (h.attempt168 s168A3),
   b "stgb-218-1a" s218A1a "Abbruch einer Schwangerschaft" (h.tat218 s218A1a),
   b "stgb-218-r1" s218A1R (t "Schwangerschaftsabbruch" threeYears) (h.third218 s218A1R),
   b "stgb-218-1b" s218A1b "Kein Schwangerschaftsabbruch: Wirkung vor Abschluß der Einnistung" (h.nidation218 s218A1b),
   b "stgb-218-2a" s218A2a (t "Besonders schwerer Fall des Schwangerschaftsabbruchs" heavyRange) (h.heavy218 s218A2a),
   b "stgb-218-2b" s218A2b "Regelbeispiele eines besonders schweren Falls" (.any [h.nr1_218 s218A2b, h.nr2_218 s218A2b]),
   b "stgb-218-n1" s218N1 "Handeln gegen den Willen der Schwangeren" (h.nr1_218 s218N1),
   b "stgb-218-n2" s218N2 "Leichtfertige Gefahr des Todes oder einer schweren Gesundheitsschädigung der Schwangeren" (h.nr2_218 s218N2),
   b "stgb-218-3" s218A3 (t "Schwangerschaftsabbruch durch die Schwangere" oneYear) (h.pregnantPunished218 s218A3),
   b "stgb-218-4a" s218A4a "Der Versuch ist strafbar" (h.attemptThird218 s218A4a),
   b "stgb-218-4b" s218A4b "Die Schwangere wird nicht wegen Versuchs bestraft" (h.attemptPregnant218 s218A4b),
   b "stgb-218a-1" s218aA1 "Der Tatbestand des § 218 ist nicht verwirklicht" (h.excl1_218a s218aA1),
   b "stgb-218a-n1" s218aN1 "Verlangen und Bescheinigung über eine Beratung mindestens drei Tage vor dem Eingriff" (h.n1_218a s218aN1),
   b "stgb-218a-n2" s218aN2 "Der Abbruch wird von einem Arzt vorgenommen" (h.n2_218a s218aN2),
   b "stgb-218a-n3" s218aN3 "Seit der Empfängnis nicht mehr als zwölf Wochen" (h.n3_218a s218aN3),
   b "stgb-218a-2" s218aA2 "Nicht rechtswidrig: medizinische Indikation" (h.abs2_218a s218aA2),
   b "stgb-218a-3" s218aA3 "Die Voraussetzungen des Absatzes 2 gelten nach einer Sexualstraftat als erfüllt" (h.abs3_218a s218aA3),
   b "stgb-218a-4a" s218aA4a "Die Schwangere ist nicht nach § 218 strafbar" (h.exempt218a4 s218aA4a),
   b "stgb-218a-4b" s218aA4b "Das Gericht kann von Strafe absehen (Voraussetzungen erfüllt)" (h.waive218a s218aA4b),
   b "stgb-218b-1a" s218bA1a "Abbruch ohne schriftliche Feststellung eines anderen Arztes in den Fällen des § 218a Abs. 2 oder 3" (h.abs1a_218b s218bA1a),
   b "stgb-218b-r1" s218bA1R (t "Abbruch ohne ärztliche Feststellung" oneYear) (h.punish1a_218b s218bA1R),
   b "stgb-218b-1b" s218bA1b "Wider besseres Wissen unrichtige ärztliche Feststellung" (h.abs1b_218b s218bA1b),
   b "stgb-218b-r2" s218bA1bR (t "Unrichtige ärztliche Feststellung" twoYears) (h.abs1b_218b s218bA1bR),
   b "stgb-218b-1c" s218bA1c "Die Schwangere ist nicht nach Satz 1 oder 2 strafbar" (h.woman218b s218bA1c),
   b "stgb-218b-2a" s218bA2a "Der Arzt darf keine Feststellungen nach § 218a Abs. 2 oder 3 treffen" (h.bar218b s218bA2a),
   b "stgb-218b-2b" s218bA2b "Vorläufige Untersagung im Ermessen möglich" (h.provisional218b s218bA2b),
   b "stgb-218c-1" s218cA1 "Schwangerschaftsabbruch unter Verletzung ärztlicher Pflichten" (h.act218c s218cA1),
   b "stgb-218c-n1" s218cN1 "Keine Gelegenheit, die Gründe darzulegen" (h.n1_218c s218cN1),
   b "stgb-218c-n2" s218cN2 "Keine ärztliche Beratung über die Bedeutung des Eingriffs" (h.n2_218c s218cN2),
   b "stgb-218c-n3" s218cN3 "Keine Prüfung der Dauer der Schwangerschaft" (h.n3_218c s218cN3),
   b "stgb-218c-n4" s218cN4 "Beratung nach § 219 durch den abbrechenden Arzt" (h.n4_218c s218cN4),
   b "stgb-218c-r" s218cR (t "Ärztliche Pflichtverletzung bei einem Schwangerschaftsabbruch" oneYear) (h.punish218c s218cR),
   b "stgb-218c-2" s218cA2 "Die Schwangere ist nicht nach Absatz 1 strafbar" (h.woman218c s218cA2),
   b "stgb-219-2a" s219A2a "Beratung durch eine anerkannte Schwangerschaftskonfliktberatungsstelle" (h.recog219 s219A2a),
   b "stgb-219-2b" s219A2b "Bescheinigung mit Datum des letzten Beratungsgesprächs und Namen der Schwangeren" (h.certIssued219 s219A2b),
   b "stgb-219-2c" s219A2c "Der abbrechende Arzt ist als Berater ausgeschlossen" (h.notDoctor219 s219A2c),
   b "stgb-219b-1" s219bA1 "Inverkehrbringen von Mitteln zum Schwangerschaftsabbruch in Förderungsabsicht" (h.act219b s219bA1),
   b "stgb-219b-r" s219bR (t "Inverkehrbringen von Mitteln zum Abbruch der Schwangerschaft" twoYears) (h.punish219b s219bR),
   b "stgb-219b-2" s219bA2 "Die Teilnahme der Frau, die den Abbruch vorbereitet, ist straflos" (h.exemptWoman219b s219bA2),
   b "stgb-219b-3" s219bA3 "Einziehung der Mittel oder Gegenstände im Ermessen möglich" (h.confiscate219b s219bA3)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def creed : Act := { base with intent := .yes, publicly := .yes, revilesCreed := .yes, revilesBody := .no, fitsPeace := .yes }
def body : Act := { base with intent := .yes, publicly := .yes, revilesCreed := .no, revilesBody := .yes, fitsPeace := .yes }
def service : Act := { base with intent := .yes, purposeful := .yes, worship := .yes, worldviewFeier := .no, disturbs := .yes, gross := .yes, mischief := .no, placeWorship := .no, placeWorldview := .no }
def mischiefAtChurch : Act := { base with intent := .yes, purposeful := .no, worship := .no, worldviewFeier := .no, mischief := .yes, placeWorship := .yes, placeWorldview := .no, disturbs := .no, gross := .no }
def funeral : Act := { base with funeral := .yes, disturbs := .yes, purposeful := .no, knowing := .yes }
def removal : Act := { base with intent := .yes, authorised := .no, remains := .yes, taken := .yes, mischief := .no, memorial := .no, damaged := .no }
def grave : Act := { base with intent := .yes, authorised := .no, remains := .no, taken := .no, mischief := .no, memorial := .yes, damaged := .yes }
def grabAttempt : Act := { base with intent := .yes, aims := .yes, begun := .yes, completed := .no }
/-- Dritter bricht ohne Beratung, Arzt und Indikation eine Schwangerschaft ab. -/
def abort : Act := { base with intent := .yes, abortion := .yes, beforeNidation := .no, actorPregnant := .no, requested := .no, consent := .no, byDoctor := .no, weeks := some 8, againstWill := .no, reckless := .no, atypical := .no, heavyOther := .no, aims := .yes, begun := .yes, completed := .yes }
def counselled : Act := { abort with requested := .yes, counselled3 := .yes, recognised := .yes, certIssued := .yes, counsellorDoctor := .no, byDoctor := .yes }
def medical : Act := { abort with byDoctor := .yes, consent := .yes, indicated := .yes, notOtherwise := .yes }
def afterCrime : Act := { abort with byDoctor := .yes, consent := .yes, sexCrime := .yes, urgent := .yes }
def selfAbort : Act := { abort with actorPregnant := .yes }
def selfCounselled : Act := { selfAbort with recognised := .yes, certIssued := .yes, counsellorDoctor := .no, byDoctor := .yes }
def noFinding : Act := { medical with written := .no, writtenByOther := .unknown, inPenal218 := .no }
def falseFinding : Act := { base with findingDoctor := .yes, knowinglyWrong := .yes, inPenal218 := .no }
def duty : Act := { counselled with chanceGiven := .no, medCounselled := .yes, durationChecked := .yes, doctorCounselled := .no }
def circulation : Act := { base with intent := .yes, aimsPromote := .yes, suitable := .yes, marketed := .yes, womanPreparing := .no, participates := .no, relatesToTat := .yes }

theorem religion_insults_need_publicity_and_fitness_for_the_peace_and_disturbance_needs_purpose_and_gross_manner :
    (creed.abs1_166 s166A1).established ∧
    (creed.abs1_166 s166R1).established ∧
    (({ creed with publicly := .no, spreads := .yes } : Act).abs1_166 s166A1).established ∧
    (({ creed with publicly := .no } : Act).abs1_166 s166A1).established == false ∧
    (({ creed with fitsPeace := .no } : Act).abs1_166 s166A1).established == false ∧
    (({ creed with fitsPeace := .unknown } : Act).abs1_166 s166A1).established == false ∧
    (({ creed with revilesCreed := .no } : Act).abs1_166 s166A1).established == false ∧
    (({ creed with intent := .no } : Act).abs1_166 s166A1).established == false ∧
    (body.abs2_166 s166A2).established ∧
    (({ body with revilesBody := .no } : Act).abs2_166 s166A2).established == false ∧
    (service.n1_167 s167N1).established ∧
    (({ service with purposeful := .no } : Act).n1_167 s167N1).established == false ∧
    (({ service with gross := .no } : Act).n1_167 s167N1).established == false ∧
    (({ service with disturbs := .no } : Act).n1_167 s167N1).established == false ∧
    (({ service with worship := .no } : Act).n1_167 s167N1).established == false ∧
    (({ service with worship := .no, worldviewFeier := .yes } : Act).abs2_167 s167A2).established ∧
    (({ service with worship := .no, worldviewFeier := .yes } : Act).abs1_167 s167R).established == false ∧
    (mischiefAtChurch.n2_167 s167N2).established ∧
    (({ mischiefAtChurch with placeWorship := .no } : Act).n2_167 s167N2).established == false ∧
    (({ mischiefAtChurch with placeWorship := .no, placeWorldview := .yes } : Act).abs2_167 s167A2).established ∧
    (funeral.act167a s167aT).established ∧
    (({ funeral with knowing := .no, purposeful := .yes } : Act).act167a s167aT).established ∧
    (({ funeral with knowing := .no } : Act).act167a s167aT).established == false ∧
    (({ funeral with funeral := .no } : Act).act167a s167aT).established == false ∧
    (({ funeral with disturbs := .no } : Act).act167a s167aT).established == false := by
  decide +kernel

theorem remains_offences_need_unauthorised_removal_or_mischief_and_the_attempt_needs_a_start_without_completion :
    (removal.take168 s168A1a).established ∧
    (removal.abs1_168 s168R1).established ∧
    (({ removal with authorised := .yes } : Act).take168 s168A1a).established == false ∧
    (({ removal with authorised := .unknown } : Act).take168 s168A1a).established == false ∧
    (({ removal with taken := .no } : Act).take168 s168A1a).established == false ∧
    (({ removal with remains := .no } : Act).take168 s168A1a).established == false ∧
    (({ removal with taken := .no, mischief := .yes } : Act).mischiefObj168 s168A1b).established ∧
    (({ removal with taken := .no, mischief := .yes, authorised := .yes } : Act).abs1_168 s168R1).established ∧
    (grave.damage168 s168A2a).established ∧
    (({ grave with damaged := .no, mischief := .yes } : Act).mischiefSite168 s168A2b).established ∧
    (({ grave with memorial := .no } : Act).abs2_168 s168A2a).established == false ∧
    (({ grave with intent := .no } : Act).damage168 s168A2a).established == false ∧
    (grabAttempt.attempt168 s168A3).established ∧
    (({ grabAttempt with completed := .yes } : Act).attempt168 s168A3).established == false ∧
    (({ grabAttempt with completed := .unknown } : Act).attempt168 s168A3).established == false ∧
    (({ grabAttempt with begun := .no } : Act).attempt168 s168A3).established == false := by
  decide +kernel

theorem termination_is_punishable_unless_before_nidation_justified_or_excluded_and_the_range_follows_the_actor :
    (abort.tat218 s218A1a).established ∧
    (abort.third218 s218A1R).established ∧
    (({ abort with beforeNidation := .yes } : Act).tat218 s218A1a).established == false ∧
    (({ abort with beforeNidation := .yes } : Act).nidation218 s218A1b).established ∧
    (({ abort with intent := .no } : Act).punish218 s218A1R).established == false ∧
    (({ abort with abortion := .no } : Act).punish218 s218A1R).established == false ∧
    (({ medical with consent := .unknown } : Act).punish218 s218A1R).established == false ∧
    (medical.punish218 s218A1R).established == false ∧
    (counselled.punish218 s218A1R).established == false ∧
    (selfAbort.pregnantPunished218 s218A3).established ∧
    (selfAbort.third218 s218A1R).established == false ∧
    (selfCounselled.pregnantPunished218 s218A3).established == false ∧
    (abort.nr1_218 s218N1).established == false ∧
    (({ abort with againstWill := .yes } : Act).nr1_218 s218N1).established ∧
    (({ abort with againstWill := .yes } : Act).heavy218 s218A2a).established ∧
    (({ abort with againstWill := .yes, atypical := .yes } : Act).heavy218 s218A2a).established == false ∧
    (({ abort with reckless := .yes } : Act).nr2_218 s218N2).established ∧
    (({ abort with heavyOther := .yes } : Act).heavy218 s218A2a).established ∧
    (abort.heavy218 s218A2a).established == false ∧
    (({ selfAbort with againstWill := .yes } : Act).heavy218 s218A2a).established == false ∧
    (abort.attemptThird218 s218A4a).established == false ∧
    (({ abort with completed := .no } : Act).attemptThird218 s218A4a).established ∧
    (({ selfAbort with completed := .no } : Act).attemptPregnant218 s218A4b).established ∧
    (({ selfAbort with completed := .no } : Act).attemptThird218 s218A4a).established == false := by
  decide +kernel

theorem exclusion_and_indications_need_all_their_conditions_and_the_certificate_needs_a_recognised_centre :
    (counselled.excl1_218a s218aA1).established ∧
    (({ counselled with counselled3 := .no } : Act).n1_218a s218aN1).established == false ∧
    (counselled.n1_218a s218aN1).established ∧
    (({ counselled with weeks := some 13 } : Act).excl1_218a s218aA1).established == false ∧
    (({ counselled with weeks := some 12 } : Act).n3_218a s218aN3).established ∧
    (({ counselled with weeks := none } : Act).n3_218a s218aN3).established == false ∧
    (({ counselled with byDoctor := .no } : Act).n2_218a s218aN2).established == false ∧
    (({ counselled with recognised := .no } : Act).cert219 s219A2a).established == false ∧
    (({ counselled with certIssued := .no } : Act).certIssued219 s219A2b).established == false ∧
    (({ counselled with counsellorDoctor := .yes } : Act).notDoctor219 s219A2c).established == false ∧
    (({ counselled with counsellorDoctor := .yes } : Act).excl1_218a s218aA1).established == false ∧
    (medical.abs2_218a s218aA2).established ∧
    (({ medical with indicated := .no } : Act).abs2_218a s218aA2).established == false ∧
    (({ medical with notOtherwise := .no } : Act).abs2_218a s218aA2).established == false ∧
    (({ medical with consent := .no } : Act).abs2_218a s218aA2).established == false ∧
    (({ medical with byDoctor := .no } : Act).abs2_218a s218aA2).established == false ∧
    (afterCrime.abs3_218a s218aA3).established ∧
    (({ afterCrime with weeks := some 14 } : Act).abs3_218a s218aA3).established == false ∧
    (({ afterCrime with urgent := .no } : Act).abs3_218a s218aA3).established == false ∧
    (selfCounselled.exempt218a4 s218aA4a).established ∧
    (({ selfCounselled with weeks := some 22 } : Act).exempt218a4 s218aA4a).established ∧
    (({ selfCounselled with weeks := some 23 } : Act).exempt218a4 s218aA4a).established == false ∧
    (({ selfCounselled with byDoctor := .no } : Act).exempt218a4 s218aA4a).established == false ∧
    (({ selfAbort with distress := .yes } : Act).waive218a s218aA4b).established ∧
    (({ selfAbort with distress := .no } : Act).waive218a s218aA4b).established == false ∧
    (({ selfCounselled with distress := .yes } : Act).waive218a s218aA4b).established == false := by
  decide +kernel

theorem findings_duties_and_circulation_need_their_own_elements_and_the_woman_stays_unpunished :
    (noFinding.abs1a_218b s218bA1a).established ∧
    (noFinding.punish1a_218b s218bA1R).established ∧
    (({ noFinding with written := .yes, writtenByOther := .yes } : Act).abs1a_218b s218bA1a).established == false ∧
    (({ noFinding with written := .yes, writtenByOther := .no } : Act).abs1a_218b s218bA1a).established ∧
    (({ noFinding with consent := .no } : Act).abs1a_218b s218bA1a).established == false ∧
    (({ noFinding with actorPregnant := .yes } : Act).woman218b s218bA1c).established ∧
    (({ noFinding with actorPregnant := .yes } : Act).punish1a_218b s218bA1R).established == false ∧
    (falseFinding.abs1b_218b s218bA1b).established ∧
    (({ falseFinding with knowinglyWrong := .no } : Act).abs1b_218b s218bA1b).established == false ∧
    (({ falseFinding with inPenal218 := .yes } : Act).abs1b_218b s218bA1b).established == false ∧
    (({ falseFinding with barred := .yes, convicted := .yes } : Act).bar218b s218bA2a).established ∧
    (({ falseFinding with barred := .yes, convicted := .no } : Act).bar218b s218bA2a).established == false ∧
    (({ falseFinding with trialOpened := .yes } : Act).provisional218b s218bA2b).established ∧
    (duty.act218c s218cA1).established ∧
    (({ duty with chanceGiven := .yes } : Act).act218c s218cA1).established == false ∧
    (({ duty with chanceGiven := .yes, medCounselled := .no } : Act).n2_218c s218cN2).established ∧
    (({ duty with chanceGiven := .yes, durationChecked := .no } : Act).n3_218c s218cN3).established ∧
    (({ duty with chanceGiven := .yes, doctorCounselled := .yes } : Act).n4_218c s218cN4).established ∧
    (({ duty with doctorCounselled := .yes } : Act).punish218c s218cR).established ∧
    (({ duty with actorPregnant := .yes, doctorCounselled := .yes } : Act).woman218c s218cA2).established ∧
    (({ duty with doctorCounselled := .yes, actorPregnant := .yes } : Act).punish218c s218cR).established == false ∧
    (({ abort with chanceGiven := .no } : Act).act218c s218cA1).established == false ∧
    (circulation.punish219b s219bR).established ∧
    (({ circulation with aimsPromote := .no } : Act).act219b s219bA1).established == false ∧
    (({ circulation with suitable := .no } : Act).act219b s219bA1).established == false ∧
    (({ circulation with womanPreparing := .yes, participates := .yes } : Act).exemptWoman219b s219bA2).established ∧
    (({ circulation with womanPreparing := .yes, participates := .yes } : Act).punish219b s219bR).established == false ∧
    (circulation.confiscate219b s219bA3).established ∧
    (({ circulation with relatesToTat := .no } : Act).confiscate219b s219bA3).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Absicht, Eignung zur Störung des öffentlichen Friedens, Beratung, ärztliche Feststellungen, Einwilligung, Schwangerschaftsdauer und Täterstellung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "166-creed" "Der Täter beschimpft öffentlich das Bekenntnis anderer in einer Weise, die den öffentlichen Frieden stören kann." creed,
  demo "166-not-peace" "Die Beschimpfung ist nicht geeignet, den öffentlichen Frieden zu stören." { creed with fitsPeace := .no },
  demo "166-private" "Die Äußerung fällt nicht öffentlich und ohne Verbreiten eines Inhalts." { creed with publicly := .no },
  demo "166-no-intent" "Der Täter handelt ohne Vorsatz." { creed with intent := .no },
  demo "166-spread" "Der Täter verbreitet einen beschimpfenden Inhalt, ohne öffentlich zu sprechen." { creed with publicly := .no, spreads := .yes },
  demo "166-church" "Der Täter beschimpft öffentlich die Gebräuche einer im Inland bestehenden Kirche." body,
  demo "166-church-open" "Ob die Beschimpfung eine Einrichtung oder Gebräuche betrifft, ist offen." { body with revilesBody := .unknown },
  demo "167-service" "Der Täter stört absichtlich und grob einen Gottesdienst." service,
  demo "167-not-gross" "Die Störung ist nicht grob." { service with gross := .no },
  demo "167-no-purpose" "Der Täter stört nicht absichtlich." { service with purposeful := .no },
  demo "167-worldview" "Der Täter stört die Feier einer inländischen Weltanschauungsvereinigung." { service with worship := .no, worldviewFeier := .yes },
  demo "167-mischief" "Der Täter verübt beschimpfenden Unfug in einer Kirche." mischiefAtChurch,
  demo "167-mischief-elsewhere" "Der Ort ist dem Gottesdienst nicht gewidmet." { mischiefAtChurch with placeWorship := .no },
  demo "167-mischief-worldview" "Der Unfug geschieht an einem Ort einer Weltanschauungsvereinigung." { mischiefAtChurch with placeWorship := .no, placeWorldview := .yes },
  demo "167a-funeral" "Der Täter stört wissentlich eine Bestattungsfeier." funeral,
  demo "167a-purpose" "Der Täter stört die Feier absichtlich." { funeral with knowing := .no, purposeful := .yes },
  demo "167a-neither" "Der Täter stört weder absichtlich noch wissentlich." { funeral with knowing := .no },
  demo "167a-no-funeral" "Es handelt sich nicht um eine Bestattungsfeier." { funeral with funeral := .no },
  demo "168-removal" "Der Täter nimmt unbefugt die Urne aus dem Gewahrsam der Angehörigen." removal,
  demo "168-authorised" "Der Täter ist zur Wegnahme befugt." { removal with authorised := .yes },
  demo "168-no-taking" "Der Täter nimmt nichts weg." { removal with taken := .no },
  demo "168-mischief" "Der Täter treibt beschimpfenden Unfug mit einem Leichnam, ohne ihn wegzunehmen." { removal with taken := .no, mischief := .yes },
  demo "168-grave" "Der Täter zerstört ein Grabmal." grave,
  demo "168-grave-mischief" "Der Täter verübt beschimpfenden Unfug auf einem Friedhof." { grave with damaged := .no, mischief := .yes },
  demo "168-no-site" "Die Stätte ist keine Aufbahrungs-, Beisetzungs- oder Totengedenkstätte." { grave with memorial := .no },
  demo "168-attempt" "Der Täter setzt zur Wegnahme einer Urne an, wird aber gestört." grabAttempt,
  demo "168-attempt-completed" "Die Tat ist vollendet." { grabAttempt with completed := .yes },
  demo "168-attempt-open" "Ob die Tat vollendet ist, ist offen." { grabAttempt with completed := .unknown },
  demo "218-third-party" "Ein Nichtarzt bricht ohne Beratung eine Schwangerschaft ab." abort,
  demo "218-nidation" "Die Wirkung tritt vor Abschluß der Einnistung ein." { abort with beforeNidation := .yes },
  demo "218-no-intent" "Der Täter handelt ohne Vorsatz." { abort with intent := .no },
  demo "218-against-will" "Der Täter handelt gegen den Willen der Schwangeren." { abort with againstWill := .yes },
  demo "218-atypical" "Trotz Handelns gegen den Willen liegt ein ausnahmsweise nicht besonders schwerer Fall vor." { abort with againstWill := .yes, atypical := .yes },
  demo "218-reckless" "Der Täter gefährdet die Schwangere leichtfertig an Leben und Gesundheit." { abort with reckless := .yes },
  demo "218-other-heavy" "Ein besonders schwerer Fall liegt aus anderen Gründen vor." { abort with heavyOther := .yes },
  demo "218-pregnant" "Die Schwangere bricht selbst ab, ohne Beratung und ohne Arzt." selfAbort,
  demo "218-attempt" "Der Täter setzt zum Abbruch an, der Abbruch gelingt nicht." { abort with completed := .no },
  demo "218-pregnant-attempt" "Die Schwangere versucht den Abbruch." { selfAbort with completed := .no },
  demo "218a-counselled" "Beratung, Bescheinigung, Arzt und acht Wochen seit der Empfängnis." counselled,
  demo "218a-late" "Der Eingriff erfolgt nach der zwölften Woche." { counselled with weeks := some 13 },
  demo "218a-no-wait" "Die Beratung lag weniger als drei Tage zurück." { counselled with counselled3 := .no },
  demo "218a-wait" "Die Schwangere hat sich mindestens drei Tage zuvor beraten lassen." counselled,
  demo "218a-doctor-counsellor" "Der abbrechende Arzt hat auch beraten." { counselled with counsellorDoctor := .yes },
  demo "218a-medical" "Ein Arzt bricht mit Einwilligung zur Abwendung einer Lebensgefahr ab." medical,
  demo "218a-medical-avoidable" "Die Gefahr ist auf andere zumutbare Weise abwendbar." { medical with notOtherwise := .no },
  demo "218a-crime" "Die Schwangerschaft beruht auf einer Vergewaltigung, Abbruch in der achten Woche." afterCrime,
  demo "218a-crime-late" "Seit der Empfängnis sind vierzehn Wochen vergangen." { afterCrime with weeks := some 14 },
  demo "218a-pregnant" "Die Schwangere lässt nach Beratung in der zwanzigsten Woche abbrechen." { selfCounselled with weeks := some 20, counselled3 := .yes },
  demo "218a-pregnant-late" "Die Schwangere lässt in der vierundzwanzigsten Woche abbrechen." { selfCounselled with weeks := some 24 },
  demo "218a-distress" "Die Schwangere befand sich in besonderer Bedrängnis." { selfAbort with distress := .yes },
  demo "218b-no-finding" "Ein Arzt bricht nach medizinischer Indikation ab, ohne dass die Feststellung eines anderen Arztes vorlag." noFinding,
  demo "218b-with-finding" "Die schriftliche Feststellung eines anderen Arztes lag vor." { noFinding with written := .yes, writtenByOther := .yes },
  demo "218b-pregnant" "Die Schwangere selbst bricht ohne Feststellung ab." { noFinding with actorPregnant := .yes },
  demo "218b-false-finding" "Ein Arzt stellt wider besseres Wissen eine unrichtige Indikation fest." falseFinding,
  demo "218b-honest" "Der Arzt irrt sich nur." { falseFinding with knowinglyWrong := .no },
  demo "218b-barred" "Dem Arzt ist die Feststellung untersagt, er ist rechtskräftig verurteilt." { falseFinding with barred := .yes, convicted := .yes },
  demo "218b-trial" "Gegen den Arzt ist das Hauptverfahren eröffnet." { falseFinding with trialOpened := .yes },
  demo "218c-duty" "Ein Arzt bricht nach der Beratung ab, ohne der Frau Gelegenheit zur Darlegung ihrer Gründe zu geben." duty,
  demo "218c-chance" "Der Frau ist Gelegenheit gegeben worden." { duty with chanceGiven := .yes },
  demo "218c-no-counselling" "Der Arzt hat nicht über den Eingriff beraten." { duty with chanceGiven := .yes, medCounselled := .no },
  demo "218c-no-duration" "Der Arzt hat die Dauer der Schwangerschaft nicht geprüft." { duty with chanceGiven := .yes, durationChecked := .no },
  demo "218c-doctor-counsel" "Der Arzt hat die Frau selbst nach § 219 beraten." { duty with chanceGiven := .yes, doctorCounselled := .yes },
  demo "218c-pregnant" "Die Schwangere ist beteiligt." { duty with actorPregnant := .yes, doctorCounselled := .yes },
  demo "218c-punished-218" "Die Tat ist bereits nach § 218 strafbar." { abort with chanceGiven := .no },
  demo "219-certificate" "Eine anerkannte Beratungsstelle stellt die Bescheinigung aus; Berater ist nicht der abbrechende Arzt." counselled,
  demo "219-unrecognised" "Die Beratungsstelle ist nicht anerkannt." { counselled with recognised := .no },
  demo "219-no-certificate" "Es wird keine Bescheinigung ausgestellt." { counselled with certIssued := .no },
  demo "219-doctor-counsels" "Der abbrechende Arzt hat selbst beraten." { counselled with counsellorDoctor := .yes },
  demo "219b-circulation" "Der Täter verkauft Abtreibungsmittel, um rechtswidrige Abbrüche zu fördern." circulation,
  demo "219b-no-aim" "Der Täter handelt nicht in Förderungsabsicht." { circulation with aimsPromote := .no },
  demo "219b-woman" "Die Frau, die ihren Abbruch vorbereitet, beteiligt sich." { circulation with womanPreparing := .yes, participates := .yes },
  demo "219b-unrelated" "Die Mittel beziehen sich nicht auf die Tat." { circulation with relatesToTat := .no }
]

end Examples

def package : Package := ⟨"life-and-religion",
  "Beschimpfung von Bekenntnissen, Störung der Religionsausübung und von Bestattungsfeiern, Störung der Totenruhe, Schwangerschaftsabbruch und Beratung nach §§ 166, 167, 167a, 168, 218 bis 219b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.LifeAndReligion
