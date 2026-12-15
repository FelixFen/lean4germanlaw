import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PersonalFreedomTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 233b
abbrev s233b := "stgb.233b.1.supervision-may-be-ordered-for-trafficking-offences"
-- § 234b
abbrev s234bA := "stgb.234b.1.1.acting-as-official-or-for-a-state"
abbrev s234bN1 := "stgb.234b.1.1.1.abducting-and-refusing-information"
abbrev s234bN2 := "stgb.234b.1.1.2.concealing-the-fate-of-a-person-taken-by-a-state"
abbrev s234bT := "stgb.234b.1.1.removing-the-person-from-the-protection-of-the-law"
abbrev s234bR := "stgb.234b.1.1.punishment-not-under-one-year"
abbrev s234bL := "stgb.234b.2.1.less-serious-cases"
-- § 237
abbrev s237A := "stgb.237.1.1.coercing-a-person-into-marriage"
abbrev s237R := "stgb.237.1.1.punishment-six-months-to-five-years"
abbrev s237V := "stgb.237.1.2.unlawful-if-reprehensible"
abbrev s237B := "stgb.237.2.1.taking-abroad-to-commit-forced-marriage"
abbrev s237T := "stgb.237.3.1.attempt-punishable"
abbrev s237L := "stgb.237.4.1.less-serious-cases"
-- § 238
abbrev s238H := "stgb.238.1.1.unauthorised-repeated-stalking-suited-to-affect-life"
abbrev s238R := "stgb.238.1.1.punishment-up-to-three-years-or-fine"
abbrev s238N1 := "stgb.238.1.1.1.seeking-physical-proximity"
abbrev s238N2 := "stgb.238.1.1.2.attempting-contact"
abbrev s238N3 := "stgb.238.1.1.3.misusing-personal-data"
abbrev s238N3a := "stgb.238.1.1.3.a.ordering-goods-or-services"
abbrev s238N3b := "stgb.238.1.1.3.b.causing-third-parties-to-make-contact"
abbrev s238N4 := "stgb.238.1.1.4.threatening-the-person-or-those-close"
abbrev s238N5 := "stgb.238.1.1.5.data-offence-to-the-detriment-of-the-person"
abbrev s238N6 := "stgb.238.1.1.6.spreading-an-image"
abbrev s238N7 := "stgb.238.1.1.7.spreading-content-under-false-authorship"
abbrev s238N8 := "stgb.238.1.1.8.comparable-act"
abbrev s238S := "stgb.238.2.1.especially-severe-cases-punishment"
abbrev s238X := "stgb.238.2.2.rule-examples"
abbrev s238E1 := "stgb.238.2.2.1.causing-damage-to-health"
abbrev s238E2 := "stgb.238.2.2.2.danger-of-death-or-serious-damage-to-health"
abbrev s238E3 := "stgb.238.2.2.3.many-acts-over-six-months"
abbrev s238E4 := "stgb.238.2.2.4.using-spying-software"
abbrev s238E5 := "stgb.238.2.2.5.using-an-image-obtained-by-a-data-offence"
abbrev s238E6 := "stgb.238.2.2.6.using-content-obtained-by-a-data-offence"
abbrev s238E7 := "stgb.238.2.2.7.adult-against-a-child-under-sixteen"
abbrev s238D := "stgb.238.3.1.death-of-the-victim-or-a-person-close"
abbrev s238DR := "stgb.238.3.1.punishment-one-to-ten-years"
-- § 239c
abbrev s239c := "stgb.239c.1.supervision-may-be-ordered-for-hostage-taking"
-- § 241a
abbrev s241aA := "stgb.241a.1.1.report-or-suspicion-exposing-to-political-persecution"
abbrev s241aH := "stgb.241a.1.1.contrary-to-the-rule-of-law-by-force-or-arbitrariness"
abbrev s241aD := "stgb.241a.1.1.harm-to-body-life-liberty-or-livelihood"
abbrev s241aR := "stgb.241a.1.1.punishment-up-to-five-years-or-fine"
abbrev s241aB := "stgb.241a.2.1.communication-about-another-person"
abbrev s241aT := "stgb.241a.3.1.attempt-punishable"
abbrev s241aS := "stgb.241a.4.1.especially-severe-cases-may-be-assumed"
abbrev s241aSR := "stgb.241a.4.1.range-one-to-ten-years-may-be-imposed"

/-- § 234b Abs. 1: nicht unter einem Jahr. -/
def disappearanceRange : Range := { minMonths := 12 }
/-- § 234b Abs. 2: drei Monate bis fünf Jahre. -/
def disappearanceLessRange : Range := { minMonths := 3, maxMonths := 60 }
/-- § 237 Abs. 1: sechs Monate bis fünf Jahre. -/
def marriageRange : Range := { minMonths := 6, maxMonths := 60 }
/-- § 237 Abs. 4. -/
def marriageLessRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 238 Abs. 1. -/
def stalkingRange : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 238 Abs. 2. -/
def stalkingSevereRange : Range := { minMonths := 3, maxMonths := 60 }
/-- § 238 Abs. 3. -/
def stalkingDeathRange : Range := { minMonths := 12, maxMonths := 120 }
/-- § 241a Abs. 1. -/
def denunciationRange : Range := { maxMonths := 60, fineMaxRates := some 360 }
/-- § 241a Abs. 4. -/
def denunciationSevereRange : Range := { minMonths := 12, maxMonths := 120 }

structure Act where
  actor : String
  /-- Vorsatz. -/
  intent : Evidence := .unknown
  -- §§ 233b, 239c
  convictedTrafficking : Evidence := .unknown
  convictedHostage : Evidence := .unknown
  -- § 234b
  officialActor : Evidence := .unknown
  stateBacked : Evidence := .unknown
  abducts : Evidence := .unknown
  informationRefused : Evidence := .unknown
  victimTakenByState : Evidence := .unknown
  fateConcealed : Evidence := .unknown
  informationRefusedAboutOther : Evidence := .unknown
  removedFromProtection : Evidence := .unknown
  lessSerious : Evidence := .unknown
  -- § 237
  violenceOrThreat : Evidence := .unknown
  guile : Evidence := .unknown
  forcedToMarry : Evidence := .unknown
  reprehensible : Evidence := .unknown
  purposeForcedMarriage : Evidence := .unknown
  abroadMeasure : Evidence := .unknown
  setsOut : Evidence := .unknown
  -- § 238
  otherPerson : Evidence := .unknown
  unauthorised : Evidence := .unknown
  suitedToAffectLife : Evidence := .unknown
  repeated : Evidence := .unknown
  seeksProximity : Evidence := .unknown
  attemptsContact : Evidence := .unknown
  dataMisuse : Evidence := .unknown
  ordersGoods : Evidence := .unknown
  causesContactByThirds : Evidence := .unknown
  threatens : Evidence := .unknown
  dataOffence : Evidence := .unknown
  spreadsImage : Evidence := .unknown
  spreadsFalseContent : Evidence := .unknown
  comparableAct : Evidence := .unknown
  healthDamage : Evidence := .unknown
  dangerOfDeath : Evidence := .unknown
  manyActsSixMonths : Evidence := .unknown
  spywareUsed : Evidence := .unknown
  imageFromDataOffence : Evidence := .unknown
  contentFromDataOffence : Evidence := .unknown
  actorOver21 : Evidence := .unknown
  victimUnder16 : Evidence := .unknown
  otherSevere : Evidence := .unknown
  ruleRebutted : Evidence := .unknown
  deathCaused : Evidence := .unknown
  /-- Wenigstens Fahrlässigkeit hinsichtlich der Todesfolge (§ 18). -/
  negligentAsToDeath : Evidence := .unknown
  -- § 241a
  reports : Evidence := .unknown
  suspects : Evidence := .unknown
  communicates : Evidence := .unknown
  exposedToPersecution : Evidence := .unknown
  politicalReasons : Evidence := .unknown
  contraryToRuleOfLaw : Evidence := .unknown
  harmBodyOrLife : Evidence := .unknown
  deprivedOfLiberty : Evidence := .unknown
  harmLivelihood : Evidence := .unknown
  untrueClaim : Evidence := .unknown
  intentToHarm : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.vors (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s

-- §§ 233b, 239c (Kann-Vorschriften: nur die Voraussetzung)
def Act.supervision233b (h : Act) (s : String) : Guard :=
  f "Verurteilung wegen einer Tat nach §§ 232, 232a Abs. 1 bis 5, § 232b, § 233 Abs. 1 bis 4 oder § 233a" h.convictedTrafficking s
def Act.supervision239c (h : Act) (s : String) : Guard :=
  f "Verurteilung wegen einer Tat nach § 239a oder § 239b" h.convictedHostage s

-- § 234b
def Act.stateActor (h : Act) (s : String) : Guard := .any [
  f "Handeln als Amtsträger" h.officialActor s,
  f "Handeln im Auftrag oder mit Billigung eines Staates" h.stateBacked s]
def Act.nr1_234b (h : Act) (s : String) : Guard := .all [
  f "Entführen oder sonstiges Berauben der körperlichen Freiheit" h.abducts s,
  f "Im Weiteren wird die Auskunft über Schicksal oder Verbleib verweigert" h.informationRefused s]
def Act.nr2_234b (h : Act) (s : String) : Guard := .all [
  .any [f "Verschleiern von Schicksal oder Verbleib" h.fateConcealed s,
        f "Verweigern der Auskunft darüber" h.informationRefusedAboutOther s],
  f "Die Person ist von einem Amtsträger oder im Auftrag oder mit Billigung eines Staates entführt oder der Freiheit beraubt worden" h.victimTakenByState s]
def Act.protection234b (h : Act) (s : String) : Guard :=
  f "Die Person wird dadurch dem Schutz des Gesetzes entzogen" h.removedFromProtection s
def Act.disappearance234b (h : Act) (s : String) : Guard := .all [h.vors s, h.stateActor s,
  .any [h.nr1_234b s, h.nr2_234b s], h.protection234b s]
def Act.less234b (h : Act) (s : String) : Guard := .all [h.disappearance234b s,
  f "Minder schwerer Fall" h.lessSerious s]
def Act.range234b (h : Act) : Range := if h.lessSerious == .yes then disappearanceLessRange else disappearanceRange

-- § 237
def Act.means237 (h : Act) (s : String) : Guard :=
  f "Gewalt oder Drohung mit einem empfindlichen Übel" h.violenceOrThreat s
def Act.reprehensible237 (h : Act) (s : String) : Guard :=
  f "Anwendung der Gewalt oder Androhung des Übels ist zu dem angestrebten Zweck verwerflich" h.reprehensible s
def Act.core237 (h : Act) (s : String) : Guard := .all [h.vors s, h.means237 s, h.reprehensible237 s]
def Act.coercion237 (h : Act) (s : String) : Guard := .all [h.core237 s,
  f "Der Mensch wird zur Eingehung der Ehe genötigt" h.forcedToMarry s]
def Act.core237b (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Zur Begehung einer Tat nach Absatz 1" h.purposeForcedMarriage s,
  .any [f "Gewalt oder Drohung mit einem empfindlichen Übel" h.violenceOrThreat s, f "List" h.guile s]]
def Act.abroad237 (h : Act) (s : String) : Guard := .all [h.core237b s,
  f "Verbringen, Veranlassen sich dorthin zu begeben oder Abhalten von der Rückkehr (Gebiet außerhalb des Geltungsbereichs)" h.abroadMeasure s]
def Act.attempt237 (h : Act) (s : String) : Guard := .all [
  f "Unmittelbares Ansetzen" h.setsOut s,
  .any [.all [h.core237 s, .neg (f "Der Mensch wird zur Eingehung der Ehe genötigt" h.forcedToMarry s)],
        .all [h.core237b s, .neg (f "Verbringen oder Abhalten ist erfolgt" h.abroadMeasure s)]]]
def Act.less237 (h : Act) (s : String) : Guard := .all [.any [h.coercion237 s, h.abroad237 s],
  f "Minder schwerer Fall" h.lessSerious s]

-- § 238
def Act.basis238 (h : Act) (s : String) : Guard := .all [
  f "Einer anderen Person wird nachgestellt" h.otherPerson s,
  f "Unbefugt" h.unauthorised s,
  f "In einer Weise, die geeignet ist, die Lebensgestaltung nicht unerheblich zu beeinträchtigen" h.suitedToAffectLife s,
  f "Wiederholt" h.repeated s]
def Act.nr1 (h : Act) (s : String) : Guard := f "Aufsuchen der räumlichen Nähe (Nr. 1)" h.seeksProximity s
def Act.nr2 (h : Act) (s : String) : Guard := f "Versuch, über Kommunikationsmittel oder Dritte Kontakt herzustellen (Nr. 2)" h.attemptsContact s
def Act.nr3a (h : Act) (s : String) : Guard := f "Aufgeben von Bestellungen von Waren oder Dienstleistungen (Nr. 3 Buchstabe a)" h.ordersGoods s
def Act.nr3b (h : Act) (s : String) : Guard := f "Veranlassen Dritter, Kontakt aufzunehmen (Nr. 3 Buchstabe b)" h.causesContactByThirds s
def Act.nr3 (h : Act) (s : String) : Guard := .all [
  f "Missbräuchliche Verwendung von personenbezogenen Daten (Nr. 3)" h.dataMisuse s, .any [h.nr3a s, h.nr3b s]]
def Act.nr4 (h : Act) (s : String) : Guard := f "Bedrohung mit der Verletzung von Leben, körperlicher Unversehrtheit, Gesundheit oder Freiheit (Nr. 4)" h.threatens s
def Act.nr5 (h : Act) (s : String) : Guard := f "Tat nach § 202a, § 202b oder § 202c zulasten der Person oder Nahestehender (Nr. 5)" h.dataOffence s
def Act.nr6 (h : Act) (s : String) : Guard := f "Verbreiten oder öffentliches Zugänglichmachen einer Abbildung (Nr. 6)" h.spreadsImage s
def Act.nr7 (h : Act) (s : String) : Guard := f "Verbreiten eines herabwürdigenden Inhalts unter Vortäuschung der Urheberschaft (Nr. 7)" h.spreadsFalseContent s
def Act.nr8 (h : Act) (s : String) : Guard := f "Mit den Nummern 1 bis 7 vergleichbare Handlung (Nr. 8)" h.comparableAct s
def Act.nr1to7 (h : Act) (s : String) : Guard := .any [h.nr1 s, h.nr2 s, h.nr3 s, h.nr4 s, h.nr5 s, h.nr6 s, h.nr7 s]
def Act.stalking238 (h : Act) (s : String) : Guard := .all [h.vors s, h.basis238 s, .any [h.nr1to7 s, h.nr8 s]]
def Act.base238 (h : Act) (s : String) : Guard := .all [h.stalking238 s, h.nr1to7 s]
def Act.e1 (h : Act) (s : String) : Guard :=
  f "Gesundheitsschädigung des Opfers, eines Angehörigen oder einer nahestehenden Person verursacht (Nr. 1)" h.healthDamage s
def Act.e2 (h : Act) (s : String) : Guard :=
  f "Gefahr des Todes oder einer schweren Gesundheitsschädigung herbeigeführt (Nr. 2)" h.dangerOfDeath s
def Act.e3 (h : Act) (s : String) : Guard :=
  f "Vielzahl von Tathandlungen über einen Zeitraum von mindestens sechs Monaten (Nr. 3)" h.manyActsSixMonths s
def Act.e4 (h : Act) (s : String) : Guard := .all [h.nr5 s,
  f "Einsatz eines Computerprogramms, dessen Zweck das digitale Ausspähen anderer Personen ist (Nr. 4)" h.spywareUsed s]
def Act.e5 (h : Act) (s : String) : Guard := .all [h.nr5 s, h.nr6 s,
  f "Verwendung einer durch die Tat nach Nummer 5 erlangten Abbildung (Nr. 5)" h.imageFromDataOffence s]
def Act.e6 (h : Act) (s : String) : Guard := .all [h.nr5 s, h.nr7 s,
  f "Verwendung eines durch die Tat nach Nummer 5 erlangten Inhalts (Nr. 6)" h.contentFromDataOffence s]
def Act.e7 (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist über einundzwanzig Jahre alt (Nr. 7)" h.actorOver21 s,
  f "Das Opfer ist unter sechzehn Jahre alt (Nr. 7)" h.victimUnder16 s]
def Act.example238 (h : Act) (s : String) : Guard := .any [h.e1 s, h.e2 s, h.e3 s, h.e4 s, h.e5 s, h.e6 s, h.e7 s]
def Act.rule238 (h : Act) (s : String) : Guard := .all [h.base238 s, h.example238 s,
  .neg (f "Die Regelwirkung ist widerlegt" h.ruleRebutted s)]
/-- Besonders schwerer Fall des Absatzes 1 Nummer 1 bis 7: Regelbeispiel oder sonstiger besonders schwerer Fall. -/
def Act.severe238 (h : Act) (s : String) : Guard := .all [h.base238 s,
  .any [f "Sonstiger besonders schwerer Fall" h.otherSevere s, .all [h.example238 s, .neg (f "Die Regelwirkung ist widerlegt" h.ruleRebutted s)]]]
/-- Erfolgsqualifikation: Tod durch die Tat und wenigstens Fahrlässigkeit (§ 18). -/
def Act.death238 (h : Act) (s : String) : Guard := .all [h.stalking238 s,
  f "Tod des Opfers, eines Angehörigen oder einer nahestehenden Person durch die Tat verursacht" h.deathCaused s,
  f "Wenigstens Fahrlässigkeit hinsichtlich der Todesfolge (§ 18)" h.negligentAsToDeath s]
def Act.range238 (h : Act) : Range :=
  if h.deathCaused == .yes then stalkingDeathRange
  else if (h.severe238 "").established then stalkingSevereRange else stalkingRange

-- § 241a
def Act.trigger241a (h : Act) (s : String) : Guard := .all [
  .any [f "Anzeige" h.reports s, f "Verdächtigung" h.suspects s],
  f "Aus politischen Gründen verfolgt zu werden" h.politicalReasons s]
def Act.rule241a (h : Act) (s : String) : Guard :=
  f "Im Widerspruch zu rechtsstaatlichen Grundsätzen durch Gewalt- oder Willkürmaßnahmen" h.contraryToRuleOfLaw s
def Act.harm241a (h : Act) (s : String) : Guard := .any [
  f "Schaden an Leib oder Leben" h.harmBodyOrLife s,
  f "Beraubung der Freiheit" h.deprivedOfLiberty s,
  f "Empfindliche Beeinträchtigung in beruflicher oder wirtschaftlicher Stellung" h.harmLivelihood s]
def Act.danger241a (h : Act) (s : String) : Guard := .all [h.rule241a s, h.harm241a s,
  f "Der andere wird der Gefahr politischer Verfolgung ausgesetzt" h.exposedToPersecution s]
def Act.denunciation1 (h : Act) (s : String) : Guard := .all [h.vors s, h.trigger241a s, h.danger241a s]
def Act.denunciation2 (h : Act) (s : String) : Guard := .all [h.vors s,
  f "Mitteilung über einen anderen gemacht oder übermittelt" h.communicates s, h.danger241a s]
def Act.attempt241a (h : Act) (s : String) : Guard := .all [
  f "Unmittelbares Ansetzen" h.setsOut s,
  .neg (f "Der andere wird der Gefahr politischer Verfolgung ausgesetzt" h.exposedToPersecution s),
  .any [.all [h.vors s, h.trigger241a s], .all [h.vors s, f "Mitteilung über einen anderen gemacht oder übermittelt" h.communicates s]]]
/-- Kann-Vorschrift: nur die Voraussetzungen werden geprüft, nicht die Ermessensausübung. -/
def Act.severe241a (h : Act) (s : String) : Guard := .all [
  .any [h.denunciation1 s, h.denunciation2 s],
  .any [f "Unwahre Behauptung in der Anzeige, Verdächtigung oder Mitteilung" h.untrueClaim s,
        f "Absicht, eine der bezeichneten Folgen herbeizuführen" h.intentToHarm s,
        f "Sonst ein besonders schwerer Fall" h.otherSevere s]]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  [b "stgb-233b" s233b "Das Gericht kann Führungsaufsicht anordnen (Ermessen; Voraussetzung: Verurteilung wegen einer Tat des Menschenhandels)" (h.supervision233b s233b),
   b "stgb-234b-a" s234bA "Handeln als Amtsträger oder im Auftrag oder mit Billigung eines Staates" (h.stateActor s234bA),
   b "stgb-234b-n1" s234bN1 "Entführen oder Berauben der Freiheit mit Auskunftsverweigerung" (h.nr1_234b s234bN1),
   b "stgb-234b-n2" s234bN2 "Verschleiern des Schicksals oder Verweigern der Auskunft über eine von staatlicher Seite entführte Person" (h.nr2_234b s234bN2),
   b "stgb-234b-t" s234bT "Die Person wird dem Schutz des Gesetzes entzogen" (h.protection234b s234bT),
   b "stgb-234b-r" s234bR (t "Verschwindenlassen von Personen" disappearanceRange) (h.disappearance234b s234bR),
   b "stgb-234b-l" s234bL (t "Verschwindenlassen, minder schwerer Fall" disappearanceLessRange) (h.less234b s234bL),
   b "stgb-237-a" s237A "Nötigung zur Eingehung der Ehe mit Gewalt oder Drohung" (h.coercion237 s237A),
   b "stgb-237-r" s237R (t "Zwangsheirat" marriageRange) (h.coercion237 s237R),
   b "stgb-237-v" s237V "Verwerflichkeit von Gewalt oder Drohung zum angestrebten Zweck" (.all [h.means237 s237V, h.reprehensible237 s237V]),
   b "stgb-237-b" s237B (t "Verbringen oder Abhalten zur Begehung einer Zwangsheirat" marriageRange) (h.abroad237 s237B),
   b "stgb-237-t" s237T "Der Versuch der Zwangsheirat ist strafbar" (h.attempt237 s237T),
   b "stgb-237-l" s237L (t "Zwangsheirat, minder schwerer Fall" marriageLessRange) (h.less237 s237L),
   b "stgb-238-h" s238H "Unbefugtes, wiederholtes Nachstellen in einer zur Beeinträchtigung der Lebensgestaltung geeigneten Weise" (h.basis238 s238H),
   b "stgb-238-r" s238R (t "Nachstellung" stalkingRange) (h.stalking238 s238R),
   b "stgb-238-n1" s238N1 "Aufsuchen der räumlichen Nähe" (h.nr1 s238N1),
   b "stgb-238-n2" s238N2 "Versuch der Kontaktherstellung über Kommunikationsmittel oder Dritte" (h.nr2 s238N2),
   b "stgb-238-n3" s238N3 "Missbräuchliche Verwendung personenbezogener Daten" (h.nr3 s238N3),
   b "stgb-238-n3a" s238N3a "Bestellungen von Waren oder Dienstleistungen aufgegeben" (h.nr3a s238N3a),
   b "stgb-238-n3b" s238N3b "Dritte zur Kontaktaufnahme veranlasst" (h.nr3b s238N3b),
   b "stgb-238-n4" s238N4 "Bedrohung mit der Verletzung von Leben, Unversehrtheit, Gesundheit oder Freiheit" (h.nr4 s238N4),
   b "stgb-238-n5" s238N5 "Tat nach § 202a, § 202b oder § 202c zulasten der Person oder Nahestehender" (h.nr5 s238N5),
   b "stgb-238-n6" s238N6 "Verbreiten oder Zugänglichmachen einer Abbildung" (h.nr6 s238N6),
   b "stgb-238-n7" s238N7 "Verbreiten eines herabwürdigenden Inhalts unter Vortäuschung der Urheberschaft" (h.nr7 s238N7),
   b "stgb-238-n8" s238N8 "Mit den Nummern 1 bis 7 vergleichbare Handlung" (h.nr8 s238N8),
   b "stgb-238-s" s238S (t "Nachstellung, besonders schwerer Fall" stalkingSevereRange) (h.severe238 s238S),
   b "stgb-238-x" s238X "Regelbeispiel eines besonders schweren Falls ohne widerlegte Regelwirkung" (h.rule238 s238X),
   b "stgb-238-e1" s238E1 "Gesundheitsschädigung verursacht" (.all [h.base238 s238E1, h.e1 s238E1]),
   b "stgb-238-e2" s238E2 "In Gefahr des Todes oder einer schweren Gesundheitsschädigung gebracht" (.all [h.base238 s238E2, h.e2 s238E2]),
   b "stgb-238-e3" s238E3 "Vielzahl von Tathandlungen über mindestens sechs Monate" (.all [h.base238 s238E3, h.e3 s238E3]),
   b "stgb-238-e4" s238E4 "Einsatz eines Ausspähprogramms" (.all [h.base238 s238E4, h.e4 s238E4]),
   b "stgb-238-e5" s238E5 "Verwendung einer durch Ausspähen erlangten Abbildung" (.all [h.base238 s238E5, h.e5 s238E5]),
   b "stgb-238-e6" s238E6 "Verwendung eines durch Ausspähen erlangten Inhalts" (.all [h.base238 s238E6, h.e6 s238E6]),
   b "stgb-238-e7" s238E7 "Täter über einundzwanzig Jahre, Opfer unter sechzehn Jahre" (.all [h.base238 s238E7, h.e7 s238E7]),
   b "stgb-238-d" s238D "Tod des Opfers oder einer nahestehenden Person durch die Tat bei wenigstens Fahrlässigkeit" (h.death238 s238D),
   b "stgb-238-dr" s238DR (t "Nachstellung mit Todesfolge" stalkingDeathRange) (h.death238 s238DR),
   b "stgb-239c" s239c "Das Gericht kann Führungsaufsicht anordnen (Ermessen; Voraussetzung: Verurteilung wegen Geiselnahme)" (h.supervision239c s239c),
   b "stgb-241a-a" s241aA "Anzeige oder Verdächtigung aus politischen Gründen" (h.trigger241a s241aA),
   b "stgb-241a-h" s241aH "Gewalt- oder Willkürmaßnahmen im Widerspruch zu rechtsstaatlichen Grundsätzen" (h.rule241a s241aH),
   b "stgb-241a-d" s241aD "Schaden an Leib oder Leben, Freiheitsberaubung oder empfindliche berufliche oder wirtschaftliche Beeinträchtigung" (h.harm241a s241aD),
   b "stgb-241a-r" s241aR (t "Politische Verdächtigung" denunciationRange) (h.denunciation1 s241aR),
   b "stgb-241a-b" s241aB (t "Politische Verdächtigung durch Mitteilung" denunciationRange) (h.denunciation2 s241aB),
   b "stgb-241a-t" s241aT "Der Versuch der politischen Verdächtigung ist strafbar" (h.attempt241a s241aT),
   b "stgb-241a-s" s241aS "Voraussetzungen eines besonders schweren Falls der politischen Verdächtigung" (h.severe241a s241aS),
   b "stgb-241a-sr" s241aSR (t "Politische Verdächtigung, besonders schwerer Fall (Kann)" denunciationSevereRange) (h.severe241a s241aSR)]

namespace Examples

def base : Act := { actor := "Jonas Keller" }
def trafficking : Act := { base with convictedTrafficking := .yes }
def hostage : Act := { base with convictedHostage := .yes }
/-- Ein Amtsträger lässt eine Person verschwinden und verweigert jede Auskunft. -/
def vanish : Act := { base with intent := .yes, officialActor := .yes, stateBacked := .no, abducts := .yes, informationRefused := .yes, victimTakenByState := .no, fateConcealed := .no, informationRefusedAboutOther := .no, removedFromProtection := .yes, lessSerious := .no }
/-- Ein Täter nötigt eine Frau mit Gewalt zur Ehe. -/
def forced : Act := { base with intent := .yes, violenceOrThreat := .yes, reprehensible := .yes, forcedToMarry := .yes, guile := .no, purposeForcedMarriage := .no, abroadMeasure := .no, setsOut := .no, lessSerious := .no }
/-- Der Täter lockt die Tochter mit List in das Ausland, um sie dort zu verheiraten. -/
def abroad : Act := { base with intent := .yes, purposeForcedMarriage := .yes, violenceOrThreat := .no, guile := .yes, abroadMeasure := .yes, forcedToMarry := .no, reprehensible := .unknown, setsOut := .no, lessSerious := .no }
/-- Beharrliches Aufsuchen der Nähe. -/
def stalk : Act := { base with intent := .yes, otherPerson := .yes, unauthorised := .yes, suitedToAffectLife := .yes, repeated := .yes, seeksProximity := .yes, ruleRebutted := .no, otherSevere := .no, deathCaused := .no, negligentAsToDeath := .no }
def severeStalk : Act := { stalk with healthDamage := .yes }
/-- Denunziation: Der Täter zeigt einen Oppositionellen im Ausland an. -/
def denounce : Act := { base with intent := .yes, reports := .yes, suspects := .no, politicalReasons := .yes, contraryToRuleOfLaw := .yes, harmBodyOrLife := .yes, deprivedOfLiberty := .no, harmLivelihood := .no, exposedToPersecution := .yes, communicates := .no, setsOut := .no, untrueClaim := .no, intentToHarm := .no, otherSevere := .no }

theorem supervision_and_disappearance_need_a_conviction_the_state_link_and_the_removal_from_legal_protection :
    (trafficking.supervision233b s233b).established ∧
    (({ trafficking with convictedTrafficking := .no } : Act).supervision233b s233b).established == false ∧
    (({ trafficking with convictedTrafficking := .unknown } : Act).supervision233b s233b).established == false ∧
    (hostage.supervision239c s239c).established ∧
    (({ hostage with convictedHostage := .no } : Act).supervision239c s239c).established == false ∧
    (vanish.disappearance234b s234bR).established ∧
    (({ vanish with officialActor := .no } : Act).disappearance234b s234bR).established == false ∧
    (({ vanish with officialActor := .no, stateBacked := .yes } : Act).disappearance234b s234bR).established ∧
    (({ vanish with informationRefused := .no } : Act).disappearance234b s234bR).established == false ∧
    (({ vanish with abducts := .no, victimTakenByState := .yes, fateConcealed := .yes } : Act).disappearance234b s234bR).established ∧
    (({ vanish with abducts := .no, victimTakenByState := .no, fateConcealed := .yes } : Act).disappearance234b s234bR).established == false ∧
    (({ vanish with removedFromProtection := .no } : Act).disappearance234b s234bR).established == false ∧
    (({ vanish with intent := .no } : Act).disappearance234b s234bR).established == false ∧
    vanish.range234b == disappearanceRange ∧
    ({ vanish with lessSerious := .yes } : Act).range234b == disappearanceLessRange ∧
    (({ vanish with lessSerious := .yes } : Act).less234b s234bL).established ∧
    (vanish.less234b s234bL).established == false ∧
    disappearanceRange.valid ∧ disappearanceLessRange.valid := by
  decide +kernel

theorem forced_marriage_needs_a_reprehensible_means_and_the_attempt_covers_the_missing_result :
    (forced.coercion237 s237A).established ∧
    (({ forced with violenceOrThreat := .no } : Act).coercion237 s237A).established == false ∧
    (({ forced with reprehensible := .no } : Act).coercion237 s237A).established == false ∧
    (({ forced with reprehensible := .unknown } : Act).coercion237 s237A).established == false ∧
    (({ forced with forcedToMarry := .no } : Act).coercion237 s237A).established == false ∧
    (({ forced with intent := .no } : Act).coercion237 s237A).established == false ∧
    (({ forced with forcedToMarry := .no, setsOut := .yes } : Act).attempt237 s237T).established ∧
    (({ forced with forcedToMarry := .no, setsOut := .no } : Act).attempt237 s237T).established == false ∧
    (({ forced with setsOut := .yes } : Act).attempt237 s237T).established == false ∧
    (abroad.abroad237 s237B).established ∧
    (({ abroad with purposeForcedMarriage := .no } : Act).abroad237 s237B).established == false ∧
    (({ abroad with guile := .no } : Act).abroad237 s237B).established == false ∧
    (({ abroad with guile := .no, violenceOrThreat := .yes } : Act).abroad237 s237B).established ∧
    (({ abroad with abroadMeasure := .no } : Act).abroad237 s237B).established == false ∧
    (({ abroad with abroadMeasure := .no, setsOut := .yes } : Act).attempt237 s237T).established ∧
    (({ forced with lessSerious := .yes } : Act).less237 s237L).established ∧
    (forced.less237 s237L).established == false ∧
    marriageRange.valid ∧ marriageLessRange.valid := by
  decide +kernel

theorem stalking_needs_repetition_lack_of_authority_suitability_and_one_listed_act :
    (stalk.stalking238 s238R).established ∧
    (({ stalk with repeated := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with unauthorised := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with suitedToAffectLife := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with suitedToAffectLife := .unknown } : Act).stalking238 s238R).established == false ∧
    (({ stalk with otherPerson := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with intent := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with seeksProximity := .no } : Act).stalking238 s238R).established == false ∧
    (({ stalk with seeksProximity := .no, attemptsContact := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, dataMisuse := .yes, ordersGoods := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, dataMisuse := .yes, causesContactByThirds := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, dataMisuse := .no, ordersGoods := .yes } : Act).stalking238 s238R).established == false ∧
    (({ stalk with seeksProximity := .no, dataMisuse := .yes } : Act).stalking238 s238R).established == false ∧
    (({ stalk with seeksProximity := .no, threatens := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, dataOffence := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, spreadsImage := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, spreadsFalseContent := .yes } : Act).stalking238 s238R).established ∧
    (({ stalk with seeksProximity := .no, comparableAct := .yes } : Act).stalking238 s238R).established ∧
    stalkingRange.valid := by
  decide +kernel

theorem a_regular_example_makes_the_stalking_especially_severe_unless_rebutted_and_only_for_the_numbers_one_to_seven :
    (severeStalk.severe238 s238S).established ∧
    (severeStalk.rule238 s238X).established ∧
    (stalk.severe238 s238S).established == false ∧
    (({ severeStalk with ruleRebutted := .yes } : Act).severe238 s238S).established == false ∧
    (({ severeStalk with ruleRebutted := .yes, otherSevere := .yes } : Act).severe238 s238S).established ∧
    (({ severeStalk with ruleRebutted := .unknown } : Act).severe238 s238S).established == false ∧
    (({ severeStalk with seeksProximity := .no, comparableAct := .yes } : Act).severe238 s238S).established == false ∧
    (({ stalk with dangerOfDeath := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with manyActsSixMonths := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with spywareUsed := .yes } : Act).severe238 s238S).established == false ∧
    (({ stalk with dataOffence := .yes, spywareUsed := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with dataOffence := .yes, spreadsImage := .yes, imageFromDataOffence := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with dataOffence := .yes, spreadsFalseContent := .yes, contentFromDataOffence := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with actorOver21 := .yes, victimUnder16 := .yes } : Act).severe238 s238S).established ∧
    (({ stalk with actorOver21 := .yes, victimUnder16 := .no } : Act).severe238 s238S).established == false ∧
    (({ stalk with deathCaused := .yes, negligentAsToDeath := .yes } : Act).death238 s238D).established ∧
    (({ stalk with deathCaused := .yes, negligentAsToDeath := .no } : Act).death238 s238D).established == false ∧
    (({ stalk with deathCaused := .no, negligentAsToDeath := .yes } : Act).death238 s238D).established == false ∧
    (({ stalk with deathCaused := .yes, negligentAsToDeath := .yes, repeated := .no } : Act).death238 s238D).established == false ∧
    ({ stalk with deathCaused := .yes } : Act).range238 == stalkingDeathRange ∧
    severeStalk.range238 == stalkingSevereRange ∧ stalk.range238 == stalkingRange ∧
    stalkingSevereRange.valid ∧ stalkingDeathRange.valid := by
  decide +kernel

theorem political_denunciation_needs_the_danger_by_arbitrary_measures_and_the_severe_case_is_only_a_precondition :
    (denounce.denunciation1 s241aR).established ∧
    (({ denounce with reports := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with reports := .no, suspects := .yes } : Act).denunciation1 s241aR).established ∧
    (({ denounce with politicalReasons := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with contraryToRuleOfLaw := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with harmBodyOrLife := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with harmBodyOrLife := .no, harmLivelihood := .yes } : Act).denunciation1 s241aR).established ∧
    (({ denounce with exposedToPersecution := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with intent := .no } : Act).denunciation1 s241aR).established == false ∧
    (({ denounce with reports := .no, communicates := .yes } : Act).denunciation2 s241aB).established ∧
    (({ denounce with reports := .no, communicates := .no } : Act).denunciation2 s241aB).established == false ∧
    (({ denounce with exposedToPersecution := .no, setsOut := .yes } : Act).attempt241a s241aT).established ∧
    (({ denounce with exposedToPersecution := .no, setsOut := .no } : Act).attempt241a s241aT).established == false ∧
    (({ denounce with setsOut := .yes } : Act).attempt241a s241aT).established == false ∧
    (({ denounce with untrueClaim := .yes } : Act).severe241a s241aS).established ∧
    (({ denounce with intentToHarm := .yes } : Act).severe241a s241aS).established ∧
    (({ denounce with otherSevere := .yes } : Act).severe241a s241aS).established ∧
    (denounce.severe241a s241aS).established == false ∧
    (({ denounce with untrueClaim := .yes, exposedToPersecution := .no } : Act).severe241a s241aS).established == false ∧
    denunciationRange.valid ∧ denunciationSevereRange.valid := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Zwangslage, Merkmale der Tat, Folgen, Regelwirkung und Verurteilung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "233b-supervision" "Der Täter ist wegen Menschenhandels verurteilt; das Gericht kann Führungsaufsicht anordnen." trafficking,
  demo "233b-other" "Der Täter ist nicht wegen einer Tat des Menschenhandels verurteilt." { trafficking with convictedTrafficking := .no },
  demo "239c-supervision" "Der Täter ist wegen Geiselnahme verurteilt; das Gericht kann Führungsaufsicht anordnen." hostage,
  demo "239c-other" "Der Täter ist nicht wegen Geiselnahme verurteilt." { hostage with convictedHostage := .no },
  demo "234b-nr1" "Ein Amtsträger entführt eine Person und verweigert jede Auskunft über ihr Schicksal." vanish,
  demo "234b-nr2" "Im Auftrag eines Staates wird das Schicksal einer von staatlicher Seite entführten Person verschleiert." { vanish with officialActor := .no, stateBacked := .yes, abducts := .no, informationRefused := .no, victimTakenByState := .yes, fateConcealed := .yes },
  demo "234b-less" "Das Verschwindenlassen ist ein minder schwerer Fall." { vanish with lessSerious := .yes },
  demo "234b-private" "Ein Privatmann ohne staatlichen Auftrag sperrt eine Person ein." { vanish with officialActor := .no },
  demo "234b-protection" "Die Person bleibt unter dem Schutz des Gesetzes." { vanish with removedFromProtection := .no },
  demo "237-abs1" "Ein Vater nötigt seine Tochter mit Gewalt zur Eheschließung." forced,
  demo "237-abs2" "Der Täter lockt die Tochter mit List in das Ausland, um sie dort zur Ehe zu zwingen." abroad,
  demo "237-attempt" "Der Täter setzt zur Nötigung an, die Tochter heiratet aber nicht." { forced with forcedToMarry := .no, setsOut := .yes },
  demo "237-less" "Die Zwangsheirat ist ein minder schwerer Fall." { forced with lessSerious := .yes },
  demo "237-not-reprehensible" "Die Drohung ist zu dem angestrebten Zweck nicht verwerflich." { forced with reprehensible := .no },
  demo "238-proximity" "Der Täter sucht wiederholt die Nähe seiner früheren Partnerin auf." stalk,
  demo "238-contact" "Der Täter versucht wiederholt über Messenger und Dritte Kontakt herzustellen." { stalk with seeksProximity := .no, attemptsContact := .yes },
  demo "238-data" "Der Täter bestellt unter dem Namen der Frau Waren und lässt Dritte Kontakt zu ihr aufnehmen." { stalk with seeksProximity := .no, dataMisuse := .yes, ordersGoods := .yes, causesContactByThirds := .yes },
  demo "238-threat" "Der Täter droht der Frau und ihrem Kind wiederholt mit Gewalt." { stalk with seeksProximity := .no, threatens := .yes },
  demo "238-comparable" "Der Täter nimmt eine mit den Nummern 1 bis 7 vergleichbare Handlung vor." { stalk with seeksProximity := .no, comparableAct := .yes },
  demo "238-spyware" "Der Täter spioniert mit einem Ausspähprogramm das Telefon der Frau aus." { stalk with seeksProximity := .no, dataOffence := .yes, spywareUsed := .yes },
  demo "238-image" "Der Täter verbreitet ein durch Ausspähen erlangtes Bild der Frau." { stalk with seeksProximity := .no, dataOffence := .yes, spreadsImage := .yes, imageFromDataOffence := .yes },
  demo "238-content" "Der Täter verbreitet unter ihrem Namen herabwürdigende, aus ihrem Konto erlangte Inhalte." { stalk with seeksProximity := .no, dataOffence := .yes, spreadsFalseContent := .yes, contentFromDataOffence := .yes },
  demo "238-health" "Die Frau erleidet durch die Nachstellung eine Gesundheitsschädigung." severeStalk,
  demo "238-danger" "Die Nachstellung bringt das Opfer in Lebensgefahr." { stalk with dangerOfDeath := .yes },
  demo "238-long" "Der Täter stellt dem Opfer über sieben Monate hinweg mit vielen Handlungen nach." { stalk with manyActsSixMonths := .yes },
  demo "238-child" "Ein Erwachsener stellt einem fünfzehnjährigen Mädchen nach." { stalk with actorOver21 := .yes, victimUnder16 := .yes },
  demo "238-rebutted" "Trotz Regelbeispiel ist die Regelwirkung widerlegt." { severeStalk with ruleRebutted := .yes },
  demo "238-death" "Das Opfer nimmt sich infolge der Nachstellung das Leben; der Täter handelte fahrlässig." { stalk with deathCaused := .yes, negligentAsToDeath := .yes },
  demo "238-no-negligence" "Der Tod des Opfers war dem Täter nicht einmal fahrlässig anzulasten." { stalk with deathCaused := .yes, negligentAsToDeath := .no },
  demo "238-once" "Der Täter sucht die Nähe nur ein einziges Mal auf." { stalk with repeated := .no },
  demo "238-authorised" "Der Täter handelt befugt (etwa im Rahmen eines Umgangsrechts)." { stalk with unauthorised := .no },
  demo "238-not-suited" "Das Verhalten ist nicht geeignet, die Lebensgestaltung zu beeinträchtigen." { stalk with suitedToAffectLife := .no },
  demo "241a-report" "Der Täter zeigt einen Oppositionellen bei einer Geheimpolizei an, die Folter und Haft droht." denounce,
  demo "241a-communication" "Der Täter übermittelt der Geheimpolizei eine Mitteilung über einen Journalisten." { denounce with reports := .no, communicates := .yes },
  demo "241a-attempt" "Die Anzeige wird abgeschickt, erreicht die Behörde aber nicht." { denounce with exposedToPersecution := .no, setsOut := .yes },
  demo "241a-severe-untrue" "Die Anzeige enthält eine unwahre Behauptung." { denounce with untrueClaim := .yes },
  demo "241a-severe-intent" "Der Täter handelt in der Absicht, dass der andere verhaftet wird." { denounce with intentToHarm := .yes },
  demo "241a-no-danger" "Der andere wird keiner Gefahr politischer Verfolgung ausgesetzt." { denounce with exposedToPersecution := .no },
  demo "241a-rule-of-law" "Dem anderen droht ein ordentliches rechtsstaatliches Verfahren." { denounce with contraryToRuleOfLaw := .no }
]

end Examples

def package : Package := ⟨"personal-freedom-two",
  "Führungsaufsicht, Verschleppung durch staatliche Stellen, Zwangsheirat, Nachstellung und politische Verdächtigung nach §§ 233b, 234b, 237, 238, 239c und 241a StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PersonalFreedomTwo
