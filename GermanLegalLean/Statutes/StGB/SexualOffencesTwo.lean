import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.SexualOffencesTwo

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s174_1s1 := "stgb.174.1.1.protected-persons-sexual-acts-three-months-to-five-years"
abbrev s174_1n1 := "stgb.174.1.1.1.person-under-eighteen-entrusted-for-upbringing-or-care"
abbrev s174_1n2 := "stgb.174.1.1.2.person-under-eighteen-subordinate-with-abuse-of-dependence"
abbrev s174_1n3 := "stgb.174.1.1.3.person-under-eighteen-descendant-of-the-actor-or-the-partner"
abbrev s174_1s2 := "stgb.174.1.2.inducing-the-protected-person-towards-a-third-person"
abbrev s174_2s1 := "stgb.174.2.1.institution-staff-sexual-acts-three-months-to-five-years"
abbrev s174_2n1 := "stgb.174.2.1.1.person-under-sixteen-in-the-institution"
abbrev s174_2n2 := "stgb.174.2.1.2.person-under-eighteen-in-the-institution-exploiting-the-position"
abbrev s174_2s2 := "stgb.174.2.2.inducing-the-person-in-the-institution-towards-a-third-person"
abbrev s174_3 := "stgb.174.3.1.acts-before-the-protected-person-up-to-three-years-or-fine"
abbrev s174_3n1 := "stgb.174.3.1.1.acts-before-the-protected-person-to-arouse"
abbrev s174_3n2 := "stgb.174.3.1.2.inducing-the-protected-person-to-act-before-the-actor"
abbrev s174_4 := "stgb.174.4.1.attempt-is-punishable"
abbrev s174_5 := "stgb.174.5.1.court-may-refrain-from-punishment-where-the-wrong-is-slight"
abbrev s174a_1 := "stgb.174a.1.1.detained-person-entrusted-abuse-of-position"
abbrev s174a_2 := "stgb.174a.2.1.person-in-a-care-institution-exploiting-illness-or-need"
abbrev s174a_3 := "stgb.174a.3.1.attempt-is-punishable"
abbrev s174b_1 := "stgb.174b.1.1.official-in-proceedings-abuses-the-dependence"
abbrev s174b_2 := "stgb.174b.2.1.attempt-is-punishable"
abbrev s174c_1 := "stgb.174c.1.1.person-entrusted-for-counselling-treatment-or-care-abuse-of-the-relationship"
abbrev s174c_2 := "stgb.174c.2.1.person-entrusted-for-psychotherapeutic-treatment"
abbrev s174c_3 := "stgb.174c.3.1.attempt-is-punishable"
abbrev s176_1 := "stgb.176.1.1.sexual-abuse-of-children-not-under-one-year"
abbrev s176_n1 := "stgb.176.1.1.1.sexual-act-on-a-child-or-let-it-be-done-to-the-actor"
abbrev s176_n2 := "stgb.176.1.1.2.inducing-a-child-towards-a-third-person"
abbrev s176_n3 := "stgb.176.1.1.3.offering-or-promising-to-refer-a-child"
abbrev s176_2 := "stgb.176.2.1.court-may-refrain-from-punishment-for-consensual-acts-close-in-age"
abbrev s176a_1 := "stgb.176a.1.1.sexual-abuse-without-contact-six-months-to-ten-years"
abbrev s176a_n1 := "stgb.176a.1.1.1.acts-before-a-child"
abbrev s176a_n2 := "stgb.176a.1.1.2.inducing-a-child-to-act-unless-covered-by-section-176"
abbrev s176a_n3 := "stgb.176a.1.1.3.influencing-a-child-by-pornographic-content-or-speech"
abbrev s176a_2 := "stgb.176a.2.1.offering-or-agreeing-to-an-offence-under-paragraph-one"
abbrev s176a_3s1 := "stgb.176a.3.1.attempt-punishable-for-numbers-one-and-two"
abbrev s176a_3s2 := "stgb.176a.3.2.attempt-for-number-three-only-where-the-actor-wrongly-assumes-a-child"
abbrev s176b_1 := "stgb.176b.1.1.influencing-a-child-by-content-to-prepare-abuse"
abbrev s176b_n1 := "stgb.176b.1.1.1.purpose-to-bring-the-child-to-sexual-acts"
abbrev s176b_n2 := "stgb.176b.1.1.2.purpose-to-commit-an-offence-under-section-184b"
abbrev s176b_2 := "stgb.176b.2.1.offering-or-agreeing-to-an-offence-under-paragraph-one"
abbrev s176b_3 := "stgb.176b.3.1.attempt-only-where-the-actor-wrongly-assumes-a-child"
abbrev s176c_1 := "stgb.176c.1.1.aggravated-abuse-not-under-two-years"
abbrev s176c_n1 := "stgb.176c.1.1.1.convicted-of-such-an-offence-within-the-last-five-years"
abbrev s176c_n2 := "stgb.176c.1.1.2.actor-at-least-eighteen-and-penetrating-acts"
abbrev s176c_n2a := "stgb.176c.1.1.2.a.penetrating-acts-with-the-child"
abbrev s176c_n2b := "stgb.176c.1.1.2.b.inducing-the-child-to-penetrating-acts-with-a-third-person"
abbrev s176c_n3 := "stgb.176c.1.1.3.offence-committed-jointly-by-several"
abbrev s176c_n4 := "stgb.176c.1.1.4.child-endangered-in-health-or-development"
abbrev s176c_2 := "stgb.176c.2.1.intent-to-make-the-act-the-subject-of-pornographic-content"
abbrev s176c_3 := "stgb.176c.3.1.severe-mistreatment-or-danger-of-death-not-under-five-years"
abbrev s176c_4s1 := "stgb.176c.4.1.time-in-custody-is-not-counted-in-the-five-years"
abbrev s176c_4s2 := "stgb.176c.4.2.foreign-judgment-equals-a-domestic-one"
abbrev s176d := "stgb.176d.1.death-at-least-recklessly-caused-by-the-abuse"
abbrev s176e_1 := "stgb.176e.1.1.distributing-instructions-up-to-three-years-or-fine"
abbrev s176e_2 := "stgb.176e.2.1.same-penalty-for-distributing-or-giving-instructions-with-purpose"
abbrev s176e_2n1 := "stgb.176e.2.1.1.distributing-or-making-public-a-suitable-content"
abbrev s176e_2n2 := "stgb.176e.2.1.2.giving-an-instruction-in-public-or-in-an-assembly"
abbrev s176e_3 := "stgb.176e.3.1.retrieving-or-possessing-instructions-up-to-two-years-or-fine"
abbrev s176e_4 := "stgb.176e.4.1.paragraph-three-does-not-apply-to-acts-serving-listed-duties"
abbrev s176e_4n1 := "stgb.176e.4.1.1.state-tasks"
abbrev s176e_4n2 := "stgb.176e.4.1.2.tasks-under-agreements-with-a-competent-state-body"
abbrev s176e_4n3 := "stgb.176e.4.1.3.official-or-professional-duties"
abbrev s176e_5 := "stgb.176e.5.1.paragraphs-one-and-three-do-not-apply-to-official-investigation-acts"
abbrev s176e_5n1 := "stgb.176e.5.1.1.no-child-pornographic-content-is-made-accessible"
abbrev s176e_5n2 := "stgb.176e.5.1.2.clarification-otherwise-hopeless-or-substantially-harder"
abbrev s176e_6s1 := "stgb.176e.6.1.objects-of-an-offence-under-paragraph-three-are-forfeited"
abbrev s176e_6s2 := "stgb.176e.6.2.section-74a-applies"

structure Act where
  actor : String
  -- Gemeinsame Merkmale
  intent : Evidence := .unknown
  sexualAct : Evidence := .unknown
  performs : Evidence := .unknown
  inducesThird : Evidence := .unknown
  victimAge : Option Nat := none
  actorAge : Option Nat := none
  resolve : Evidence := .unknown
  immediate : Evidence := .unknown
  completed : Evidence := .unknown
  -- § 174
  entrusted : Evidence := .unknown
  subordinate : Evidence := .unknown
  abusesDependence : Evidence := .unknown
  descendant : Evidence := .unknown
  institutionStaff : Evidence := .unknown
  institutionRelation : Evidence := .unknown
  exploitsStanding : Evidence := .unknown
  actsBefore : Evidence := .unknown
  arousal : Evidence := .unknown
  inducesBefore : Evidence := .unknown
  lowWrong : Evidence := .unknown
  -- § 174a
  detained : Evidence := .unknown
  entrustedSupervision : Evidence := .unknown
  abusesStanding : Evidence := .unknown
  inFacility : Evidence := .unknown
  entrustedCare : Evidence := .unknown
  exploitsIllness : Evidence := .unknown
  -- § 174b
  officialInProceedings : Evidence := .unknown
  abusesProceedingDependence : Evidence := .unknown
  subjectOfProceeding : Evidence := .unknown
  -- § 174c
  entrustedTreatment : Evidence := .unknown
  abusesRelationship : Evidence := .unknown
  psychotherapy : Evidence := .unknown
  abusesTreatment : Evidence := .unknown
  -- § 176
  offersChild : Evidence := .unknown
  consensual : Evidence := .unknown
  ageGapSmall : Evidence := .unknown
  developmentGapSmall : Evidence := .unknown
  exploitsLack : Evidence := .unknown
  -- § 176a
  actBeforeChild : Evidence := .unknown
  inducesChildActs : Evidence := .unknown
  coveredBy176 : Evidence := .unknown
  influencesByPornContent : Evidence := .unknown
  agrees : Evidence := .unknown
  assumesChild : Evidence := .unknown
  attemptNr12 : Evidence := .unknown
  -- § 176b
  influencesByContent : Evidence := .unknown
  purposeBringChild : Evidence := .unknown
  purposeContentOffence : Evidence := .unknown
  -- § 176c
  priorConviction : Evidence := .unknown
  priorElapsedMonths : Option Nat := none
  custodied : Evidence := .unknown
  custodyMonths : Nat := 0
  jointly : Evidence := .unknown
  dangersChild : Evidence := .unknown
  penetration : Evidence := .unknown
  inducesPenetration : Evidence := .unknown
  intendsPornContent : Evidence := .unknown
  participant : Evidence := .unknown
  severeMistreatment : Evidence := .unknown
  dangerOfDeath : Evidence := .unknown
  foreignJudged : Evidence := .unknown
  foreignWouldBe : Evidence := .unknown
  -- § 176d
  deathCaused : Evidence := .unknown
  deathReckless : Evidence := .unknown
  -- § 176e
  contentIs : Evidence := .unknown
  distributes : Evidence := .unknown
  suitedAsInstruction : Evidence := .unknown
  meantToPromote : Evidence := .unknown
  purposeToPromote : Evidence := .unknown
  givesInstruction : Evidence := .unknown
  retrieves : Evidence := .unknown
  exclusiveState : Evidence := .unknown
  exclusiveAgreed : Evidence := .unknown
  exclusiveDuty : Evidence := .unknown
  officialInvestigation : Evidence := .unknown
  noCsamDistributed : Evidence := .unknown
  investigationHopeless : Evidence := .unknown
  objectConcerned : Evidence := .unknown
  objectOfThird : Evidence := .unknown
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

/-- Alter in Jahren unter der Grenze; ohne Angabe nie erfüllt. -/
def below (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (a < limit) | none => false
/-- Alter in Jahren mindestens an der Grenze; ohne Angabe nie erfüllt. -/
def atLeast (limit : Nat) (age : Option Nat) : Bool := match age with | some a => decide (limit ≤ a) | none => false

/-- Strafrahmen: drei Monate bis fünf Jahre (§§ 174, 174a, 174b, 174c, 176b). -/
def range3to60 : Range := { minMonths := 3, maxMonths := 60 }
/-- Strafrahmen: bis zu drei Jahren oder Geldstrafe (§§ 174 Abs. 3, 176e Abs. 1, Absatz 2). -/
def rangeUpTo3Years : Range := { minMonths := 1, maxMonths := 36, fineMaxRates := some 360 }
/-- Strafrahmen: bis zu zwei Jahren oder Geldstrafe (§ 176e Abs. 3). -/
def rangeUpTo2Years : Range := { minMonths := 1, maxMonths := 24, fineMaxRates := some 360 }
/-- Strafrahmen: nicht unter einem Jahr (§ 176 Abs. 1), Höchstmaß 15 Jahre nach § 38 Abs. 2. -/
def range176 : Range := { minMonths := 12 }
/-- Strafrahmen: sechs Monate bis zehn Jahre (§ 176a Abs. 1). -/
def range176a : Range := { minMonths := 6, maxMonths := 120 }
/-- Strafrahmen: nicht unter zwei Jahren (§ 176c Abs. 1 und 2). -/
def range176c : Range := { minMonths := 24 }
/-- Strafrahmen: nicht unter fünf Jahren (§ 176c Abs. 3). -/
def range176c3 : Range := { minMonths := 60 }
/-- Strafrahmen: nicht unter zehn Jahren, die zeitige Alternative des § 176d. -/
def range176d : Range := { minMonths := 120 }

/-! ## Gemeinsame Bausteine -/

def Act.intentF (h : Act) (s : String) : Guard := f "Der Täter handelt vorsätzlich" h.intent s
def Act.minor (h : Act) : Guard := .check "Die Person ist unter achtzehn Jahre alt" (below 18 h.victimAge)
def Act.child (h : Act) : Guard := .check "Die Person ist unter vierzehn Jahre alt (Kind)" (below 14 h.victimAge)
def Act.act1 (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter nimmt die Handlung an der Person vor oder lässt sie an sich von ihr vornehmen" h.performs s]
def Act.byThird (h : Act) (s : String) : Guard :=
  f "Der Täter bestimmt die Person dazu, sexuelle Handlungen an oder vor einer dritten Person vorzunehmen oder von ihr an sich vornehmen zu lassen" h.inducesThird s
def Act.act2 (h : Act) (s : String) : Guard := .any [h.act1 s, h.byThird s]
def Act.attempt (h : Act) (s : String) : Guard := .all [
  f "Der Täter fasst den Tatentschluss" h.resolve s,
  f "Der Täter setzt zur Tat unmittelbar an" h.immediate s,
  .neg (f "Die Tat ist vollendet" h.completed s)]

/-! ## § 174 -/

def Act.a1n1_174 (h : Act) (s : String) : Guard := .all [h.minor,
  f "Die Person ist dem Täter zur Erziehung oder zur Betreuung in der Lebensführung anvertraut" h.entrusted s]
def Act.a1n2_174 (h : Act) (s : String) : Guard := .all [h.minor,
  f "Die Person ist dem Täter im Rahmen eines Ausbildungs-, Dienst- oder Arbeitsverhältnisses untergeordnet" h.subordinate s,
  f "Der Täter missbraucht eine mit dem Verhältnis verbundene Abhängigkeit" h.abusesDependence s]
def Act.a1n3_174 (h : Act) (s : String) : Guard := .all [h.minor,
  f "Die Person ist leiblicher oder rechtlicher Abkömmling des Täters, seines Ehegatten, Lebenspartners oder eheähnlichen Partners" h.descendant s]
def Act.ground1_174 (h : Act) (s : String) : Guard := .any [h.a1n1_174 s, h.a1n2_174 s, h.a1n3_174 s]
def Act.a1s1_174 (h : Act) (s : String) : Guard := .all [h.intentF s, h.ground1_174 s, h.act1 s]
def Act.a1s2_174 (h : Act) (s : String) : Guard := .all [h.intentF s, h.ground1_174 s, h.byThird s]

def Act.inst (h : Act) (s : String) : Guard :=
  f "Dem Täter sind in einer dazu bestimmten Einrichtung Erziehung, Ausbildung oder Betreuung in der Lebensführung von Personen unter achtzehn Jahren anvertraut" h.institutionStaff s
def Act.rel (h : Act) (s : String) : Guard :=
  f "Die Person steht zur Einrichtung in einem Rechtsverhältnis, das ihrer Erziehung, Ausbildung oder Betreuung in der Lebensführung dient" h.institutionRelation s
def Act.a2n1_174 (h : Act) (s : String) : Guard := .all [h.inst s,
  .check "Die Person ist unter sechzehn Jahre alt" (below 16 h.victimAge), h.rel s]
def Act.a2n2_174 (h : Act) (s : String) : Guard := .all [h.inst s, h.minor, h.rel s,
  f "Der Täter nutzt seine Stellung aus" h.exploitsStanding s]
def Act.ground2_174 (h : Act) (s : String) : Guard := .any [h.a2n1_174 s, h.a2n2_174 s]
def Act.a2s1_174 (h : Act) (s : String) : Guard := .all [h.intentF s, h.ground2_174 s, h.act1 s]
def Act.a2s2_174 (h : Act) (s : String) : Guard := .all [h.intentF s, h.ground2_174 s, h.byThird s]

def Act.cond3_174 (h : Act) (s : String) : Guard := .any [h.ground1_174 s, h.ground2_174 s]
def Act.before (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter nimmt sexuelle Handlungen vor dem Schutzbefohlenen vor" h.actsBefore s,
  f "Der Täter handelt, um sich oder den Schutzbefohlenen sexuell zu erregen" h.arousal s]
def Act.beforeInduced (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter bestimmt den Schutzbefohlenen dazu, sexuelle Handlungen vor ihm vorzunehmen" h.inducesBefore s]
def Act.a3n1_174 (h : Act) (s : String) : Guard := .all [h.cond3_174 s, h.before s]
def Act.a3n2_174 (h : Act) (s : String) : Guard := .all [h.cond3_174 s, h.beforeInduced s]
def Act.a3_174 (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a3n1_174 s, h.a3n2_174 s]]
def Act.a4_174 (h : Act) (s : String) : Guard := .all [h.attempt s, h.cond3_174 s]
def Act.a5_174 (h : Act) (s : String) : Guard := .all [h.intentF s,
  .any [h.a1n1_174 s, h.a2n1_174 s],
  .any [h.act2 s, h.before s, h.beforeInduced s],
  f "Das Unrecht der Tat ist gering" h.lowWrong s]

/-! ## §§ 174a bis 174c -/

def Act.base1_174a (h : Act) (s : String) : Guard := .all [
  f "Die Person ist gefangen oder auf behördliche Anordnung verwahrt" h.detained s,
  f "Die Person ist dem Täter zur Erziehung, Ausbildung, Beaufsichtigung oder Betreuung anvertraut" h.entrustedSupervision s,
  f "Der Täter missbraucht seine Stellung" h.abusesStanding s]
def Act.base2_174a (h : Act) (s : String) : Guard := .all [
  f "Die Person ist in einer Einrichtung für kranke oder hilfsbedürftige Menschen aufgenommen" h.inFacility s,
  f "Die Person ist dem Täter zur Beaufsichtigung oder Betreuung anvertraut" h.entrustedCare s,
  f "Der Täter nutzt die Krankheit oder Hilfsbedürftigkeit der Person aus" h.exploitsIllness s]
def Act.a1_174a (h : Act) (s : String) : Guard := .all [h.intentF s, h.base1_174a s, h.act2 s]
def Act.a2_174a (h : Act) (s : String) : Guard := .all [h.intentF s, h.base2_174a s, h.act2 s]
def Act.a3_174a (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.base1_174a s, h.base2_174a s]]

def Act.base_174b (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist Amtsträger und zur Mitwirkung an einem Straf- oder Maßregelverfahren oder an einer behördlichen Verwahrung berufen" h.officialInProceedings s,
  f "Der Täter missbraucht die durch das Verfahren begründete Abhängigkeit" h.abusesProceedingDependence s,
  f "Die Person ist diejenige, gegen die sich das Verfahren richtet" h.subjectOfProceeding s]
def Act.a1_174b (h : Act) (s : String) : Guard := .all [h.intentF s, h.base_174b s, h.act2 s]
def Act.a2_174b (h : Act) (s : String) : Guard := .all [h.attempt s, h.base_174b s]

def Act.base1_174c (h : Act) (s : String) : Guard := .all [
  f "Die Person ist dem Täter wegen einer Krankheit oder Behinderung zur Beratung, Behandlung oder Betreuung anvertraut" h.entrustedTreatment s,
  f "Der Täter missbraucht das Beratungs-, Behandlungs- oder Betreuungsverhältnis" h.abusesRelationship s]
def Act.base2_174c (h : Act) (s : String) : Guard := .all [
  f "Die Person ist dem Täter zur psychotherapeutischen Behandlung anvertraut" h.psychotherapy s,
  f "Der Täter missbraucht das Behandlungsverhältnis" h.abusesTreatment s]
def Act.a1_174c (h : Act) (s : String) : Guard := .all [h.intentF s, h.base1_174c s, h.act2 s]
def Act.a2_174c (h : Act) (s : String) : Guard := .all [h.intentF s, h.base2_174c s, h.act2 s]
def Act.a3_174c (h : Act) (s : String) : Guard := .all [h.attempt s, .any [h.base1_174c s, h.base2_174c s]]

/-! ## § 176 -/

def Act.a1n1_176 (h : Act) (s : String) : Guard := .all [h.child,
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter nimmt die Handlung an dem Kind vor oder lässt sie an sich von ihm vornehmen" h.performs s]
def Act.a1n2_176 (h : Act) (s : String) : Guard := .all [h.child, h.byThird s]
def Act.a1n3_176 (h : Act) (s : String) : Guard := .all [h.child,
  f "Der Täter bietet ein Kind für eine Tat nach Nummer 1 oder 2 an oder verspricht, es nachzuweisen" h.offersChild s]
def Act.a1_176 (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a1n1_176 s, h.a1n2_176 s, h.a1n3_176 s]]
def Act.base176 (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a1n1_176 s, h.a1n2_176 s]]
def Act.a2_176 (h : Act) (s : String) : Guard := .all [h.intentF s, h.a1n1_176 s,
  f "Die sexuelle Handlung erfolgt einvernehmlich" h.consensual s,
  f "Der Altersunterschied ist gering" h.ageGapSmall s,
  f "Der Unterschied im Entwicklungsstand oder Reifegrad ist gering" h.developmentGapSmall s,
  .neg (f "Der Täter nutzt die fehlende Fähigkeit des Kindes zur sexuellen Selbstbestimmung aus" h.exploitsLack s)]

/-! ## § 176a -/

def Act.a1n1_176a (h : Act) (s : String) : Guard := .all [h.child,
  f "Es liegt eine sexuelle Handlung im Sinne des § 184h Nr. 1 vor" h.sexualAct s,
  f "Der Täter nimmt sexuelle Handlungen vor einem Kind vor oder lässt sie vor einem Kind von einer dritten Person an sich vornehmen" h.actBeforeChild s]
def Act.a1n2_176a (h : Act) (s : String) : Guard := .all [h.child,
  f "Der Täter bestimmt das Kind dazu, sexuelle Handlungen vorzunehmen" h.inducesChildActs s,
  .neg (f "Die Tat ist nach § 176 Abs. 1 Nr. 1 oder 2 mit Strafe bedroht" h.coveredBy176 s)]
def Act.a1n3_176a (h : Act) (s : String) : Guard := .all [h.child,
  f "Der Täter wirkt auf das Kind durch einen pornographischen Inhalt oder entsprechende Reden ein" h.influencesByPornContent s]
def Act.a1_176a (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a1n1_176a s, h.a1n2_176a s, h.a1n3_176a s]]
def Act.a2_176a (h : Act) (s : String) : Guard := .all [h.intentF s, .any [
  .all [h.child, f "Der Täter bietet ein Kind für eine Tat nach Absatz 1 an oder verspricht, es nachzuweisen" h.offersChild s],
  f "Der Täter verabredet sich mit einem anderen zu einer Tat nach Absatz 1" h.agrees s]]
def Act.a3s1_176a (h : Act) (s : String) : Guard := .all [h.attempt s, h.child,
  f "Die versuchte Tat ist eine Tat nach Absatz 1 Nummer 1 oder 2" h.attemptNr12 s]
def Act.mistaken (h : Act) (s : String) : Guard := .all [h.attempt s, .neg h.child,
  f "Der Täter nimmt irrig an, sein Einwirken beziehe sich auf ein Kind" h.assumesChild s]
def Act.a3s2_176a (h : Act) (s : String) : Guard := .all [h.mistaken s, h.intentF s,
  f "Der Täter wirkt durch einen pornographischen Inhalt oder entsprechende Reden ein" h.influencesByPornContent s]

/-! ## § 176b -/

def Act.influence (h : Act) (s : String) : Guard :=
  f "Der Täter wirkt auf ein Kind durch einen Inhalt im Sinne des § 11 Abs. 3 ein" h.influencesByContent s
def Act.a1n1_176b (h : Act) (s : String) : Guard :=
  f "Der Täter will das Kind zu sexuellen Handlungen an oder vor sich oder einer dritten Person bringen" h.purposeBringChild s
def Act.a1n2_176b (h : Act) (s : String) : Guard :=
  f "Der Täter will eine Tat nach § 184b Abs. 1 Satz 1 Nr. 3 oder Abs. 3 begehen" h.purposeContentOffence s
def Act.a1_176b (h : Act) (s : String) : Guard := .all [h.intentF s, h.child, h.influence s, .any [h.a1n1_176b s, h.a1n2_176b s]]
def Act.a2_176b (h : Act) (s : String) : Guard := .all [h.intentF s, .any [
  .all [h.child, f "Der Täter bietet ein Kind für eine Tat nach Absatz 1 an oder verspricht, es nachzuweisen" h.offersChild s],
  f "Der Täter verabredet sich mit einem anderen zu einer Tat nach Absatz 1" h.agrees s]]
def Act.a3_176b (h : Act) (s : String) : Guard := .all [h.mistaken s, h.intentF s, h.influence s,
  .any [h.a1n1_176b s, h.a1n2_176b s]]

/-! ## § 176c -/

def Act.a4s2_176c (h : Act) (s : String) : Guard := .all [
  f "Eine Tat ist im Ausland abgeurteilt worden" h.foreignJudged s,
  f "Die Tat wäre nach deutschem Strafrecht eine solche nach § 176 Abs. 1 Nr. 1 oder 2" h.foreignWouldBe s]
def Act.countedMonths (h : Act) : Option Nat :=
  h.priorElapsedMonths.map fun m => m - (if h.custodied == .yes then h.custodyMonths else 0)
def Act.a1n1_176c (h : Act) (s : String) : Guard := .all [
  .any [f "Der Täter ist im Inland wegen einer solchen Straftat rechtskräftig verurteilt worden" h.priorConviction s, h.a4s2_176c s],
  .check "Die Verurteilung liegt innerhalb der letzten fünf Jahre, ohne die Verwahrungszeit"
    (match h.countedMonths with | some m => decide (m ≤ 60) | none => false)]
def Act.a1n2a_176c (h : Act) (s : String) : Guard :=
  f "Der Täter vollzieht den Beischlaf oder ähnliche Handlungen mit Eindringen in den Körper mit dem Kind" h.penetration s
def Act.a1n2b_176c (h : Act) (s : String) : Guard :=
  f "Der Täter bestimmt das Kind zu Handlungen mit Eindringen in den Körper mit einem Dritten" h.inducesPenetration s
def Act.a1n2_176c (h : Act) (s : String) : Guard := .all [
  .check "Der Täter ist mindestens achtzehn Jahre alt" (atLeast 18 h.actorAge),
  .any [h.a1n2a_176c s, h.a1n2b_176c s]]
def Act.a1n3_176c (h : Act) (s : String) : Guard := f "Die Tat wird von mehreren gemeinschaftlich begangen" h.jointly s
def Act.a1n4_176c (h : Act) (s : String) : Guard :=
  f "Der Täter bringt das Kind in die Gefahr einer schweren Gesundheitsschädigung oder erheblichen Entwicklungsschädigung" h.dangersChild s
def Act.a1_176c (h : Act) (s : String) : Guard := .all [h.base176 s,
  .any [h.a1n1_176c s, h.a1n2_176c s, h.a1n3_176c s, h.a1n4_176c s]]
def Act.a2_176c (h : Act) (s : String) : Guard := .all [
  f "Der Täter handelt als Täter oder anderer Beteiligter" h.participant s,
  .any [.all [h.intentF s, h.a1n1_176 s], .all [h.intentF s, h.a1n2_176 s],
        .all [h.intentF s, h.a1n1_176a s], .all [h.intentF s, h.a1n2_176a s], h.a3s1_176a s],
  f "Der Täter handelt in der Absicht, die Tat zum Gegenstand eines zu verbreitenden pornographischen Inhalts zu machen" h.intendsPornContent s]
def Act.a3_176c (h : Act) (s : String) : Guard := .all [h.base176 s,
  .any [f "Der Täter misshandelt das Kind körperlich schwer" h.severeMistreatment s,
        f "Der Täter bringt das Kind in die Gefahr des Todes" h.dangerOfDeath s]]
def Act.a4s1_176c (h : Act) (s : String) : Guard := .all [
  f "Der Täter ist auf behördliche Anordnung in einer Anstalt verwahrt worden" h.custodied s,
  .check "Die Verwahrungszeit ist von der Frist abzuziehen" (decide (0 < h.custodyMonths))]

/-! ## § 176d -/

def Act.abuse (h : Act) (s : String) : Guard := .any [h.a1_176 s, h.a1_176a s, h.a2_176a s, h.a1_176b s, h.a2_176b s,
  h.a1_176c s, h.a2_176c s, h.a3_176c s]
def Act.a_176d (h : Act) (s : String) : Guard := .all [h.abuse s,
  f "Der Täter verursacht durch den Missbrauch den Tod eines Kindes" h.deathCaused s,
  f "Der Täter handelt mindestens leichtfertig" h.deathReckless s]

/-! ## § 176e -/

def Act.base1_176e (h : Act) (s : String) : Guard := .all [
  f "Es liegt ein Inhalt im Sinne des § 11 Abs. 3 vor" h.contentIs s,
  f "Der Inhalt ist geeignet, als Anleitung zu einer in den §§ 176 bis 176d genannten Tat zu dienen" h.suitedAsInstruction s,
  f "Der Inhalt ist dazu bestimmt, die Bereitschaft anderer zu einer solchen Tat zu fördern oder zu wecken" h.meantToPromote s]
def Act.e4n1_176e (h : Act) (s : String) : Guard :=
  f "Die Handlung dient ausschließlich der rechtmäßigen Erfüllung staatlicher Aufgaben" h.exclusiveState s
def Act.e4n2_176e (h : Act) (s : String) : Guard :=
  f "Die Handlung dient ausschließlich der rechtmäßigen Erfüllung von Aufgaben aus Vereinbarungen mit einer staatlichen Stelle" h.exclusiveAgreed s
def Act.e4n3_176e (h : Act) (s : String) : Guard :=
  f "Die Handlung dient ausschließlich der rechtmäßigen Erfüllung dienstlicher oder beruflicher Pflichten" h.exclusiveDuty s
def Act.exempt4 (h : Act) (s : String) : Guard := .any [h.e4n1_176e s, h.e4n2_176e s, h.e4n3_176e s]
def Act.e5n1_176e (h : Act) (s : String) : Guard :=
  f "Es wird kein kinderpornographischer Inhalt zugänglich gemacht, verbreitet oder verschafft" h.noCsamDistributed s
def Act.e5n2_176e (h : Act) (s : String) : Guard :=
  f "Die Aufklärung des Sachverhalts wäre auf andere Weise aussichtslos oder wesentlich erschwert" h.investigationHopeless s
def Act.exempt5 (h : Act) (s : String) : Guard := .all [
  f "Es liegt eine dienstliche Handlung im Rahmen eines strafrechtlichen Ermittlungsverfahrens vor" h.officialInvestigation s,
  h.e5n1_176e s, h.e5n2_176e s]
def Act.a1_176e (h : Act) (s : String) : Guard := .all [h.intentF s, h.base1_176e s,
  f "Der Täter verbreitet den Inhalt oder macht ihn der Öffentlichkeit zugänglich" h.distributes s,
  .neg (h.exempt5 s)]
def Act.a2n1_176e (h : Act) (s : String) : Guard := .all [
  f "Es liegt ein Inhalt im Sinne des § 11 Abs. 3 vor" h.contentIs s,
  f "Der Inhalt ist geeignet, als Anleitung zu einer in den §§ 176 bis 176d genannten Tat zu dienen" h.suitedAsInstruction s,
  f "Der Täter verbreitet den Inhalt oder macht ihn der Öffentlichkeit zugänglich" h.distributes s]
def Act.a2n2_176e (h : Act) (s : String) : Guard :=
  f "Der Täter gibt öffentlich oder in einer Versammlung eine Anleitung zu einer in den §§ 176 bis 176d genannten Tat" h.givesInstruction s
def Act.a2_176e (h : Act) (s : String) : Guard := .all [h.intentF s, .any [h.a2n1_176e s, h.a2n2_176e s],
  f "Der Täter handelt, um die Bereitschaft anderer zu einer solchen Tat zu fördern oder zu wecken" h.purposeToPromote s]
def Act.base3_176e (h : Act) (s : String) : Guard := .all [h.intentF s, h.base1_176e s,
  f "Der Täter ruft den Inhalt ab, besitzt ihn, macht ihn zugänglich oder verschafft den Besitz" h.retrieves s]
def Act.a3_176e (h : Act) (s : String) : Guard := .all [h.base3_176e s, .neg (h.exempt4 s), .neg (h.exempt5 s)]
def Act.a4_176e (h : Act) (s : String) : Guard := .all [h.base3_176e s, h.exempt4 s]
def Act.a5_176e (h : Act) (s : String) : Guard := h.exempt5 s
def Act.a6s1_176e (h : Act) (s : String) : Guard := .all [h.a3_176e s,
  f "Die Straftat nach Absatz 3 bezieht sich auf den Gegenstand" h.objectConcerned s]
def Act.a6s2_176e (h : Act) (s : String) : Guard := .all [h.a6s1_176e s,
  f "Der Gegenstand gehört einem Dritten" h.objectOfThird s]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-174-1s1" s174_1s1 (s!"Sexueller Missbrauch von Schutzbefohlenen: {range3to60.text}") (h.a1s1_174 s174_1s1),
   b "stgb-174-1n1" s174_1n1 ("Schutzbefohlene unter achtzehn Jahren: anvertraut zur Erziehung oder Betreuung") (h.a1n1_174 s174_1n1),
   b "stgb-174-1n2" s174_1n2 ("Schutzbefohlene unter achtzehn Jahren: untergeordnet unter Missbrauch der Abhängigkeit") (h.a1n2_174 s174_1n2),
   b "stgb-174-1n3" s174_1n3 ("Schutzbefohlene unter achtzehn Jahren: Abkömmling des Täters oder seines Partners") (h.a1n3_174 s174_1n3),
   b "stgb-174-1s2" s174_1s2 (s!"Bestimmen des Schutzbefohlenen zu Handlungen mit Dritten, ebenso bestraft: {range3to60.text}") (h.a1s2_174 s174_1s2),
   b "stgb-174-2s1" s174_2s1 (s!"Sexueller Missbrauch durch Einrichtungspersonal: {range3to60.text}") (h.a2s1_174 s174_2s1),
   b "stgb-174-2n1" s174_2n1 ("Einrichtung: Person unter sechzehn Jahren im Erziehungs- oder Betreuungsverhältnis") (h.a2n1_174 s174_2n1),
   b "stgb-174-2n2" s174_2n2 ("Einrichtung: Person unter achtzehn Jahren unter Ausnutzung der Stellung") (h.a2n2_174 s174_2n2),
   b "stgb-174-2s2" s174_2s2 (s!"Bestimmen zu Handlungen mit Dritten durch Einrichtungspersonal: {range3to60.text}") (h.a2s2_174 s174_2s2),
   b "stgb-174-3" s174_3 (s!"Sexuelle Handlungen vor dem Schutzbefohlenen: {rangeUpTo3Years.text}") (h.a3_174 s174_3),
   b "stgb-174-3n1" s174_3n1 ("Handlungen vor dem Schutzbefohlenen zur sexuellen Erregung") (h.a3n1_174 s174_3n1),
   b "stgb-174-3n2" s174_3n2 ("Bestimmen des Schutzbefohlenen zu Handlungen vor dem Täter") (h.a3n2_174 s174_3n2),
   b "stgb-174-4" s174_4 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range3to60).text}") (h.a4_174 s174_4),
   b "stgb-174-5" s174_5 ("Kann-Vorschrift: Das Gericht kann von einer Bestrafung absehen") (h.a5_174 s174_5),
   b "stgb-174a-1" s174a_1 (s!"Sexueller Missbrauch von Gefangenen oder behördlich Verwahrten: {range3to60.text}") (h.a1_174a s174a_1),
   b "stgb-174a-2" s174a_2 (s!"Sexueller Missbrauch von Kranken und Hilfsbedürftigen in Einrichtungen: {range3to60.text}") (h.a2_174a s174a_2),
   b "stgb-174a-3" s174a_3 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range3to60).text}") (h.a3_174a s174a_3),
   b "stgb-174b-1" s174b_1 (s!"Sexueller Missbrauch unter Ausnutzung einer Amtsstellung: {range3to60.text}") (h.a1_174b s174b_1),
   b "stgb-174b-2" s174b_2 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range3to60).text}") (h.a2_174b s174b_2),
   b "stgb-174c-1" s174c_1 (s!"Sexueller Missbrauch in einem Beratungs-, Behandlungs- oder Betreuungsverhältnis: {range3to60.text}") (h.a1_174c s174c_1),
   b "stgb-174c-2" s174c_2 (s!"Sexueller Missbrauch in einem psychotherapeutischen Behandlungsverhältnis: {range3to60.text}") (h.a2_174c s174c_2),
   b "stgb-174c-3" s174c_3 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range3to60).text}") (h.a3_174c s174c_3),
   b "stgb-176-1" s176_1 (s!"Sexueller Missbrauch von Kindern: {range176.text}") (h.a1_176 s176_1),
   b "stgb-176-n1" s176_n1 ("Sexuelle Handlung an oder durch ein Kind unter vierzehn Jahren") (h.a1n1_176 s176_n1),
   b "stgb-176-n2" s176_n2 ("Bestimmen eines Kindes zu sexuellen Handlungen mit einer dritten Person") (h.a1n2_176 s176_n2),
   b "stgb-176-n3" s176_n3 ("Anbieten oder Nachweisen eines Kindes für eine Tat nach Nummer 1 oder 2") (h.a1n3_176 s176_n3),
   b "stgb-176-2" s176_2 ("Kann-Vorschrift: Das Gericht kann von Strafe absehen") (h.a2_176 s176_2),
   b "stgb-176a-1" s176a_1 (s!"Sexueller Missbrauch von Kindern ohne Körperkontakt: {range176a.text}") (h.a1_176a s176a_1),
   b "stgb-176a-n1" s176a_n1 ("Sexuelle Handlungen vor einem Kind") (h.a1n1_176a s176a_n1),
   b "stgb-176a-n2" s176a_n2 ("Bestimmen eines Kindes zu sexuellen Handlungen, soweit § 176 nicht eingreift") (h.a1n2_176a s176a_n2),
   b "stgb-176a-n3" s176a_n3 ("Einwirken auf ein Kind durch pornographischen Inhalt oder entsprechende Reden") (h.a1n3_176a s176a_n3),
   b "stgb-176a-2" s176a_2 (s!"Anbieten oder Verabreden einer Tat nach Absatz 1, ebenso bestraft: {range176a.text}") (h.a2_176a s176a_2),
   b "stgb-176a-3s1" s176a_3s1 (s!"Der Versuch ist strafbar; Milderung nach § 23 Abs. 2, § 49 Abs. 1 möglich: {(Mitigation.mandatory range176a).text}") (h.a3s1_176a s176a_3s1),
   b "stgb-176a-3s2" s176a_3s2 (s!"Versuch bei irriger Annahme eines Kindes strafbar; Milderung möglich: {(Mitigation.mandatory range176a).text}") (h.a3s2_176a s176a_3s2),
   b "stgb-176b-1" s176b_1 (s!"Vorbereitung des sexuellen Missbrauchs von Kindern: {range3to60.text}") (h.a1_176b s176b_1),
   b "stgb-176b-n1" s176b_n1 ("Absicht, das Kind zu sexuellen Handlungen zu bringen") (h.a1n1_176b s176b_n1),
   b "stgb-176b-n2" s176b_n2 ("Absicht, eine Tat nach § 184b Abs. 1 Satz 1 Nr. 3 oder Abs. 3 zu begehen") (h.a1n2_176b s176b_n2),
   b "stgb-176b-2" s176b_2 (s!"Anbieten oder Verabreden einer Tat nach Absatz 1, ebenso bestraft: {range3to60.text}") (h.a2_176b s176b_2),
   b "stgb-176b-3" s176b_3 (s!"Versuch bei irriger Annahme eines Kindes strafbar; Milderung möglich: {(Mitigation.mandatory range3to60).text}") (h.a3_176b s176b_3),
   b "stgb-176c-1" s176c_1 (s!"Schwerer sexueller Missbrauch von Kindern: {range176c.text}") (h.a1_176c s176c_1),
   b "stgb-176c-n1" s176c_n1 (s!"Frühere rechtskräftige Verurteilung innerhalb von fünf Jahren; angerechnet werden {h.countedMonths.getD 0} Monate") (h.a1n1_176c s176c_n1),
   b "stgb-176c-n2" s176c_n2 ("Täter mindestens achtzehn Jahre alt mit Handlungen unter Eindringen in den Körper") (h.a1n2_176c s176c_n2),
   b "stgb-176c-n2a" s176c_n2a ("Handlungen mit Eindringen in den Körper mit dem Kind") (h.a1n2a_176c s176c_n2a),
   b "stgb-176c-n2b" s176c_n2b ("Bestimmen des Kindes zu Handlungen mit Eindringen in den Körper mit einem Dritten") (h.a1n2b_176c s176c_n2b),
   b "stgb-176c-n3" s176c_n3 ("Gemeinschaftliche Begehung durch mehrere") (h.a1n3_176c s176c_n3),
   b "stgb-176c-n4" s176c_n4 ("Gefahr einer schweren Gesundheitsschädigung oder erheblichen Entwicklungsschädigung des Kindes") (h.a1n4_176c s176c_n4),
   b "stgb-176c-2" s176c_2 (s!"Tat in der Absicht, sie zum Gegenstand eines pornographischen Inhalts zu machen, ebenso bestraft: {range176c.text}") (h.a2_176c s176c_2),
   b "stgb-176c-3" s176c_3 (s!"Schwere Misshandlung oder Todesgefahr bei der Tat: {range176c3.text}") (h.a3_176c s176c_3),
   b "stgb-176c-4s1" s176c_4s1 (s!"Verwahrungszeit von {h.custodyMonths} Monaten wird in die Fünfjahresfrist nicht eingerechnet") (h.a4s1_176c s176c_4s1),
   b "stgb-176c-4s2" s176c_4s2 ("Die im Ausland abgeurteilte Tat steht einer im Inland abgeurteilten gleich") (h.a4s2_176c s176c_4s2),
   b "stgb-176d" s176d (s!"Sexueller Missbrauch von Kindern mit Todesfolge: lebenslange Freiheitsstrafe oder {range176d.text}") (h.a_176d s176d),
   b "stgb-176e-1" s176e_1 (s!"Verbreiten von Anleitungen zu sexuellem Missbrauch von Kindern: {rangeUpTo3Years.text}") (h.a1_176e s176e_1),
   b "stgb-176e-2" s176e_2 (s!"Verbreiten oder Geben einer Anleitung in der Absicht, die Bereitschaft anderer zu fördern, ebenso bestraft: {rangeUpTo3Years.text}") (h.a2_176e s176e_2),
   b "stgb-176e-2n1" s176e_2n1 ("Verbreiten oder öffentlich Zugänglichmachen eines als Anleitung geeigneten Inhalts") (h.a2n1_176e s176e_2n1),
   b "stgb-176e-2n2" s176e_2n2 ("Öffentlich oder in einer Versammlung gegebene Anleitung") (h.a2n2_176e s176e_2n2),
   b "stgb-176e-3" s176e_3 (s!"Abrufen oder Besitz von Anleitungen: {rangeUpTo2Years.text}") (h.a3_176e s176e_3),
   b "stgb-176e-4" s176e_4 ("Absatz 3 gilt nicht für Handlungen, die ausschließlich einer der genannten Aufgaben dienen") (h.a4_176e s176e_4),
   b "stgb-176e-4n1" s176e_4n1 ("Ausnahme: staatliche Aufgaben") (h.e4n1_176e s176e_4n1),
   b "stgb-176e-4n2" s176e_4n2 ("Ausnahme: Aufgaben aus Vereinbarungen mit einer staatlichen Stelle") (h.e4n2_176e s176e_4n2),
   b "stgb-176e-4n3" s176e_4n3 ("Ausnahme: dienstliche oder berufliche Pflichten") (h.e4n3_176e s176e_4n3),
   b "stgb-176e-5" s176e_5 ("Die Absätze 1 und 3 gelten nicht für dienstliche Ermittlungshandlungen") (h.a5_176e s176e_5),
   b "stgb-176e-5n1" s176e_5n1 ("Ermittlungsausnahme: kein kinderpornographischer Inhalt wird weitergegeben") (h.e5n1_176e s176e_5n1),
   b "stgb-176e-5n2" s176e_5n2 ("Ermittlungsausnahme: Aufklärung anders aussichtslos oder wesentlich erschwert") (h.e5n2_176e s176e_5n2),
   b "stgb-176e-6s1" s176e_6s1 ("Die Gegenstände werden eingezogen") (h.a6s1_176e s176e_6s1),
   b "stgb-176e-6s2" s176e_6s2 ("Einziehung auch bei Gegenständen Dritter nach § 74a") (h.a6s2_176e s176e_6s2)]

namespace Examples

/-- Alle Tatsachen festgestellt, alle Altersgrenzen und Fristen eingehalten, die Tat vollendet, keine Ausnahme einschlägig. -/
def full : Act := {
  actor := "Täter A", intent := .yes, sexualAct := .yes, performs := .yes, inducesThird := .yes, victimAge := some 12,
  actorAge := some 30, resolve := .yes, immediate := .yes, completed := .yes, entrusted := .yes, subordinate := .yes,
  abusesDependence := .yes, descendant := .yes, institutionStaff := .yes, institutionRelation := .yes, exploitsStanding := .yes,
  actsBefore := .yes, arousal := .yes, inducesBefore := .yes, lowWrong := .yes, detained := .yes, entrustedSupervision := .yes,
  abusesStanding := .yes, inFacility := .yes, entrustedCare := .yes, exploitsIllness := .yes, officialInProceedings := .yes,
  abusesProceedingDependence := .yes, subjectOfProceeding := .yes, entrustedTreatment := .yes, abusesRelationship := .yes,
  psychotherapy := .yes, abusesTreatment := .yes, offersChild := .yes, consensual := .yes, ageGapSmall := .yes,
  developmentGapSmall := .yes, exploitsLack := .no, actBeforeChild := .yes, inducesChildActs := .yes, coveredBy176 := .no,
  influencesByPornContent := .yes, agrees := .yes, assumesChild := .yes, attemptNr12 := .yes, influencesByContent := .yes,
  purposeBringChild := .yes, purposeContentOffence := .yes, priorConviction := .yes, priorElapsedMonths := some 24,
  custodied := .yes, custodyMonths := 6, jointly := .yes, dangersChild := .yes, penetration := .yes, inducesPenetration := .yes,
  intendsPornContent := .yes, participant := .yes, severeMistreatment := .yes, dangerOfDeath := .yes, foreignJudged := .yes,
  foreignWouldBe := .yes, deathCaused := .yes, deathReckless := .yes, contentIs := .yes, distributes := .yes,
  suitedAsInstruction := .yes, meantToPromote := .yes, purposeToPromote := .yes, givesInstruction := .yes, retrieves := .yes,
  exclusiveState := .no, exclusiveAgreed := .no, exclusiveDuty := .no, officialInvestigation := .no, noCsamDistributed := .no,
  investigationHopeless := .no, objectConcerned := .yes, objectOfThird := .yes }

theorem schutzbefohlene_need_the_relationship_the_age_limit_the_act_and_intent :
    (full.a1s1_174 s174_1s1).established ∧
    (({ full with victimAge := some 17 } : Act).a1s1_174 s174_1s1).established ∧
    (({ full with victimAge := some 18 } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with victimAge := none } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with entrusted := .no, subordinate := .no, descendant := .no } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with entrusted := .no, descendant := .no, abusesDependence := .no } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with entrusted := .no, subordinate := .no } : Act).a1s1_174 s174_1s1).established ∧
    (({ full with intent := .unknown } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with performs := .no } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with sexualAct := .no } : Act).a1s1_174 s174_1s1).established == false ∧
    (({ full with performs := .no } : Act).a1s2_174 s174_1s2).established ∧
    (({ full with inducesThird := .no } : Act).a1s2_174 s174_1s2).established == false ∧
    (({ full with entrusted := .no } : Act).a1n1_174 s174_1n1).established == false ∧
    (({ full with subordinate := .no } : Act).a1n2_174 s174_1n2).established == false ∧
    (({ full with descendant := .no } : Act).a1n3_174 s174_1n3).established == false ∧
    (({ full with victimAge := some 18 } : Act).a1n3_174 s174_1n3).established == false ∧
    (({ full with victimAge := some 16 } : Act).a2n1_174 s174_2n1).established == false ∧
    (({ full with victimAge := some 15 } : Act).a2n1_174 s174_2n1).established ∧
    (({ full with victimAge := some 16 } : Act).a2n2_174 s174_2n2).established ∧
    (({ full with victimAge := some 18 } : Act).a2n2_174 s174_2n2).established == false ∧
    (({ full with exploitsStanding := .no } : Act).a2n2_174 s174_2n2).established == false ∧
    (({ full with institutionStaff := .no } : Act).a2s1_174 s174_2s1).established == false ∧
    (({ full with institutionRelation := .unknown } : Act).a2s1_174 s174_2s1).established == false ∧
    (({ full with performs := .no } : Act).a2s2_174 s174_2s2).established ∧
    (full.a2s1_174 s174_2s1).established ∧
    (full.a3_174 s174_3).established ∧
    (({ full with arousal := .no, inducesBefore := .no } : Act).a3_174 s174_3).established == false ∧
    (({ full with arousal := .no } : Act).a3n1_174 s174_3n1).established == false ∧
    (({ full with inducesBefore := .no } : Act).a3n2_174 s174_3n2).established == false ∧
    (({ full with inducesBefore := .no } : Act).a3_174 s174_3).established ∧
    (({ full with entrusted := .no, subordinate := .no, descendant := .no, institutionStaff := .no } : Act).a3_174 s174_3).established == false := by
  decide +kernel

theorem attempt_absehen_and_the_official_and_care_positions_need_their_own_conditions :
    (full.a4_174 s174_4).established == false ∧
    (({ full with completed := .no } : Act).a4_174 s174_4).established ∧
    (({ full with completed := .no, immediate := .no } : Act).a4_174 s174_4).established == false ∧
    (({ full with completed := .no, resolve := .unknown } : Act).a4_174 s174_4).established == false ∧
    (({ full with completed := .no, entrusted := .no, subordinate := .no, descendant := .no, institutionStaff := .no } : Act).a4_174 s174_4).established == false ∧
    (full.a5_174 s174_5).established ∧
    (({ full with lowWrong := .no } : Act).a5_174 s174_5).established == false ∧
    (({ full with entrusted := .no, victimAge := some 17 } : Act).a5_174 s174_5).established == false ∧
    (({ full with entrusted := .no, victimAge := some 15 } : Act).a5_174 s174_5).established ∧
    (full.a1_174a s174a_1).established ∧
    (({ full with detained := .no } : Act).a1_174a s174a_1).established == false ∧
    (({ full with abusesStanding := .no } : Act).a1_174a s174a_1).established == false ∧
    (({ full with performs := .no, inducesThird := .no } : Act).a1_174a s174a_1).established == false ∧
    (({ full with performs := .no } : Act).a1_174a s174a_1).established ∧
    (full.a2_174a s174a_2).established ∧
    (({ full with exploitsIllness := .no } : Act).a2_174a s174a_2).established == false ∧
    (({ full with inFacility := .unknown } : Act).a2_174a s174a_2).established == false ∧
    (({ full with completed := .no } : Act).a3_174a s174a_3).established ∧
    (full.a3_174a s174a_3).established == false ∧
    (full.a1_174b s174b_1).established ∧
    (({ full with officialInProceedings := .no } : Act).a1_174b s174b_1).established == false ∧
    (({ full with subjectOfProceeding := .no } : Act).a1_174b s174b_1).established == false ∧
    (({ full with completed := .no } : Act).a2_174b s174b_2).established ∧
    (({ full with completed := .no, abusesProceedingDependence := .no } : Act).a2_174b s174b_2).established == false ∧
    (full.a1_174c s174c_1).established ∧
    (({ full with entrustedTreatment := .no } : Act).a1_174c s174c_1).established == false ∧
    (({ full with entrustedTreatment := .no } : Act).a2_174c s174c_2).established ∧
    (({ full with abusesTreatment := .no } : Act).a2_174c s174c_2).established == false ∧
    (({ full with completed := .no } : Act).a3_174c s174c_3).established ∧
    (({ full with completed := .no, abusesRelationship := .no, abusesTreatment := .no } : Act).a3_174c s174c_3).established == false := by
  decide +kernel

theorem children_need_the_age_limit_the_act_the_subsidiarity_and_the_mistaken_assumption :
    (full.a1_176 s176_1).established ∧
    (({ full with victimAge := some 13 } : Act).a1_176 s176_1).established ∧
    (({ full with victimAge := some 14 } : Act).a1_176 s176_1).established == false ∧
    (({ full with victimAge := none } : Act).a1_176 s176_1).established == false ∧
    (({ full with performs := .no, inducesThird := .no, offersChild := .no } : Act).a1_176 s176_1).established == false ∧
    (({ full with intent := .unknown } : Act).a1_176 s176_1).established == false ∧
    (({ full with inducesThird := .no } : Act).a1n2_176 s176_n2).established == false ∧
    (({ full with sexualAct := .no } : Act).a1n1_176 s176_n1).established == false ∧
    (({ full with offersChild := .no } : Act).a1n3_176 s176_n3).established == false ∧
    (full.a2_176 s176_2).established ∧
    (({ full with exploitsLack := .yes } : Act).a2_176 s176_2).established == false ∧
    (({ full with exploitsLack := .unknown } : Act).a2_176 s176_2).established == false ∧
    (({ full with consensual := .no } : Act).a2_176 s176_2).established == false ∧
    (({ full with ageGapSmall := .no } : Act).a2_176 s176_2).established == false ∧
    (({ full with developmentGapSmall := .no } : Act).a2_176 s176_2).established == false ∧
    (full.a1_176a s176a_1).established ∧
    (({ full with victimAge := some 14 } : Act).a1_176a s176a_1).established == false ∧
    (({ full with coveredBy176 := .yes } : Act).a1n2_176a s176a_n2).established == false ∧
    (({ full with coveredBy176 := .unknown } : Act).a1n2_176a s176a_n2).established == false ∧
    (({ full with actBeforeChild := .no } : Act).a1n1_176a s176a_n1).established == false ∧
    (({ full with influencesByPornContent := .no } : Act).a1n3_176a s176a_n3).established == false ∧
    (({ full with agrees := .no } : Act).a2_176a s176a_2).established ∧
    (({ full with offersChild := .no, agrees := .no } : Act).a2_176a s176a_2).established == false ∧
    (({ full with completed := .no } : Act).a3s1_176a s176a_3s1).established ∧
    (({ full with completed := .no, attemptNr12 := .no } : Act).a3s1_176a s176a_3s1).established == false ∧
    (({ full with completed := .no, victimAge := some 15 } : Act).a3s1_176a s176a_3s1).established == false ∧
    (full.a3s2_176a s176a_3s2).established == false ∧
    (({ full with completed := .no, victimAge := some 15 } : Act).a3s2_176a s176a_3s2).established ∧
    (({ full with completed := .no, victimAge := some 15, assumesChild := .no } : Act).a3s2_176a s176a_3s2).established == false ∧
    (({ full with completed := .no, victimAge := some 13 } : Act).a3s2_176a s176a_3s2).established == false ∧
    (full.a1_176b s176b_1).established ∧
    (({ full with purposeBringChild := .no } : Act).a1_176b s176b_1).established ∧
    (({ full with purposeBringChild := .no, purposeContentOffence := .no } : Act).a1_176b s176b_1).established == false ∧
    (({ full with influencesByContent := .no } : Act).a1_176b s176b_1).established == false ∧
    (({ full with victimAge := some 14 } : Act).a1_176b s176b_1).established == false ∧
    (({ full with agrees := .no, offersChild := .no } : Act).a2_176b s176b_2).established == false ∧
    (({ full with completed := .no, victimAge := some 15 } : Act).a3_176b s176b_3).established ∧
    (({ full with victimAge := some 15 } : Act).a3_176b s176b_3).established == false := by
  decide +kernel

theorem qualifications_need_the_five_year_window_the_age_of_eighteen_and_a_reckless_death :
    (full.a1_176c s176c_1).established ∧
    (({ full with priorConviction := .no, foreignJudged := .no, actorAge := some 17, jointly := .no, dangersChild := .no } : Act).a1_176c s176c_1).established == false ∧
    (({ full with priorConviction := .no, foreignJudged := .no, jointly := .no, dangersChild := .no, penetration := .no, inducesPenetration := .no } : Act).a1_176c s176c_1).established == false ∧
    (({ full with victimAge := some 14 } : Act).a1_176c s176c_1).established == false ∧
    (({ full with priorElapsedMonths := some 60, custodied := .no } : Act).a1n1_176c s176c_n1).established ∧
    (({ full with priorElapsedMonths := some 61, custodied := .no } : Act).a1n1_176c s176c_n1).established == false ∧
    (({ full with priorElapsedMonths := some 66, custodyMonths := 6 } : Act).a1n1_176c s176c_n1).established ∧
    (({ full with priorElapsedMonths := some 66, custodyMonths := 5 } : Act).a1n1_176c s176c_n1).established == false ∧
    (({ full with priorElapsedMonths := some 66, custodied := .no } : Act).a1n1_176c s176c_n1).established == false ∧
    (({ full with priorElapsedMonths := none } : Act).a1n1_176c s176c_n1).established == false ∧
    (({ full with actorAge := some 18 } : Act).a1n2_176c s176c_n2).established ∧
    (({ full with actorAge := some 17 } : Act).a1n2_176c s176c_n2).established == false ∧
    (({ full with actorAge := none } : Act).a1n2_176c s176c_n2).established == false ∧
    (({ full with penetration := .no } : Act).a1n2_176c s176c_n2).established ∧
    (({ full with penetration := .no, inducesPenetration := .no } : Act).a1n2_176c s176c_n2).established == false ∧
    (({ full with penetration := .no } : Act).a1n2a_176c s176c_n2a).established == false ∧
    (({ full with inducesPenetration := .no } : Act).a1n2b_176c s176c_n2b).established == false ∧
    (({ full with jointly := .no } : Act).a1n3_176c s176c_n3).established == false ∧
    (({ full with dangersChild := .unknown } : Act).a1n4_176c s176c_n4).established == false ∧
    (full.a2_176c s176c_2).established ∧
    (({ full with intendsPornContent := .no } : Act).a2_176c s176c_2).established == false ∧
    (({ full with participant := .no } : Act).a2_176c s176c_2).established == false ∧
    (({ full with victimAge := some 14 } : Act).a2_176c s176c_2).established == false ∧
    (full.a3_176c s176c_3).established ∧
    (({ full with dangerOfDeath := .no } : Act).a3_176c s176c_3).established ∧
    (({ full with severeMistreatment := .no, dangerOfDeath := .no } : Act).a3_176c s176c_3).established == false ∧
    (full.a4s1_176c s176c_4s1).established ∧
    (({ full with custodyMonths := 0 } : Act).a4s1_176c s176c_4s1).established == false ∧
    (({ full with custodied := .no } : Act).a4s1_176c s176c_4s1).established == false ∧
    (full.a4s2_176c s176c_4s2).established ∧
    (({ full with foreignWouldBe := .no } : Act).a4s2_176c s176c_4s2).established == false ∧
    (({ full with foreignJudged := .unknown } : Act).a4s2_176c s176c_4s2).established == false ∧
    (full.a_176d s176d).established ∧
    (({ full with deathReckless := .no } : Act).a_176d s176d).established == false ∧
    (({ full with deathCaused := .unknown } : Act).a_176d s176d).established == false ∧
    (({ full with victimAge := some 14, agrees := .no } : Act).a_176d s176d).established == false := by
  decide +kernel

theorem instructions_need_content_purpose_the_exceptions_and_the_forfeiture :
    (full.a1_176e s176e_1).established ∧
    (({ full with meantToPromote := .no } : Act).a1_176e s176e_1).established == false ∧
    (({ full with suitedAsInstruction := .no } : Act).a1_176e s176e_1).established == false ∧
    (({ full with distributes := .no } : Act).a1_176e s176e_1).established == false ∧
    (({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .yes } : Act).a1_176e s176e_1).established == false ∧
    (({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .unknown } : Act).a1_176e s176e_1).established == false ∧
    (full.a2_176e s176e_2).established ∧
    (({ full with purposeToPromote := .no } : Act).a2_176e s176e_2).established == false ∧
    (({ full with distributes := .no } : Act).a2_176e s176e_2).established ∧
    (({ full with distributes := .no, givesInstruction := .no } : Act).a2_176e s176e_2).established == false ∧
    (full.a3_176e s176e_3).established ∧
    (({ full with retrieves := .no } : Act).a3_176e s176e_3).established == false ∧
    (({ full with exclusiveState := .yes } : Act).a3_176e s176e_3).established == false ∧
    (({ full with exclusiveDuty := .yes } : Act).a3_176e s176e_3).established == false ∧
    (({ full with exclusiveAgreed := .unknown } : Act).a3_176e s176e_3).established == false ∧
    (({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .yes } : Act).a3_176e s176e_3).established == false ∧
    (({ full with exclusiveAgreed := .yes } : Act).a4_176e s176e_4).established ∧
    (full.a4_176e s176e_4).established == false ∧
    (({ full with exclusiveDuty := .yes, retrieves := .no } : Act).a4_176e s176e_4).established == false ∧
    (({ full with exclusiveState := .yes } : Act).e4n1_176e s176e_4n1).established ∧
    (full.e4n3_176e s176e_4n3).established == false ∧
    (({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .yes } : Act).a5_176e s176e_5).established ∧
    (({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .no } : Act).a5_176e s176e_5).established == false ∧
    (({ full with noCsamDistributed := .yes } : Act).e5n1_176e s176e_5n1).established ∧
    (({ full with investigationHopeless := .unknown } : Act).e5n2_176e s176e_5n2).established == false ∧
    (full.a6s1_176e s176e_6s1).established ∧
    (({ full with objectConcerned := .no } : Act).a6s1_176e s176e_6s1).established == false ∧
    (({ full with retrieves := .no } : Act).a6s1_176e s176e_6s1).established == false ∧
    (full.a6s2_176e s176e_6s2).established ∧
    (({ full with objectOfThird := .no } : Act).a6s2_176e s176e_6s2).established == false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Alter der Person, Anvertrautsein, Missbrauch und Ausnutzen, Absichten, Rechtskraft, Fristen und Todesfolge sind festgestellt; Tatbestandsmerkmale werden nur aus den festgestellten Tatsachen geprüft."]⟩
def cases : List PackageCase := [
  demo "174-trust" "Ein Erzieher nimmt an einer ihm anvertrauten Person unter achtzehn Jahren eine sexuelle Handlung vor." full,
  demo "174-age-eighteen" "Die anvertraute Person ist achtzehn Jahre alt." ({ full with victimAge := some 18 } : Act),
  demo "174-not-entrusted" "Die Person ist dem Täter weder anvertraut noch untergeordnet noch sein Abkömmling." ({ full with entrusted := .no, subordinate := .no, descendant := .no, institutionStaff := .no } : Act),
  demo "174-work-without-abuse" "Eine Auszubildende ist dem Täter untergeordnet; eine Abhängigkeit wird nicht missbraucht." ({ full with entrusted := .no, descendant := .no, abusesDependence := .no, institutionStaff := .no } : Act),
  demo "174-descendant" "Die Person ist Abkömmling der Ehegattin des Täters; ein Betreuungsverhältnis besteht nicht." ({ full with entrusted := .no, subordinate := .no, institutionStaff := .no } : Act),
  demo "174-induces-third" "Der Täter bestimmt die anvertraute Person zu einer Handlung mit einer dritten Person; selbst handelt er nicht." ({ full with performs := .no } : Act),
  demo "174-unknown-intent" "Der Vorsatz des Täters ist nicht festgestellt." ({ full with intent := .unknown } : Act),
  demo "174-institution-fifteen" "Eine Betreuerin einer Einrichtung handelt an einer dort untergebrachten Person von fünfzehn Jahren." ({ full with entrusted := .no, subordinate := .no, descendant := .no, victimAge := some 15 } : Act),
  demo "174-institution-seventeen" "Die dort untergebrachte Person ist siebzehn Jahre alt; die Betreuerin nutzt ihre Stellung aus." ({ full with entrusted := .no, subordinate := .no, descendant := .no, victimAge := some 17 } : Act),
  demo "174-institution-no-exploitation" "Die untergebrachte Person ist siebzehn Jahre alt; eine Ausnutzung der Stellung ist ausgeschlossen." ({ full with entrusted := .no, subordinate := .no, descendant := .no, victimAge := some 17, exploitsStanding := .no } : Act),
  demo "174-before-person" "Der Täter nimmt vor der anvertrauten Person sexuelle Handlungen vor, um sich zu erregen." ({ full with performs := .no, inducesThird := .no } : Act),
  demo "174-before-no-arousal" "Die Handlung vor der Person geschieht ohne Erregungsabsicht und ohne Bestimmen." ({ full with performs := .no, inducesThird := .no, arousal := .no, inducesBefore := .no } : Act),
  demo "174-attempt" "Der Täter setzt unmittelbar zur Tat an; sie wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "174-attempt-not-immediate" "Der Täter fasst einen Plan, setzt aber noch nicht unmittelbar an." ({ full with completed := .no, immediate := .no } : Act),
  demo "174-slight-wrong" "Das Unrecht der Tat ist gering." full,
  demo "174-wrong-not-slight" "Das Unrecht der Tat ist nicht gering." ({ full with lowWrong := .no } : Act),
  demo "174-slight-only-descendant" "Das Unrecht ist gering, doch es besteht nur ein Verwandtschaftsverhältnis." ({ full with entrusted := .no, institutionStaff := .no, lowWrong := .yes } : Act),
  demo "174a-prisoner" "Eine Vollzugsbedienstete nimmt an einer ihr anvertrauten gefangenen Person unter Missbrauch ihrer Stellung eine Handlung vor." full,
  demo "174a-no-abuse" "Die Stellung wird nicht missbraucht." ({ full with abusesStanding := .no } : Act),
  demo "174a-care-facility-no-exploitation" "In einer Pflegeeinrichtung wird die Hilfsbedürftigkeit nicht ausgenutzt." ({ full with exploitsIllness := .no } : Act),
  demo "174a-not-entrusted" "Die Person ist dem Täter nicht anvertraut." ({ full with entrustedSupervision := .no, entrustedCare := .no } : Act),
  demo "174b-official" "Ein Amtsträger in einem Strafverfahren missbraucht die Abhängigkeit des Beschuldigten." full,
  demo "174b-not-official" "Der Täter wirkt an dem Verfahren nicht mit." ({ full with officialInProceedings := .no } : Act),
  demo "174b-no-dependence" "Eine verfahrensbedingte Abhängigkeit wird nicht missbraucht." ({ full with abusesProceedingDependence := .no } : Act),
  demo "174c-treatment" "Eine behandelnde Person missbraucht das Behandlungsverhältnis zu einer Patientin." full,
  demo "174c-no-abuse" "Das Behandlungsverhältnis wird nicht missbraucht." ({ full with abusesRelationship := .no, abusesTreatment := .no } : Act),
  demo "174c-psychotherapy-only" "Es besteht nur ein psychotherapeutisches Behandlungsverhältnis." ({ full with entrustedTreatment := .no } : Act),
  demo "176-child" "Eine erwachsene Person nimmt an einem Kind von zwölf Jahren eine sexuelle Handlung vor." full,
  demo "176-age-fourteen" "Die Person ist vierzehn Jahre alt." ({ full with victimAge := some 14 } : Act),
  demo "176-age-unknown" "Das Alter der Person ist nicht festgestellt." ({ full with victimAge := none } : Act),
  demo "176-induces" "Der Täter bestimmt ein Kind zu einer Handlung mit einer dritten Person." ({ full with performs := .no, sexualAct := .no, offersChild := .no } : Act),
  demo "176-offer" "Der Täter bietet ein Kind für eine Tat an." ({ full with performs := .no, inducesThird := .no } : Act),
  demo "176-no-act" "Weder eine Handlung noch ein Bestimmen noch ein Anbieten liegt vor." ({ full with performs := .no, inducesThird := .no, offersChild := .no } : Act),
  demo "176-close-in-age" "Eine einvernehmliche Handlung zwischen zwei Personen mit geringem Unterschied in Alter und Reife." full,
  demo "176-exploits-lack" "Der Täter nutzt die fehlende Fähigkeit des Kindes zur sexuellen Selbstbestimmung aus." ({ full with exploitsLack := .yes } : Act),
  demo "176-age-gap" "Der Altersunterschied ist erheblich." ({ full with ageGapSmall := .no } : Act),
  demo "176a-before-child" "Der Täter nimmt vor einem Kind sexuelle Handlungen vor." full,
  demo "176a-covered" "Die Tat ist bereits nach § 176 Abs. 1 Nr. 1 oder 2 mit Strafe bedroht." ({ full with coveredBy176 := .yes } : Act),
  demo "176a-no-content" "Es wird weder gehandelt noch durch Inhalte eingewirkt." ({ full with actBeforeChild := .no, inducesChildActs := .no, influencesByPornContent := .no } : Act),
  demo "176a-agreement" "Der Täter verabredet sich mit einem anderen zu einer Tat." ({ full with offersChild := .no } : Act),
  demo "176a-age-fifteen" "Die Person ist fünfzehn Jahre alt." ({ full with victimAge := some 15 } : Act),
  demo "attempt" "Der Täter setzt unmittelbar zur Tat an; sie wird nicht vollendet." ({ full with completed := .no } : Act),
  demo "attempt-mistaken-child" "Der Täter wirkt auf eine Person von fünfzehn Jahren ein und hält sie irrig für ein Kind." ({ full with completed := .no, victimAge := some 15 } : Act),
  demo "attempt-no-mistake" "Der Täter wirkt auf eine Person von fünfzehn Jahren ein, ohne sie für ein Kind zu halten." ({ full with completed := .no, victimAge := some 15, assumesChild := .no } : Act),
  demo "176b-preparation" "Der Täter wirkt durch einen Inhalt auf ein Kind ein, um es zu sexuellen Handlungen zu bringen." full,
  demo "176b-no-purpose" "Eine der beiden Absichten liegt nicht vor." ({ full with purposeBringChild := .no, purposeContentOffence := .no } : Act),
  demo "176b-no-influence" "Es wird nicht eingewirkt." ({ full with influencesByContent := .no } : Act),
  demo "176c-prior" "Der Täter ist innerhalb von fünf Jahren wegen einer solchen Tat rechtskräftig verurteilt." ({ full with jointly := .no, penetration := .no, inducesPenetration := .no, dangersChild := .no } : Act),
  demo "176c-prior-too-old" "Die Verurteilung liegt einundsechzig Monate zurück." ({ full with priorElapsedMonths := some 61, foreignJudged := .no, foreignWouldBe := .no } : Act),
  demo "176c-prior-with-custody" "Die Verurteilung liegt sechsundsechzig Monate zurück, davon sechs Monate Verwahrung." ({ full with priorElapsedMonths := some 66, custodyMonths := 6 } : Act),
  demo "176c-prior-custody-too-short" "Die Verurteilung liegt sechsundsechzig Monate zurück, davon fünf Monate Verwahrung." ({ full with priorElapsedMonths := some 66, custodyMonths := 5, foreignJudged := .no, foreignWouldBe := .no } : Act),
  demo "176c-adult-penetration" "Der volljährige Täter nimmt Handlungen mit Eindringen in den Körper vor." ({ full with priorConviction := .no, foreignJudged := .no, jointly := .no, dangersChild := .no, inducesPenetration := .no } : Act),
  demo "176c-induced-penetration" "Der volljährige Täter bestimmt das Kind zu solchen Handlungen mit einem Dritten." ({ full with priorConviction := .no, foreignJudged := .no, jointly := .no, dangersChild := .no, penetration := .no } : Act),
  demo "176c-minor-actor" "Der Täter ist siebzehn Jahre alt." ({ full with priorConviction := .no, foreignJudged := .no, jointly := .no, dangersChild := .no, actorAge := some 17 } : Act),
  demo "176c-jointly" "Mehrere Täter begehen die Tat gemeinschaftlich." ({ full with priorConviction := .no, foreignJudged := .no, penetration := .no, inducesPenetration := .no, dangersChild := .no } : Act),
  demo "176c-endangering" "Das Kind wird in die Gefahr einer erheblichen Entwicklungsschädigung gebracht." ({ full with priorConviction := .no, foreignJudged := .no, penetration := .no, inducesPenetration := .no, jointly := .no } : Act),
  demo "176c-no-qualification" "Keine der vier Qualifikationen liegt vor." ({ full with priorConviction := .no, foreignJudged := .no, penetration := .no, inducesPenetration := .no, jointly := .no, dangersChild := .no } : Act),
  demo "176c-pornographic-intent" "Der Täter handelt in der Absicht, die Tat zum Gegenstand eines zu verbreitenden Inhalts zu machen." full,
  demo "176c-no-pornographic-intent" "Eine solche Absicht besteht nicht." ({ full with intendsPornContent := .no } : Act),
  demo "176c-severe" "Das Kind wird bei der Tat schwer misshandelt." ({ full with dangerOfDeath := .no } : Act),
  demo "176c-no-severe" "Weder eine schwere Misshandlung noch Todesgefahr liegt vor." ({ full with severeMistreatment := .no, dangerOfDeath := .no } : Act),
  demo "176c-custody-time" "Der Täter war sechs Monate auf behördliche Anordnung verwahrt." full,
  demo "176c-no-custody" "Der Täter war nicht verwahrt." ({ full with custodied := .no, custodyMonths := 0 } : Act),
  demo "176c-foreign" "Eine im Ausland abgeurteilte Tat wäre nach deutschem Recht eine solche nach § 176 Abs. 1 Nr. 1 oder 2." ({ full with priorConviction := .no } : Act),
  demo "176c-foreign-not-comparable" "Die im Ausland abgeurteilte Tat wäre keine solche nach § 176 Abs. 1 Nr. 1 oder 2." ({ full with foreignWouldBe := .no } : Act),
  demo "176d-death" "Das Kind stirbt durch den Missbrauch; der Täter handelt leichtfertig." full,
  demo "176d-not-reckless" "Der Tod ist nicht leichtfertig verursacht." ({ full with deathReckless := .no } : Act),
  demo "176d-no-abuse" "Die Person ist vierzehn Jahre alt; ein Missbrauch von Kindern liegt nicht vor." ({ full with victimAge := some 14, agrees := .no } : Act),
  demo "176e-distribution" "Ein als Anleitung geeigneter Inhalt wird öffentlich zugänglich gemacht, um die Bereitschaft anderer zu fördern." full,
  demo "176e-no-purpose" "Der Inhalt ist nicht dazu bestimmt, die Bereitschaft anderer zu fördern." ({ full with meantToPromote := .no, purposeToPromote := .no } : Act),
  demo "176e-speech" "Eine Anleitung wird in einer Versammlung gegeben; ein Inhalt wird nicht verbreitet." ({ full with distributes := .no, retrieves := .no } : Act),
  demo "176e-state-task" "Der Abruf dient ausschließlich staatlichen Aufgaben." ({ full with exclusiveState := .yes } : Act),
  demo "176e-agreed-task" "Der Abruf dient ausschließlich Aufgaben aus einer Vereinbarung mit einer staatlichen Stelle." ({ full with exclusiveAgreed := .yes } : Act),
  demo "176e-duty" "Der Abruf dient ausschließlich dienstlichen oder beruflichen Pflichten." ({ full with exclusiveDuty := .yes } : Act),
  demo "176e-investigation" "Eine dienstliche Ermittlungshandlung gibt keinen kinderpornographischen Inhalt weiter; die Aufklärung wäre sonst aussichtslos." ({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .yes } : Act),
  demo "176e-investigation-alternative-possible" "Eine Ermittlungshandlung, die Aufklärung wäre aber auch auf andere Weise möglich." ({ full with officialInvestigation := .yes, noCsamDistributed := .yes, investigationHopeless := .no } : Act),
  demo "176e-no-object" "Der Straftat nach Absatz 3 lässt sich kein Gegenstand zuordnen." ({ full with objectConcerned := .no } : Act),
  demo "176e-object-not-third" "Der Gegenstand gehört dem Täter selbst." ({ full with objectOfThird := .no } : Act)
]

end Examples

def package : Package := ⟨"sexual-offences-two",
  "Sexueller Missbrauch von Schutzbefohlenen, Gefangenen, Kranken, Amtspersonen und Kindern nach §§ 174 bis 176e StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.SexualOffencesTwo
